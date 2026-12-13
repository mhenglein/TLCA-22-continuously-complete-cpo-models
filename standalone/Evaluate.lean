import Weak

/-! Evaluation of the explicit witness. -/
namespace Independent.Interpretation
open Action Tm
universe u
variable {D : Type u} [Pos D] [Action D] (m : Interpretation D) (ρ : Nat → D)

def num (n) := m.val (scott n) ρ
def cmp := m.val E ρ ⬝ m.val E ρ

theorem zero (x y) : m.num ρ 0 ⬝ x ⬝ y = y := by
  simp only [num,scott,Z,m.beta,m.var,push]

theorem succ (n x y) : m.num ρ (n+1) ⬝ x ⬝ y = x ⬝ m.num ρ n := by
  simp only [num,scott,U,m.app,m.beta,m.var,push]

theorem cmpZero (x) : m.cmp ρ ⬝ m.num ρ 0 ⬝ x = m.val K ρ := by
  unfold cmp
  conv => lhs; rw [E,m.beta,m.beta,m.beta,m.app,m.app,m.var]
  change m.num ρ 0 ⬝ _ ⬝ _ = _
  rw [m.zero,m.closed ρ K_closed]

theorem cmpSucc (n x) : m.cmp ρ ⬝ m.num ρ (n+1) ⬝ x =
    x ⬝ (m.cmp ρ ⬝ m.num ρ n) ⬝ m.val L ρ := by
  unfold cmp
  conv => lhs; rw [E,m.beta,m.beta,m.beta,m.app,m.app,m.var]
  change m.num ρ (n+1) ⬝ _ ⬝ _ = _
  rw [m.succ,m.beta]
  simp only [m.app,m.var,push]
  rw [m.closed ρ L_closed]
  rfl

theorem same (n) : m.cmp ρ ⬝ m.num ρ n ⬝ m.num ρ n = m.val K ρ := by
  induction n with
  | zero => exact m.cmpZero _ _
  | succ n ih => rw [m.cmpSucc,m.succ,ih]

theorem earlier (i n) (lt : i < n) : m.cmp ρ ⬝ m.num ρ n ⬝ m.num ρ i = m.val L ρ := by
  induction n generalizing i with
  | zero => exact (Nat.not_lt_zero _ lt).elim
  | succ n ih =>
    rw [m.cmpSucc]
    cases i with
    | zero => rw [m.zero]
    | succ i => rw [m.succ,ih _ (Nat.lt_of_succ_lt_succ lt)]

theorem guard (b x) :
    let r := m.val A ρ ⬝ m.val A ρ ⬝ b ⬝ x
    r = b ⬝ x ⬝ (b ⬝ m.val K ρ ⬝ (b ⬝ m.val S ρ ⬝ (r ⬝ r))) := by
  dsimp only
  conv => lhs; rw [A,m.beta,m.beta,m.beta]
  simp only [m.app,m.var,push]
  rw [m.closed ρ K_closed,m.closed ρ S_closed]
  rfl

theorem watch (t) : m.val W ρ ⬝ t =
    m.val A ρ ⬝ m.val A ρ ⬝ (m.cmp ρ ⬝ t ⬝ t) := by
  simp only [W,m.beta,m.app,m.var,push,cmp]
  rw [m.closed ρ A_closed,m.closed ρ E_closed]

theorem guarded {b} (k : b ≤ m.val K ρ) (l : b ≤ m.val L ρ) (x) :
    (m.core ρ).Small (m.val A ρ ⬝ m.val A ρ ⬝ b ⬝ x) := by
  have low (u v : D) : b ⬝ u ⬝ v ≤ u ∧ b ⬝ u ⬝ v ≤ v := by
    have p := am (am k (rr : u ≤ u)) (rr : v ≤ v)
    have q := am (am l (rr : u ≤ u)) (rr : v ≤ v)
    rw [m.k] at p
    rw [m.l] at q
    exact ⟨p,q⟩
  let r := m.val A ρ ⬝ m.val A ρ ⬝ b ⬝ x
  have h := Eq.mp (congrArg (fun t => r ≤ t) (m.guard ρ b x)) (rr : r ≤ r)
  have j := tr h (low x _).2
  have g := tr j (low _ _).2
  exact Core.Small.ofLower (tr j (low _ _).1) (tr g (low _ _).1) (tr g (low _ _).2)

theorem step (w n) :
    m.val J ρ ⬝ m.val J ρ ⬝ w ⬝ m.num ρ n =
    w ⬝ m.num ρ n ⬝ (m.val J ρ ⬝ m.val J ρ ⬝ w ⬝ m.num ρ (n+1)) := by
  conv => lhs; rw [J,m.beta,m.beta,m.beta]
  simp only [m.app,m.var,push]
  rw [m.closed ρ U_closed]
  simp only [num,scott,m.app]
  rfl

noncomputable def clock : (m.core ρ).Clock where
  d := m.num ρ
  e := m.cmp ρ
  self := m.same ρ
  earlier := m.earlier ρ
  w := m.val W ρ
  abstractW := m.norm ρ ⟨_,_,rfl⟩
  abstractAt t := by
    rw [m.watch]
    apply m.norm
    rw [A,m.beta,m.beta]
    exact ⟨_,_,rfl⟩
  pass n x := by rw [m.watch,m.same,m.guard,m.k]
  block t k l x := by rw [m.watch]; exact m.guarded ρ k l x
  loop := m.val J ρ ⬝ m.val J ρ
  step := m.step ρ

/-- A meet suffices. Even a common lower bound dominating the small
points suffices. No closed name for the bound is required. -/
def Bridge := ∃ b, b ≤ m.val K ρ ∧ b ≤ m.val L ρ ∧
  ∀ a, (m.core ρ).Small a → a ≤ b

def SelectorMeet := ∃ b, b ≤ m.val K ρ ∧ b ≤ m.val L ρ ∧
  ∀ a, a ≤ m.val K ρ → a ≤ m.val L ρ → a ≤ b

theorem ofMeet (o : (m.core ρ).Ordered) (h : m.SelectorMeet ρ) : m.Bridge ρ := by
  obtain ⟨b,k,l,g⟩ := h
  exact ⟨b,k,l,fun a ha => g a ha.k
    (m.lower ρ o L 0 L_closed ha ρ (fun _ i => (Nat.not_lt_zero _ i).elim))⟩

theorem greatestOfBridge (o : (m.core ρ).Ordered) (h : m.Bridge ρ) :
    ∃ a, (m.core ρ).Small a ∧ ∀ z, (m.core ρ).Small z → z ≤ a := by
  obtain ⟨b,k,l,g⟩ := h
  refine ⟨_,m.guarded ρ k l (m.val K ρ),fun z hz => ?_⟩
  have j := m.lower ρ o A 0 A_closed hz ρ (fun _ i => (Nat.not_lt_zero _ i).elim)
  exact hz.below (hz.below (hz.below j j) (g _ hz)) hz.k

/-- The countably many tests concern just one greatest small point. -/
def Tests := ∀ a, (m.core ρ).Small a → (∀ z, (m.core ρ).Small z → z ≤ a) →
  (m.clock ρ).Cuts a

theorem counter (o : (m.core ρ).Ordered) (l : (m.core ρ).Limits)
    (h : m.Bridge ρ) (tests : m.Tests ρ) : (m.core ρ).Small (m.val T ρ) := by
  obtain ⟨a,ha,top⟩ := m.greatestOfBridge ρ o h
  have e : m.val T ρ = a := by
    refine Pos.anti ?_ (m.lower ρ o T 0 T_closed ha ρ (fun _ k => (Nat.not_lt_zero _ k).elim))
    simp only [T,m.app]
    exact (m.clock ρ).limit o l ha top (tests a ha top)
  exact e.symm ▸ ha

end Independent.Interpretation
