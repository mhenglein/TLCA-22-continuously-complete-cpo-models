import Model

/-! Evaluation of the explicit witness. -/
namespace Independent.Model
open Action Tm
universe u
variable {D : Type u} [Pos D] [Action D] (m : Model D) (ρ : Nat → D)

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

theorem blocks (t) (k : m.cmp ρ ⬝ t ⬝ t ≤ m.val K ρ)
    (l : m.cmp ρ ⬝ t ⬝ t ≤ m.val L ρ) (x) :
    (m.kit ρ).Small (m.val W ρ ⬝ t ⬝ x) := by
  let b := m.cmp ρ ⬝ t ⬝ t
  have low (u v : D) : b ⬝ u ⬝ v ≤ u ∧ b ⬝ u ⬝ v ≤ v := by
    have p := am (am k (rr : u ≤ u)) (rr : v ≤ v)
    have q := am (am l (rr : u ≤ u)) (rr : v ≤ v)
    rw [m.k] at p
    rw [m.l] at q
    exact ⟨p,q⟩
  rw [m.watch]
  let r := m.val A ρ ⬝ m.val A ρ ⬝ b ⬝ x
  have h := Eq.mp (congrArg (fun t => r ≤ t) (m.guard ρ b x)) (rr : r ≤ r)
  have j := tr h (low x _).2
  have g := tr j (low _ _).2
  exact Kit.Small.ofLower (tr j (low _ _).1) (tr g (low _ _).1) (tr g (low _ _).2)

theorem step (w n) :
    m.val J ρ ⬝ m.val J ρ ⬝ w ⬝ m.num ρ n =
    w ⬝ m.num ρ n ⬝ (m.val J ρ ⬝ m.val J ρ ⬝ w ⬝ m.num ρ (n+1)) := by
  conv => lhs; rw [J,m.beta,m.beta,m.beta]
  simp only [m.app,m.var,push]
  rw [m.closed ρ U_closed]
  simp only [num,scott,m.app]
  rfl

noncomputable def clock : (m.kit ρ).Clock where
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
  block := m.blocks ρ
  loop := m.val J ρ ⬝ m.val J ρ
  step := m.step ρ

theorem equation [Complete D] :
    m.val (.app T K) ρ = m.val (.app T I) ρ := by
  obtain ⟨a,ha,top⟩ := (m.kit ρ).greatest
  have low {t} (h : Closed t) := m.lower ρ t 0 h ha ρ (fun i k => (Nat.not_lt_zero _ k).elim)
  have e : m.val T ρ = a := by
    refine Pos.anti ?_ (low T_closed)
    simp only [T,m.app]
    exact (m.clock ρ).limit ha top
  rw [m.app,m.app,e,ha.fix (low K_closed),ha.fix (low I_closed)]

end Independent.Model
