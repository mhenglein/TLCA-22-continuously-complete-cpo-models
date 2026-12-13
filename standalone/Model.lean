import Clock
import Witness

/-! Exact hypotheses of the interpretation. In particular, fullness is
pointwise existence. There is no continuity hypothesis on a choice function. -/

namespace Independent
open Action Tm
universe u
variable {D : Type u} [Pos D] [Action D]

def push (d : D) (ρ : Nat → D) : Nat → D
  | 0 => d
  | i+1 => ρ i

structure Model (D : Type u) [Pos D] [Action D] where
  val : Tm → (Nat → D) → D
  var (i ρ) : val (.var i) ρ = ρ i
  app (t u ρ) : val (.app t u) ρ = val t ρ ⬝ val u ρ
  beta (t ρ d) : val (.lam t) ρ ⬝ d = val t (push d ρ)
  xi (t r ρ σ) : (∀ d, val t (push d ρ) = val r (push d σ)) →
    val (.lam t) ρ = val (.lam r) σ
  full (f : D → D) : Cont f → ∃ x, ∀ t, x ⬝ t = f t

namespace Model
variable (m : Model D) (ρ : Nat → D)

theorem agree (t : Tm) (n : Nat) (h : Scoped n t) (σ : Nat → D)
    (e : ∀ i, i < n → ρ i = σ i) : m.val t ρ = m.val t σ := by
  induction t generalizing ρ σ n with
  | var i => rw [m.var,m.var,e i h]
  | app t u it iu =>
    change Scoped n t ∧ Scoped n u at h
    rw [m.app,m.app,it _ _ h.1 _ e,iu _ _ h.2 _ e]
  | lam t it =>
    apply m.xi
    intro x
    apply it _ (n+1) h
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact e i (Nat.lt_of_succ_lt_succ hi)

theorem closed {t} (h : Closed t) (σ) : m.val t σ = m.val t ρ :=
  m.agree σ _ 0 h ρ (fun _ k => (Nat.not_lt_zero _ k).elim)

def Abs (x : D) := ∃ t σ, x = m.val (.lam t) σ

theorem extAbs {x y} (hx : m.Abs x) (hy : m.Abs y)
    (e : ∀ t, x ⬝ t = y ⬝ t) : x = y := by
  obtain ⟨r,σ,rfl⟩ := hx
  obtain ⟨s,τ,rfl⟩ := hy
  exact m.xi _ _ _ _ fun t => by rw [← m.beta,← m.beta,e]

def eta (x : D) := m.val (.lam (.app (.var 1) (.var 0))) (push x ρ)

theorem eta_app (x y) : m.eta ρ x ⬝ y = x ⬝ y := by
  simp only [eta,m.beta,m.app,m.var,push]

open Classical in
noncomputable def code (f : D → D) :=
  if h : Cont f then m.eta ρ (m.full f h).choose else m.val I ρ

theorem code_app {f} (h : Cont f) (x) : m.code ρ f ⬝ x = f x := by
  simp only [code,dite_eq_left h,m.eta_app,(m.full f h).choose_spec]

theorem code_eq {f x} (h : Cont f) (hx : m.Abs x) (e : ∀ y, x ⬝ y = f y) :
    m.code ρ f = x := by
  apply m.extAbs _ hx (fun y => (m.code_app ρ h y).trans (e y).symm)
  simp only [code,dite_eq_left h]
  exact ⟨_,_,rfl⟩

theorem k (x y) : m.val K ρ ⬝ x ⬝ y = x := by simp only [K,m.beta,m.var,push]
theorem l (x y) : m.val L ρ ⬝ x ⬝ y = y := by simp only [L,m.beta,m.var,push]
theorem s (x y z) : m.val S ρ ⬝ x ⬝ y ⬝ z = x ⬝ z ⬝ (y ⬝ z) := by
  simp only [S,m.beta,m.app,m.var,push]

theorem absS (x y) : m.Abs (m.val S ρ ⬝ x ⬝ y) := by
  rw [S,m.beta,m.beta]
  exact ⟨_,_,rfl⟩

def pairTerm : Tm := .lam (.lam (.lam (.app (.app (.var 0) (.var 2)) (.var 1))))

theorem pair (x y z) : m.val pairTerm ρ ⬝ x ⬝ y ⬝ z = z ⬝ x ⬝ y := by
  simp only [pairTerm,m.beta,m.app,m.var,push]

/-- Monotonicity of normalized codes follows by varying one argument of
a single representative. This does not require bottom or extensionality. -/
theorem code_mono {f g} (cf : Cont f) (cg : Cont g) (fg : ∀ x, f x ≤ g x) :
    m.code ρ f ≤ m.code ρ g := by
  classical
  by_cases h : ∀ x, g x ≤ f x
  · rw [show f = g from funext fun x => Pos.anti (fg x) (h x)]
    exact rr
  obtain ⟨x,hx⟩ := Classical.not_forall.mp h
  let choose (z : D) := if z ⬝ m.val K ρ ≤ f x then f (z ⬝ m.val L ρ) else g (z ⬝ m.val L ρ)
  have cc : Cont choose := ((below _).pre (col _)).branch (cf.comp (col _))
    (cg.comp (col _)) (fun _ _ => fg _)
  obtain ⟨r,e⟩ := m.full choose cc
  let u (t) := m.val S ρ ⬝ (m.val K ρ ⬝ r) ⬝ (m.val pairTerm ρ ⬝ t)
  have ev (t y) : u t ⬝ y = if t ≤ f x then f y else g y := by
    simp only [u,m.s,e,choose,m.pair,m.k,m.l]
  have a : m.code ρ f = u (f x) := m.code_eq ρ cf (m.absS _ _ _)
    fun y => by rw [ev,ite_eq_left rr]
  have b : m.code ρ g = u (g x) := m.code_eq ρ cg (m.absS _ _ _)
    fun y => by rw [ev,ite_eq_right hx]
  rw [a,b]
  exact am rr (am rr (fg x))

noncomputable def kit : Kit D where
  K := m.val K ρ
  S := m.val S ρ
  L := m.val L ρ
  k := m.k ρ
  s := m.s ρ
  l := m.l ρ
  G := m.code ρ
  beta := m.code_app ρ
  norm x := m.code_eq ρ (row x) (m.absS _ _ _) fun y => by rw [m.s,m.k,m.s,m.k]
  gm := m.code_mono ρ

theorem norm {x} (h : m.Abs x) : (m.kit ρ).G (ap x) = x :=
  m.code_eq ρ (row x) h (fun _ => rfl)

/-- A small point bounds every term from below in any environment
above that point on its free variables. -/
theorem lower (t : Tm) (n : Nat) (h : Scoped n t) {a} (ha : (m.kit ρ).Small a)
    (σ) (env : ∀ i, i < n → a ≤ σ i) : a ≤ m.val t σ := by
  induction t generalizing n a σ with
  | var i => rw [m.var]; exact env i h
  | app t u it iu =>
    change Scoped n t ∧ Scoped n u at h
    rw [m.app]
    exact ha.below (it n h.1 ha _ env) (iu n h.2 ha _ env)
  | lam t it =>
    have ab : m.Abs (m.val (.lam t) σ) := ⟨_,_,rfl⟩
    rw [← m.norm ρ ab]
    apply ha.code (row _)
    intro d
    rw [m.beta]
    apply it (n+1) h (ha.act d)
    intro i hi
    cases i with
    | zero => exact ha.right d
    | succ i => exact tr (ha.left _) (env i (Nat.lt_of_succ_lt_succ hi))

end Model
end Independent
