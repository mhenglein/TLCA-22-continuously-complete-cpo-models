import Clock
import Witness

/-! Interpretation with β and ξ. The counter needs no choice of
representatives for arbitrary continuous functions. -/

namespace Independent
open Action Tm
universe u
variable {D : Type u} [Pos D] [Action D]

def push (d : D) (ρ : Nat → D) : Nat → D
  | 0 => d
  | i+1 => ρ i

structure Interpretation (D : Type u) [Pos D] [Action D] where
  val : Tm → (Nat → D) → D
  var (i ρ) : val (.var i) ρ = ρ i
  app (t u ρ) : val (.app t u) ρ = val t ρ ⬝ val u ρ
  beta (t ρ d) : val (.lam t) ρ ⬝ d = val t (push d ρ)
  xi (t r ρ σ) : (∀ d, val t (push d ρ) = val r (push d σ)) →
    val (.lam t) ρ = val (.lam r) σ

namespace Interpretation
variable (m : Interpretation D) (ρ : Nat → D)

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

theorem k (x y) : m.val K ρ ⬝ x ⬝ y = x := by simp only [K,m.beta,m.var,push]
theorem l (x y) : m.val L ρ ⬝ x ⬝ y = y := by simp only [L,m.beta,m.var,push]
theorem s (x y z) : m.val S ρ ⬝ x ⬝ y ⬝ z = x ⬝ z ⬝ (y ⬝ z) := by
  simp only [S,m.beta,m.app,m.var,push]

theorem absS (x y) : m.Abs (m.val S ρ ⬝ x ⬝ y) := by
  rw [S,m.beta,m.beta]
  exact ⟨_,_,rfl⟩

def core : Core D where
  K := m.val K ρ
  S := m.val S ρ
  L := m.val L ρ
  k := m.k ρ
  s := m.s ρ
  l := m.l ρ

theorem norm {x} (h : m.Abs x) : (m.core ρ).N x = x :=
  m.extAbs (m.absS ρ _ _) h ((m.core ρ).n_app x)

/-- A small point bounds every term from below in any environment
above that point on its free variables. -/
theorem lower (o : (m.core ρ).Ordered) (t : Tm) (n : Nat) (h : Scoped n t) {a} (ha : (m.core ρ).Small a)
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
    apply tr ha.normal
    apply o
    intro d
    rw [m.beta]
    apply it (n+1) h (ha.act d)
    intro i hi
    cases i with
    | zero => exact ha.right d
    | succ i => exact tr (ha.left _) (env i (Nat.lt_of_succ_lt_succ hi))

end Interpretation
end Independent
