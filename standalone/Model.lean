import Context
import Maximum

/-! Recover the hypotheses of the counter from arbitrary representation.
No order or continuity of a section is part of the model input. -/

namespace Independent
open Action Tm
universe u
variable {D : Type u} [Pos D] [Action D]

structure Model (D : Type u) [Pos D] [Action D] extends Interpretation D where
  full (f : D → D) : Cont f → ∃ x, ∀ t, x ⬝ t = f t

namespace Model
variable (m : Model D) (ρ : Nat → D)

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
  toCore := m.core ρ
  G := m.code ρ
  beta := m.code_app ρ
  norm x := m.code_eq ρ (row x) (m.absS _ _ _) ((m.core ρ).n_app x)
  gm := m.code_mono ρ

theorem bridge [Complete D] : m.Bridge ρ := by
  obtain ⟨a,ha,top⟩ := (m.kit ρ).greatest
  exact ⟨a,ha.k,m.lower ρ (m.kit ρ).ordered L 0 L_closed ha ρ
    (fun _ i => (Nat.not_lt_zero _ i).elim),top⟩

include m in
theorem binary : Binary D := by
  classical
  exact fun _ hp a b h => m.full _ (hp.branch (constC a) (constC b) (fun _ _ => h))

end Model

namespace Tm
variable (m : Model D) (ρ : Nat → D) [Complete D]

/-- Every n-variable βη class can be distinguished syntactically inside
a single semantic class. The common value is least among n-variable
term values at this same environment, which may assign arbitrary points. -/
theorem contextCollapse (n : Nat) :
    Scoped n (contextBase n) ∧
    (∀ t, Scoped n t → m.val (contextBase n) ρ ≤ m.val t ρ ∧
      m.val (.app (contextBase n) t) ρ = m.val (contextBase n) ρ) ∧
    (∀ t s, BetaEta (.app (contextBase n) t) (.app (contextBase n) s) ↔ BetaEta t s) :=
  collapseOfTests m.toInterpretation ρ (m.kit ρ).ordered (m.core ρ).limitsOfComplete
    (m.bridge ρ) (m.testsOfBinary ρ m.binary) n

end Tm
end Independent
