import Rigid

/-! A nontrivial model with pointwise order can never be rigid as a
bare poset. This argument does not use any of the token construction. -/
namespace Independent.Eta.Rigid
open Web.Label

theorem orderSymmetry {X : Type u} [Pos X] [Action X] (m : Interpretation X)
    (reflects : ∀ ⦃p q : X⦄, (∀ z, p ⬝ z ≤ q ⬝ z) → p ≤ q)
    (x y : X) (ne : x ≠ y) :
    ∃ s : X → X, (∀ p q, s p ≤ s q ↔ p ≤ q) ∧ (∀ p, s (s p) = p) ∧ s ≠ id := by
  let body := Tm.app (.app (.var 2) (.var 0)) (.var 1)
  let ρ := fun _ : Nat => x
  let s := fun p => m.val (.lam (.lam body)) (push p ρ)
  have swap (p a b : X) : s p ⬝ a ⬝ b = p ⬝ b ⬝ a := by
    simp only [s,body,m.beta,m.app,m.var,push]
  have mono : Mono s := by
    intro p q h
    apply reflects
    intro a
    apply reflects
    intro b
    rw [swap,swap]
    exact am (am h rr) rr
  have twice (p : X) : s (s p) = p := by
    have e (a b : X) : s (s p) ⬝ a ⬝ b = p ⬝ a ⬝ b := by rw [swap,swap]
    exact Pos.anti (reflects fun a => reflects fun b => by rw [e]; exact rr)
      (reflects fun a => reflects fun b => by rw [e]; exact rr)
  refine ⟨s,fun p q => ⟨fun h => ?_,fun h => mono h⟩,twice,?_⟩
  · have k := mono h
    rwa [twice,twice] at k
  · intro h
    have k := swap (m.core ρ).K x y
    rw [h,id_eq,Core.k,Core.k] at k
    exact ne k

theorem orderOnly :
    ∃ s : D → D, (∀ p q, s p ≤ s q ↔ p ≤ q) ∧ (∀ p, s (s p) = p) ∧ s ≠ id :=
  orderSymmetry interp (fun _ _ => reflect) (mark A) (mark B)
    (different (by intro e; cases e))

end Independent.Eta.Rigid
