import Tagged
import Uniform

/-! Ordered consequences and a negative control on the rigid examples. -/
namespace Independent.Tagged
universe u
variable {D : Type u} [Pos D] [Action D]

theorem laws (M : Core D) : Laws Action.ap M.K M.S := ⟨M.k,M.s⟩

def copies (M : Core D) := e Action.ap M.K M.S

theorem continuous (M : Core D) (s : D) : Cont (copies M s) :=
  Action.row _

theorem recovers (M : Core D) (s : D) :
    ∃ p : D → D, Cont p ∧ ∀ x, p (copies M s x) = x :=
  ⟨_,Action.col _,e_payload (laws M) s⟩

theorem productOrder (M : Core D) {s x t y : D} :
    copies M s x ≤ copies M t y ↔ s ≤ t ∧ x ≤ y := by
  constructor
  · intro h
    have a := am h (rr (x := M.K ⬝ M.K))
    have b := am h (rr (x := M.K ⬝ (M.K ⬝ I Action.ap M.K M.S)))
    unfold copies at a b
    rw [e_tag (laws M),e_tag (laws M)] at a
    rw [e_payload (laws M),e_payload (laws M)] at b
    exact ⟨a,b⟩
  exact fun ⟨a,b⟩ => am (am rr a) b

theorem avoidsBottom (M : Core D) (n : ∃ a b : D, a ≠ b) (b : D) (least : ∀ x, b ≤ x)
    (s x : D) : copies M s x ≠ b := by
  intro h
  apply e_avoids_constant (laws M) n s x b
  intro z
  change copies M s x ⬝ z = _
  rw [h]
  have k := am (least (M.K ⬝ b)) (rr (x := z))
  rw [M.k] at k
  exact Pos.anti k (least _)

def ProperCopies (D : Type u) [Pos D] [Action D] :=
  ∃ g : D → D → D, (∀ s x t y, g s x ⬝ g t y = g s (x ⬝ y)) ∧
    (∀ s x t y, g s x ≤ g t y ↔ s ≤ t ∧ x ≤ y) ∧
    (∀ s, Cont (g s) ∧ Function.Injective (g s) ∧ ¬ Function.Surjective (g s) ∧
      ∃ p : D → D, Cont p ∧ ∀ x, p (g s x) = x) ∧
    (∀ s x, Function.Surjective (fun y => g s x ⬝ y))

theorem ordered (M : Core D) (n : ∃ a b : D, a ≠ b) : ProperCopies D :=
  ⟨copies M,e_app (laws M),fun _ _ _ _ => productOrder M,
    fun s => ⟨continuous M s,e_at_injective (laws M) s,proper (laws M) n s,recovers M s⟩,
    e_surjective (laws M)⟩

theorem rigidExamples {r : Nat} (h : 2 ≤ r) :
    ProperCopies (Uniform.D h) ∧
      ∀ f : Uniform.D h → Uniform.D h, Function.Surjective f →
        (∀ p x, f (p ⬝ x) = f p ⬝ f x) → f = id := by
  obtain ⟨a,ha⟩ := Uniform.inhabited h
  exact ⟨ordered ((Uniform.model h).core (fun _ => a)) ⟨a,_,ha⟩,
    Uniform.surjRigid (Uniform.Ground.data h)⟩

end Independent.Tagged
