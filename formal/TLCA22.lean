import Scott
import Direct

/-! Scope checks for Xuyang Peng's proof. No bottom or choice of a section in Exact. -/
namespace TLCA22
open Scott Scott.Witness

universe u
variable {D : Type u} [PartialOrder D] (N : Full D)

def Exact (R : T → T → Prop) : Prop :=
  ∀ s t : T, s.Closed → t.Closed → ((∀ ρ, N.val s ρ = N.val t ρ) ↔ R s t)


/-- Transfer the direct proof through Peng's representability theorem. -/
theorem directFull (d : Full.HasDirectedJoins D) (ρ : ℕ → D) :
    N.val U ρ = N.val UI ρ := by
  let _ : CompletePartialOrder D := N.pointed d
  exact (N.agrees U ρ).trans ((N.model.eval_closed closed_U ρ).trans
    ((Direct.equation N.model).trans ((N.model.eval_closed closed_UI ρ).symm.trans
      (N.agrees UI ρ).symm)))

theorem noBeta (d : Full.HasDirectedJoins D) : ¬ Exact N BEqv :=
  fun h => ne_beta ((h U UI closed_U closed_UI).mp (directFull N d))

/-- This excludes the extensional subclass as well. -/
theorem noBetaEta (d : Full.HasDirectedJoins D) : ¬ Exact N BEtaEqv :=
  fun h => ne_betaEta ((h U UI closed_U closed_UI).mp (directFull N d))

/-- Equal rows give equal eta expansions even if the representatives differ. -/
theorem independent {x y : D} (h : ∀ z, N.ap x z = N.ap y z) :
    N.ap (N.val eta N.env) x = N.ap (N.val eta N.env) y := by
  rw [← N.normalize, ← N.normalize]
  exact congrArg N.G (Subtype.ext (funext h))

/-- The assumptions admit a model, even with extensionality. -/
theorem inhabited : ∃ M : Full Unit, Full.HasDirectedJoins Unit ∧
    ∀ x, M.G (M.F x) = x := by
  let M : Full Unit := {
    ap := fun _ _ => ()
    cont := ScottContinuous.const ()
    val := fun _ _ => ()
    var := fun _ _ => Subsingleton.elim _ _
    act := fun _ _ _ => rfl
    beta := fun _ _ _ => rfl
    xi := fun _ _ _ _ _ => rfl
    onto := fun _ => ⟨(), fun _ => Subsingleton.elim _ _⟩ }
  refine ⟨M, ?_, fun _ => Subsingleton.elim _ _⟩
  intro s _ _
  exact ⟨(), fun _ _ => le_of_eq (Subsingleton.elim _ _),
    fun _ _ => le_of_eq (Subsingleton.elim _ _)⟩

theorem openVariable : ¬ (T.var 0).Closed := Nat.lt_irrefl 0

theorem reduction : BEtaEqv (I ⬝ₜ I) I := .beta

end TLCA22
