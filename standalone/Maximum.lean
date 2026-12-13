import Joins

/-! The two extremal small points in a full model. -/
namespace Independent.Kit
open Action
universe u
variable {D : Type u} [Pos D] [Action D] {M : Kit D} {a b x y : D}

variable [Complete D]

/- No pointedness assumption. A small point exists, hence so does bottom. -/
theorem bottom (M : Kit D) : ∃ z, M.Small z ∧ ∀ x, z ≤ x := by
  obtain ⟨b,hb,_,l⟩ := leastBound (M := M) (P := fun _ => False)
    (fun _ k => k.elim) (by
      constructor
      · exact fun _ k => (k (fun _ h => h.elim)).elim
      · intro ι s t d l h
        exact d.1.elim fun i => (h i (fun _ j => j.elim)).elim)
    (fun t k => (k (fun _ h => h.elim)).elim)
  exact ⟨b,hb,fun x => l x (fun _ h => h.elim)⟩

theorem greatest (M : Kit D) : ∃ z, M.Small z ∧ ∀ a, M.Small a → a ≤ z := by
  obtain ⟨b,hb,min⟩ := M.bottom
  let C := {a : D // M.Small a ∧ Compact a}
  let s : C → D := Subtype.val
  have cb : Compact b := fun t _ d _ _ => d.1.elim fun i => ⟨i,min _⟩
  have d : Dir s := by
    refine ⟨⟨⟨b,hb,cb⟩⟩,fun i j => ?_⟩
    obtain ⟨z,hz,u⟩ := joins i.property.1 j.property.1 i.property.2 j.property.2
    exact ⟨⟨z,hz,u.compact i.property.2 j.property.2⟩,u.fst,u.snd⟩
  obtain ⟨z,l⟩ := sup d
  have law (i) : M.Small (s i) := i.property.1
  have e : z ⬝ z = z := by
    refine Pos.anti ((diag.lim d l).least _ (fun i => ?_))
      (l.least _ (fun i => (law i).below (l.up i) (l.up i)))
    rw [(law i).idem]
    exact l.up _
  refine ⟨z,⟨l.least _ (fun i => (law i).k),l.least _ (fun i => (law i).s),e⟩,fun a ha => ?_⟩
  apply Classical.byContradiction
  intro h
  obtain ⟨k,hk,ck,_,outside⟩ := separate ha h
  exact outside (l.up ⟨k,hk,ck⟩)

end Independent.Kit
