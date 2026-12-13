import FamilyBind
import FamilyExtract
import FamilyGround
import FamilyLift
import UniformSound

/-! Exactly the finite minima occur. The construction actually identifies
the whole finite representation predicate for each family. -/
namespace Independent.Family
open WitnessCube FiniteRange Spectrum
variable {m n : Nat} {A : Complex m}

theorem allBounded (G : Stage A) : BoundedMaps (Point G) := by
  rintro f c ⟨w,b⟩
  apply (criterion G f).mpr
  exact ⟨c,fun _ _ => (tests G).bounded ⟨w,fun _ => b _⟩⟩

theorem small (G : Stage A) (h : ¬ A.Fits n) : SmallMaps n (Point G) := by
  intro f c size
  apply (criterion G f).mpr
  refine ⟨c,?_⟩
  intro x rel
  apply (tests G).bounded
  apply Classical.byContradiction
  intro unbounded
  exact h (A.fromFailure (scott G).bc c.mono ((tests G).faces rel) unbounded size)

abbrev Domain (A : Complex m) := Point (Cell.base A)

noncomputable def model (A : Complex m) : Interpretation (Domain A) :=
  (rules (Cell.base A)).interp

theorem sound (A : Complex m) {t u : Tm} (e : Tm.BetaEta t u) (ρ : Nat → Domain A) :
    (model A).val t ρ = (model A).val u ρ :=
  Uniform.sound (model A) (reflects _) e ρ

theorem missing (c : A.Assignment) :
    ¬ Code (groundMap (Cell.base A) (Cell.transfer c)) :=
  fun h => Cell.breaks c ((groundCode (G := Cell.base A) (Cell.mono c)).mp h)

theorem threshold (A : Complex m) (n : Nat) : SmallMaps n (Domain A) ↔ ¬ A.Fits n := by
  refine ⟨?_,small (Cell.base A)⟩
  rintro all ⟨c,vs,len,cover⟩
  apply missing c
  apply all _ (groundCont (G := Cell.base A) (Cell.mono c))
  refine ⟨vs.map (fun y => root (Cell.base A) (Cell.put A y)),by simpa using len,?_⟩
  intro x
  exact List.mem_map.mpr ⟨_,cover (Cell.left (x.get 0)),rfl⟩

theorem realize (h : A.Minimum n) : First (Domain A) n :=
  ⟨(threshold A _).mpr h.2,fun all => (threshold A _).mp all h.1⟩

theorem two (A : Complex m) : SmallMaps 2 (Domain A) :=
  (threshold A 2).mpr A.noTwo

theorem nontrivial (A : Complex m) : ∃ x : Domain A, x ≠ bottom (Cell.base A) := by
  apply Classical.byContradiction
  intro h
  have e (x : Domain A) : x = bottom (Cell.base A) :=
    Classical.byContradiction fun ne => h ⟨x,ne⟩
  obtain ⟨_,⟨c,_⟩,_⟩ := A.hasMinimum
  exact missing c ⟨bottom _,fun x => (e _).trans (e _).symm⟩

/-- The forward theorem 'extract' works in every universe. Small carriers
already realize every possibility, even with the extra conclusions below. -/
theorem classification (n : Nat) :
    (∃ (D : Type) (_ : Pos D) (_ : Action D) (_ : Complete D),
      Nonempty (Scott D) ∧ Nonempty (Core D) ∧ Reflects D ∧ SmallMaps 2 D ∧ First D n) ↔
    ∃ m, ∃ A : Complex m, A.Minimum n := by
  constructor
  · rintro ⟨D,p,a,d,⟨s⟩,⟨M⟩,r,t,h⟩
    exact extract s M r t h
  rintro ⟨m,A,h⟩
  exact ⟨Domain A,inferInstance,inferInstance,inferInstance,⟨scott _⟩,
    ⟨(model A).core (fun _ => bottom _)⟩,reflects _,two A,realize h⟩

theorem modelClassification (n : Nat) :
    (∃ (D : Type) (_ : Pos D) (_ : Action D) (_ : Complete D),
      Nonempty (Scott D) ∧ Nonempty (Interpretation D) ∧ Reflects D ∧
        BoundedMaps D ∧ SmallMaps 2 D ∧ First D n) ↔
    ∃ m, ∃ A : Complex m, A.Minimum n := by
  constructor
  · rintro ⟨D,p,a,d,⟨s⟩,⟨M⟩,r,_,t,h⟩
    exact extract s (M.core (fun _ => s.bot)) r t h
  rintro ⟨m,A,h⟩
  exact ⟨Domain A,inferInstance,inferInstance,inferInstance,⟨scott _⟩,⟨model A⟩,
    reflects _,allBounded _,two A,realize h⟩

end Independent.Family
