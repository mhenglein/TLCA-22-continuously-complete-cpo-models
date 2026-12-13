import FamilyStage

/-! The pointwise join lies below the given upper map. Downward closure
then ensures that the join itself preserves the test. -/
namespace Independent.Family
open WitnessCube FiniteRange
variable {r : Nat} {K : Complex r}

structure Arrow (S : Stage K) where
  run : S.E → S.E
  mono : Mono run
  keeps : Keeps S.tests run

namespace Arrow
variable {S : Stage K}

theorem ext {a b : Arrow S} (h : ∀ x, a.run x = b.run x) : a = b := by
  cases a; cases b
  congr 1; exact funext h

instance : Pos (Arrow S) where
  le f g := ∀ x, f.run x ≤ g.run x
  refl _ _ := rr
  trans h k x := tr (h x) (k x)
  anti h k := ext fun x => Pos.anti (h x) (k x)

def const (x : S.E) : Arrow S :=
  ⟨fun _ => x, fun _ _ _ => rr, fun _ _ => S.tests.bounded ⟨x,fun _ => rr⟩⟩

def tests (S : Stage K) : Tests K (Arrow S) where
  rel a := K.Admissible a ∧ ∀ ⦃x⦄, S.tests.rel x → S.tests.rel (fun i => (a i).run (x i))
  bounded := by
    rintro a ⟨w,p⟩
    exact ⟨fun _ => ⟨w, fun i _ => p i⟩,fun x h =>
      S.tests.lower (w.keeps h) (fun i => p i (x i))⟩
  faces h := h.1
  lower := by
    rintro a b ⟨p,e⟩ l
    refine ⟨?_,fun x h => S.tests.lower (e h) (fun i => l i (x i))⟩
    intro i
    obtain ⟨t,u⟩ := p i
    exact ⟨t,fun k ne => tr (l k) (u k ne)⟩

theorem bc (S : Stage K) : BC (Arrow S) := by
  rintro P ⟨w,h⟩
  have pt (x : S.E) := Uniform.boundedJoin S.bc (fun i : Subtype P => i.val.run x)
    ⟨w.run x,fun i => h _ i.property x⟩
  let v := fun x => (pt x).choose
  have L (x) : Lim (fun i : Subtype P => i.val.run x) (v x) := (pt x).choose_spec
  have m : Mono v := fun _ _ e => (L _).least _ fun i => tr (i.val.mono e) ((L _).up i)
  have t : Keeps S.tests v := by
    intro x rel
    apply S.tests.lower (w.keeps rel)
    exact fun k => (L _).least _ (fun i => h _ i.property (x k))
  exact ⟨⟨v,m,t⟩,fun f a x => (L x).up ⟨f,a⟩,
    fun _ u x => (L x).least _ fun i => u _ i.property x⟩

end Arrow
end Independent.Family
