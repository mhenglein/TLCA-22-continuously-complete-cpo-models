import FamilyCode

/-! Lift a single ground map along the section at level zero. -/
namespace Independent.Family
variable {r : Nat} {K : Complex r}
open FiniteRange WitnessCube
variable {G : Stage K}

def root (G : Stage K) (x : G.E) : Point G := embed 0 x

theorem atRoot (x : G.E) : (root G x).get 0 = x := split (G := G) 0 x

def groundMap (G : Stage K) (f : G.E → G.E) (x : Point G) :=
  root G (f (x.get 0))

theorem groundCont {f : G.E → G.E} (m : Mono f) : Cont (groundMap G f) := by
  refine ⟨fun _ _ h => embMono (m (h 0)),?_⟩
  intro I s x d l y h
  obtain ⟨i,e⟩ := attained d l 0
  unfold groundMap
  rw [e]
  exact h i

theorem groundAt (f : G.E → G.E) (x : G.E) :
    groundMap G f (root G x) = root G (f x) := by
  unfold groundMap; rw [atRoot]

theorem groundCode {f : G.E → G.E} (m : Mono f) :
    Code (groundMap G f) ↔ Keeps G.tests f := by
  rw [criterion]
  constructor
  · rintro ⟨_,p⟩ x h
    have v : (tests G).rel (fun i => root G (x i)) := embedRel (n := 0) h
    have u := p v 0
    simp only [groundAt,atRoot] at u
    exact u
  intro h
  exact ⟨groundCont m,fun _ v => embedRel (n := 0) (h (v 0))⟩

end Independent.Family
