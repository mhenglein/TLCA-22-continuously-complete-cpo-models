import UniformCode
import UniformLower

/-! The two ground maps are lifted through the same split projection.
A missing map is compared with a row on every safe input. -/
namespace Independent.Uniform
variable {r : Nat}
open FiniteRange WitnessCube
variable {G : Stage r}

def root (G : Stage r) (x : G.E) : Point G := embed 0 x

theorem atRoot (x : G.E) : (root G x).get 0 = x := split (G := G) 0 x

def groundMap (G : Stage r) (f : G.E → G.E) (x : Point G) :=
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
  · rintro ⟨_,p⟩ j x h
    have v : (tests G).rel j (fun i => root G (x i)) := embedRel (n := 0) h
    have u := p v 0
    simp only [groundAt,atRoot] at u
    exact u
  intro h
  exact ⟨groundCont m,fun _ _ v => embedRel (n := 0) (h (v 0))⟩

theorem small (G : Stage r) : BoundedMaps (Point G) ∧ SmallMaps (2^r - 2) (Point G) :=
  through G.two (scott G).bc _ (criterion G)

theorem twoValues (G : Stage r) : SmallMaps 2 (Point G) :=
  fewer (by have := powTwo G.two; omega) (small G).2

theorem missing (e : Example G) : ¬ Code (groundMap G e.bad) :=
  fun h => e.breaks ((groundCode e.bm).mp h)

theorem represented (e : Example G) : Code (groundMap G e.good) :=
  (groundCode e.gm).mpr e.preserves

theorem exactValues (e : Example G) : Exactly (2^r - 1) (groundMap G e.bad) := by
  constructor
  · obtain ⟨xs,h,u⟩ := e.small
    refine ⟨xs.map (root G),by rwa [List.length_map],fun x => ?_⟩
    exact List.mem_map.mpr ⟨_,u (x.get 0),rfl⟩
  intro k h
  have no : ¬ k ≤ 2^r - 2 := fun le => missing e (fewer le (small G).2 _ (groundCont e.bm) h)
  omega

theorem sameRange (e : Example G) (y : Point G) :
    Occurs (groundMap G e.bad) y ↔ Occurs (groundMap G e.good) y := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨t,h⟩ := (e.same _).mp ⟨x.get 0,rfl⟩
    exact ⟨root G t,by rw [groundAt,h]; rfl⟩
  rintro ⟨x,rfl⟩
  obtain ⟨t,h⟩ := (e.same _).mpr ⟨x.get 0,rfl⟩
  exact ⟨root G t,by rw [groundAt,h]; rfl⟩

theorem safeAgree (e : Example G) {x : Point G} (u : Safe x) :
    groundMap G e.bad x = groundMap G e.good x := by
  have m : x.get 0 = G.zero := u 0
  unfold groundMap
  rw [m,e.equal]

theorem goodBelow (e : Example G) (x : Point G) : groundMap G e.good x ≤ x :=
  adj.mpr (e.below _)

theorem nontrivial (e : Example G) : ∃ x : Point G, x ≠ bottom G := by
  apply Classical.byContradiction
  intro h
  have all (x : Point G) : x = bottom G :=
    Classical.byContradiction (fun n => h ⟨x,n⟩)
  exact missing e ⟨bottom G,fun _ => (all _).trans (all _).symm⟩

end Independent.Uniform
