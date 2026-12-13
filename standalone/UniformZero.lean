import UniformLift

/-! Application alone identifies the ground points and the least point.
One may then read off the order by using binary cuts. -/
namespace Independent.Uniform
variable {r : Nat}
open FiniteRange WitnessCube
variable {G : Stage r}

def Zero (p : Point G) := ∀ x, p ⬝ x = p

theorem rootZero (x : G.E) : Zero (root G x) := by
  intro y
  have e : embed 1 (up G 0 x) = root G x := sameEmb (G := G) (n := 0) x
  rw [← e,onFunction,e]
  rfl

theorem ofZero {p : Point G} (h : Zero p) : root G (p.get 0) = p := by
  let q := root G (p.get 0)
  have z : Zero q := rootZero _
  apply Point.ext
  intro n
  change q.get n = p.get n
  induction n with
  | zero => exact atRoot _
  | succ n ih =>
    apply Arrow.ext
    intro x
    change act G n (q.get (n+1)) x = act G n (p.get (n+1)) x
    rw [← onInput,← onInput,z,h,ih]

theorem rootInj {x y : G.E} (h : root G x = root G y) : x = y :=
  (atRoot x).symm.trans ((congrArg (fun a : Point G => a.get 0) h).trans (atRoot y))

theorem rootOrd (x y : G.E) : root G x ≤ root G y ↔ x ≤ y := by
  constructor
  · intro h
    have k := h 0
    rw [atRoot,atRoot] at k
    exact k
  exact fun h => embMono (G := G) (n := 0) h

structure Auto (f : Point G → Point G) : Prop where
  inj : ∀ ⦃x y⦄, f x = f y → x = y
  onto : ∀ y, ∃ x, f x = y
  app : ∀ a x, f (a ⬝ x) = f a ⬝ f x

theorem detects (e : Example G) (x y : Point G) :
    x ≤ y ↔ ∀ p, p ⬝ y = bottom G → p ⬝ x = bottom G := by
  constructor
  · exact fun h p r => Pos.anti (tr (am rr h) (by rw [r]; exact rr)) (least _)
  intro h
  apply Classical.byContradiction
  intro k
  obtain ⟨b,ne⟩ := nontrivial e
  obtain ⟨p,hp⟩ := WitnessCube.binary (twoValues G)
    _ (below y) (bottom G) b (least b)
  apply ne
  have s : p ⬝ y = bottom G := by rw [hp,test,ite_eq_left rr]
  have t := h p s
  rwa [hp,test,ite_eq_right k] at t

namespace Auto
variable {f : Point G → Point G} (a : Auto f)
include a

theorem zero (p) : Zero (f p) ↔ Zero p := by
  constructor
  · intro h x
    exact a.inj ((a.app _ _).trans (h _))
  intro h y
  obtain ⟨x,rfl⟩ := a.onto y
  rw [← a.app,h]

theorem fixesBottom (e : Example G) : f (bottom G) = bottom G := by
  have z : Zero (f (bottom G)) := (a.zero _).mpr (rootZero G.zero)
  let i : G.E := (f (bottom G)).get 0
  have h : root G i = f (bottom G) := ofZero z
  by_cases eq : i = G.zero
  · rw [← h,eq]; rfl
  obtain ⟨j,g,ne,m,t,s,v⟩ := e.swap i eq
  obtain ⟨p,hp⟩ := (groundCode m).mpr t
  obtain ⟨r,rfl⟩ := a.onto p
  obtain ⟨y,hy⟩ := a.onto (root G j)
  have b : r ⬝ bottom G = y := a.inj (by rw [a.app,← h,hp,groundAt,s,hy])
  have c : r ⬝ y = bottom G := a.inj (by rw [a.app,hy,hp,groundAt,v,h])
  have d := am (rr : r ≤ r) (least y)
  rw [b,c] at d
  exact (ne (rootInj (hy.symm.trans ((congrArg f (Pos.anti d (least y))).trans h.symm)))).elim

theorem order (e : Example G) (x y) : f x ≤ f y ↔ x ≤ y := by
  rw [detects e,detects e x y]
  constructor
  · intro u p h
    apply a.inj
    rw [a.app,a.fixesBottom e]
    apply u
    rw [← a.app,h,a.fixesBottom e]
  intro u p h
  obtain ⟨r,rfl⟩ := a.onto p
  rw [← a.app,u r (a.inj (by rw [a.app,h,a.fixesBottom e])),a.fixesBottom e]

end Auto
end Independent.Uniform
