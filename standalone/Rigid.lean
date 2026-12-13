import RigidPairs

/-! Recover the order by binary cuts. Recover arbitrarily large points
one finite token at a time. -/
namespace Independent.Eta.Rigid
open Web (Label Token)
open Web.Label Web.Token

theorem detects (x y : D) :
    x ≤ y ↔ ∀ p : D, p ⬝ y = bottom → p ⬝ x = bottom := by
  constructor
  · intro h p e
    exact Pos.anti (tr (am rr h) (by rw [e]; exact rr)) (least _)
  · intro k
    apply Classical.byContradiction
    intro no
    obtain ⟨p,h⟩ := binary _ (below y) bottom (mark A) (least _)
    have e := k p (by simp only [h,show y ≤ y from rr, ↓reduceIte])
    simp only [h,no, ↓reduceIte] at e
    have t : (bottom : D).has (atom A) := by rw [← e]; exact hit A
    exact t

theorem probe (p : D) {u} (g : Legal .chain u) (t : Token) :
    p.has (rule u t) ↔ (p ⬝ base g).has t := by
  constructor
  · intro k
    exact ⟨u,k,cover g⟩
  · intro h
    have k : (graph (rowMap p)).has (rule u t) := ⟨g,h⟩
    rwa [appGraph] at k

namespace Auto
variable {f : D → D} (a : Auto f)
include a

theorem order (x y : D) : f x ≤ f y ↔ x ≤ y := by
  rw [detects,detects x y]
  constructor
  · intro h p k
    apply a.inj
    rw [a.app,a.empty]
    apply h
    rw [← a.app,k,a.empty]
  · intro h q k
    obtain ⟨p,rfl⟩ := a.onto q
    rw [← a.app,h p (a.inj (by rw [a.app,k,a.empty])),a.empty]

/-- The least point containing a finite list is fixed once each token
in the list has invariant membership in every point. -/
theorem basis {u} (g : Legal .chain u)
    (ih : ∀ i, i ∈ u → ∀ p, (f p).has i ↔ p.has i) : f (base g) = base g := by
  apply Pos.anti
  · obtain ⟨z,e⟩ := a.onto (base g)
    suffices base g ≤ z by
      exact tr ((a.order _ _).mpr this) (by rw [e]; exact rr)
    apply baseLe
    intro i hi
    apply (ih i hi z).mp
    rw [e]
    exact cover g i hi
  · exact baseLe g fun i hi => (ih i hi _).mpr (cover g i hi)

theorem token (t : Token) (p : D) : (f p).has t ↔ p.has t := by
  cases t with
  | atom i =>
    rw [← markLe,← markLe]
    have e := a.order (mark i) p
    rwa [a.marks] at e
  | rule u b =>
    by_cases g : Legal .chain u
    · have fixed := a.basis g fun i hi x => token i x
      rw [probe _ g,probe _ g]
      have e : f (p ⬝ base g) = f p ⬝ base g := by rw [a.app,fixed]
      rw [← e]
      exact token b _
    · exact iff_of_false (fun h => g (valid.mp ((f p).good h)).2)
        (fun h => g (valid.mp (p.good h)).2)
termination_by sizeOf t
decreasing_by
  all_goals subst_vars; simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hi; omega)

end Auto

/-- Application alone has trivial automorphism group. -/
theorem rigid (f : D → D)
    (inj : ∀ ⦃x y⦄, f x = f y → x = y) (onto : ∀ y, ∃ x, f x = y)
    (app : ∀ p x, f (p ⬝ x) = f p ⬝ f x) : f = id := by
  have a : Auto f := ⟨inj,onto,app⟩
  funext p
  exact Pos.anti (fun t => (a.token t p).mp) (fun t => (a.token t p).mpr)

end Independent.Eta.Rigid
