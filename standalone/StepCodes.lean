import CubeObstruction
import Glue

/-! Reconstructing a continuous self-map from an upper bound on its
compact step codes. The meet in the proof is a meet of codes. -/

namespace Independent.WitnessCube
open FiniteRange
universe u
variable {D : Type u} [Pos D]

abbrev Approx (x : D) := {k : D // Compact k ∧ k ≤ x}

structure Scott (D : Type u) [Pos D] where
  bot : D
  least : ∀ x, bot ≤ x
  bc : BC D
  alg (x : D) : Dir (fun k : Approx x => k.val) ∧ Lim (fun k : Approx x => k.val) x

variable [Action D]

def Reflects (D : Type u) [Pos D] [Action D] :=
  ∀ ⦃p q : D⦄, (∀ t, p ⬝ t ≤ q ⬝ t) → p ≤ q

open Classical
noncomputable def test (P : D → Prop) (a b x : D) := if P x then a else b

theorem binary (two : SmallMaps 2 D) (P : D → Prop) (lo : Lower P) (a b : D)
    (h : a ≤ b) : Code (test P a b) := by
  apply two
  · exact lo.branch (constC a) (constC b) (fun _ _ => h)
  refine ⟨[a,b],Nat.le_refl _,fun x => ?_⟩
  unfold test
  split <;> simp

structure Step (s : Scott D) (f : D → D) where
  k : D
  b : D
  point : D
  input : Compact k
  output : Compact b
  below : b ≤ f k
  row (x : D) : point ⬝ x = test (fun t => ¬ k ≤ t) s.bot b x

variable {s : Scott D} {f : D → D}

theorem Step.fires (i : Step s f) {x} (k : i.k ≤ x) : i.point ⬝ x = i.b := by
  rw [i.row,test,ite_eq_right (not_not_intro k)]

theorem Step.le (i : Step s f) (r : Reflects D) {p : D} :
    i.point ≤ p ↔ i.b ≤ p ⬝ i.k := by
  constructor
  · intro h
    rw [← i.fires (rr : i.k ≤ i.k)]
    exact am h rr
  intro h
  apply r
  intro x
  by_cases k : i.k ≤ x
  · rw [i.fires k]
    exact tr h (am rr k)
  rw [i.row,test,ite_eq_left k]
  exact s.least _

theorem Step.compact (i : Step s f) (r : Reflects D) : Compact i.point := by
  intro ι v x d l h
  obtain ⟨j,hj⟩ := i.output _ ((Action.col i.k).map d) ((Action.col i.k).lim d l)
    ((i.le r).mp h)
  exact ⟨j,(i.le r).mpr hj⟩

theorem dominates (c : Cont f) (two : SmallMaps 2 D) (r : Reflects D) (p : D) :
    (∀ i : Step s f, i.point ≤ p) ↔ ∀ x, f x ≤ p ⬝ x := by
  constructor
  · intro h x
    obtain ⟨d,l⟩ := s.alg x
    apply (c.lim d l).least
    intro k
    apply (s.alg (f k.val)).2.least
    intro b
    obtain ⟨a,ha⟩ := binary two _ (avoids k.property.1) s.bot b.val (s.least _)
    let i : Step s f := ⟨k.val,b.val,a,k.property.1,b.property.1,b.property.2,ha⟩
    exact tr ((i.le r).mp (h i)) (am rr k.property.2)
  · exact fun h i => (i.le r).mpr (tr i.below (h i.k))

/-- The least upper bound of the compact step codes already represents f.
We compare with a separate diagonal application for each argument t. -/
theorem ofUpper (M : Core D) (r : Reflects D) (two : SmallMaps 2 D) (c : Cont f)
    (h : Bounded (Step.point (s := s) (f := f))) : Code f := by
  obtain ⟨z,hz⟩ := h
  let P := Occurs (Step.point (s := s) (f := f))
  have bound : Upper P z := by
    rintro _ ⟨i,rfl⟩
    exact hz i
  obtain ⟨p,hp⟩ := s.bc P ⟨z,bound⟩
  have step (i : Step s f) : i.point ≤ p := hp.up _ ⟨i,rfl⟩
  have dom := (dominates c two r p).mp step
  refine ⟨p,fun t => Pos.anti ?_ (dom t)⟩
  let l := M.K ⬝ f t
  obtain ⟨v,m⟩ := s.bc (fun w => w ≤ p ∧ w ≤ l) ⟨p,fun _ e => e.1⟩
  have vp : v ≤ p := m.least _ (fun _ e => e.1)
  have vl : v ≤ l := m.least _ (fun _ e => e.2)
  obtain ⟨q,hq⟩ := binary two _ (below t) v p vp
  let a := M.S ⬝ q ⬝ M.ident
  have act (x) : a ⬝ x = (if x ≤ t then v else p) ⬝ x := by
    unfold a
    rw [M.s,M.ident_app,hq,test]
  have pa : p ≤ a := by
    apply hp.least
    rintro _ ⟨i,rfl⟩
    apply (i.le r).mpr
    rw [act]
    split
    · rename_i kt
      have il : i.point ≤ l := by
        apply (i.le r).mpr
        change i.b ≤ M.K ⬝ f t ⬝ i.k
        rw [M.k]
        exact tr i.below (c.mono kt)
      exact (i.le r).mp (m.up _ ⟨step i,il⟩)
    · exact (i.le r).mp (step i)
  have low : p ⬝ t ≤ a ⬝ t := am pa rr
  rw [act,ite_eq_left rr] at low
  have final : p ⬝ t ≤ M.K ⬝ f t ⬝ t := tr low (am vl rr)
  rwa [M.k] at final

theorem rowBound (s : Scott D) (M : Core D) (r : Reflects D) (two : SmallMaps 2 D)
    (c : Cont f) : Code f ↔ ∃ p : D, ∀ x, f x ≤ p ⬝ x := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p,fun x => by rw [h]; exact rr⟩
  rintro ⟨p,h⟩
  exact ofUpper (s := s) M r two c ⟨p,(dominates c two r p).mpr h⟩

theorem boundedMaps (s : Scott D) (M : Core D) (r : Reflects D)
    (two : SmallMaps 2 D) : BoundedMaps D := by
  rintro f c ⟨b,h⟩
  exact (rowBound s M r two c).mpr ⟨M.K ⬝ b,fun x => by rw [M.k]; exact h x⟩

end Independent.WitnessCube
