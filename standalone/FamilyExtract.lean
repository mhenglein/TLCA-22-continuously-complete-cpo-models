import FamilyComplex

/-! The faces of a minimal family of incompatible step codes are
precisely the subfamilies whose triggers are bounded. The face condition
is on inputs, whereas every proper subfamily of codes has a bound. -/
namespace Independent.Family
open WitnessCube FiniteRange Spectrum
universe u
variable {D : Type u} [Pos D] [Action D] {s : Scott D} {f : D → D}

namespace Data

abbrev label (z : Conflict s f) := Fin z.ys.length

def input (z : Conflict s f) (i : label z) := (z.ys.get i).k

def faces (z : Conflict s f) : Complex z.ys.length where
  two := z.bad.two
  face p := ∃ w, ∀ i, p.has i → input z i ≤ w
  down := fun _ _ a ⟨w,e⟩ => ⟨w,fun i m => e i (a i m)⟩
  single i := ⟨input z i,fun _ e => (show _ = i from e).symm ▸ rr⟩

variable (z : Conflict s f)

theorem unbounded (M : Core D) (r : Reflects D) :
    ¬ Bounded (fun i => f (input z i)) := by
  rintro ⟨w,e⟩
  apply z.bad.no
  refine ⟨M.K ⬝ w,fun i hi => (i.le r).mpr ?_⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hi
  rw [M.k]
  exact tr (z.ys.get j).below (e j)

theorem upper (M : Core D) (r : Reflects D) (h : Cont f)
    {n} (c : AtMost n f) : (faces z).Fits n :=
  (faces z).fromFailure s.bc h.mono (fun p => p.property) (unbounded z M r) c

def active (M : Core D) (r : Reflects D) (c : Cont f) (x : D) :
    (faces z).Input :=
  ⟨⟨fun i => input z i ≤ x,fun _ _ => List.mem_finRange _,by
      apply Classical.byContradiction
      intro n
      exact unbounded z M r ⟨f x,fun i => c.mono
        (Classical.byContradiction fun e => n ⟨i,List.mem_finRange _,e⟩)⟩⟩,
   x,fun _ h => h⟩

/-- At a directed supremum, all finitely many active tests hold already
at one member. The index type need not be countable. -/
theorem stabilize {I : Type u} {v : I → D} {x} (d : Dir v) (l : Lim v x) :
    ∃ j, ∀ i, input z i ≤ x → input z i ≤ v j := by
  have go (ys : List (label z)) :
      ∃ j, ∀ i, i ∈ ys → input z i ≤ x → input z i ≤ v j := by
    induction ys with
    | nil =>
      obtain ⟨j⟩ := d.1
      exact ⟨j,by simp⟩
    | cons i ys ih =>
      obtain ⟨j,h⟩ := ih
      by_cases e : input z i ≤ x
      · obtain ⟨k,hk⟩ := (z.ys.get i).input v d l e
        obtain ⟨b,p,q⟩ := d.2 j k
        refine ⟨b,fun a m u => ?_⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact tr hk q
        exact tr (h a m u) p
      exact ⟨j,fun a m u => h _ ((List.mem_cons.mp m).resolve_left
        (fun eq => e (eq ▸ u))) u⟩
  obtain ⟨j,h⟩ := go (List.finRange z.ys.length)
  exact ⟨j,fun i => h i (List.mem_finRange _)⟩

/-- Embed any proper subset of the step indices by taking a join of
codes. This uses minimality of the incompatible code family. -/
theorem pack :
    ∃ e : Subset z.ys.length → D, (∀ ⦃p q⦄, p ≤ q → e p ≤ e q) ∧
      ∀ (p : Subset z.ys.length) i, p.has i → (z.ys.get i).point ≤ e p := by
  let P (p : Subset z.ys.length) (v : D) :=
    ∃ i, p.has i ∧ (z.ys.get i).point = v
  have ex (p : Subset z.ys.length) : ∃ v, Join (P p) v := by
    obtain ⟨i,_,n⟩ := p.miss
    obtain ⟨b,h⟩ := z.bad.drop _ (z.ys.get_mem i)
    apply s.bc
    refine ⟨b,?_⟩
    rintro _ ⟨j,hj,rfl⟩
    apply h _ (z.ys.get_mem j)
    intro eq
    have e : j = i := Fin.ext (z.bad.unique.eq_of_getElem_eq j.isLt i.isLt eq)
    exact n (e ▸ hj)
  let e p := (ex p).choose
  have spec p : Join (P p) (e p) := (ex p).choose_spec
  refine ⟨e,?_,fun p i h => (spec p).up _ ⟨i,h,rfl⟩⟩
  intro p q m
  apply (spec p).least
  rintro _ ⟨i,h,rfl⟩
  exact (spec q).up _ ⟨i,m i h,rfl⟩

/-- Every assignment gives a missing continuous map with no more outputs. -/
theorem lower (M : Core D) (r : Reflects D) (c : Cont f)
    {n} (a : (faces z).Fits n) : ¬ SmallMaps n D := by
  obtain ⟨C,vs,b,l⟩ := a
  obtain ⟨e,mono,inc⟩ := pack z
  let g x := e (C.value (active z M r c x))
  have cont : Cont g := by
    constructor
    · intro x y h
      exact mono (C.inc (p := active z M r c x) (q := active z M r c y)
        (fun _ hi => tr hi h))
    intro I v x d u w hw
    obtain ⟨j,hj⟩ := stabilize z d u
    exact tr (mono (C.inc (p := active z M r c x)
      (q := active z M r c (v j)) hj)) (hw j)
  have size : AtMost n g :=
    ⟨vs.map e,by simpa using b,fun x => List.mem_map.mpr ⟨_,l (active z M r c x),rfl⟩⟩
  intro all
  obtain ⟨p,hp⟩ := all g cont size
  apply z.bad.no
  refine ⟨M.S ⬝ p ⬝ M.ident,fun i hi => (i.le r).mpr ?_⟩
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hi
  rw [M.s,M.ident_app,hp]
  exact ((z.ys.get j).le r).mp (inc _ j (C.extensive (active z M r c (input z j)) j rr))

end Data

theorem extract [Complete D] (s : Scott D) (M : Core D) (r : Reflects D)
    (two : SmallMaps 2 D) {n} (h : First D n) : ∃ m, ∃ A : Complex m, A.Minimum n := by
  obtain ⟨sm,bad⟩ := h
  apply Classical.byContradiction
  intro no
  apply bad
  intro f c size
  apply Classical.byContradiction
  intro missing
  obtain ⟨z⟩ := conflict s M r two c missing
  exact no ⟨_,Data.faces z,Data.upper z M r c size,fun a => Data.lower z M r c a sm⟩

end Independent.Family
