import Quantitative

/-! Choose a trigger obstruction by cardinality, inside a fixed minimal family
of incompatible step codes. The two minimality conditions differ. -/
namespace Independent.Spectrum
open FiniteRange WitnessCube
universe u
variable {A D : Type u} [Pos D]

theorem leastSize (P : Nat → Prop) {n} (h : P n) :
    ∃ k, P k ∧ ∀ m, P m → k ≤ m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : ∃ m, m < n ∧ P m
    · obtain ⟨m,lt,pm⟩ := e
      exact ih m lt pm
    exact ⟨n,h,fun m pm => Nat.le_of_not_gt fun lt => e ⟨m,lt,pm⟩⟩

def Local (v : A → D) (ys : List A) (r : Nat) :=
  ∀ xs : List A, xs ⊆ ys → xs.length < r → ListBound v xs

theorem shortest (bot : D) (v : A → D) (ys : List A) (no : ¬ ListBound v ys) :
    ∃ t, t ⊆ ys ∧ Obstruction v t ∧ Local v ys t.length := by
  let P (n : Nat) := ∃ t : List A, t ⊆ ys ∧ ¬ ListBound v t ∧ t.length = n
  obtain ⟨n,⟨zs,sub,bad,len⟩,le⟩ := leastSize P (n := ys.length)
    ⟨ys,fun _ h => h,no,rfl⟩
  obtain ⟨t,ht,sz,ob⟩ := minimize bot v zs bad
  refine ⟨t,fun _ h => sub (ht _ h),ob,?_⟩
  intro xs hx small
  apply Classical.byContradiction
  intro fail
  have lower := le _ ⟨xs,hx,fail,rfl⟩
  omega

variable [Action D] {s : Scott D} {f : D → D}

structure Conflict (s : Scott D) (f : D → D) where
  ys : List (Step s f)
  bad : Obstruction Step.point ys
  t : List (Step s f)
  sub : t ⊆ ys
  inputs : Obstruction Step.k t
  short : Local Step.k ys t.length

theorem conflict [Complete D] (s : Scott D) (M : Core D) (r : Reflects D)
    (two : SmallMaps 2 D) (c : Cont f) (no : ¬ Code f) :
    Nonempty (Conflict s f) := by
  have u : ¬ Bounded (Step.point (s := s) (f := f)) :=
    fun h => no (ofUpper M r two c h)
  obtain ⟨xs,h⟩ := finiteObstruction s.bc _ u
  obtain ⟨ys,_,_,ob⟩ := minimize s.bot Step.point xs h
  obtain ⟨t,sub,ot,l⟩ := shortest s.bot Step.k ys (triggers M r c ys ob.no)
  exact ⟨⟨ys,ob,t,sub,ot,l⟩⟩

/-- The diagonal needs only an inclusion-minimal trigger obstruction,
so it also works for the particular shortest one. -/
theorem Conflict.cube (z : Conflict s f) (M : Core D) (r : Reflects D) :
    MissingCube D z.t.length := by
  have ne := List.length_pos_iff_exists_mem.mp
    (Nat.lt_of_lt_of_le (by decide : 0 < 2) z.inputs.two)
  let left : Face Step.k z.t z.t :=
    ⟨z.inputs,fun _ h => h,ne,z.inputs.unique,fun i _ => i.input⟩
  let right : Face Step.point z.ys z.t :=
    ⟨z.bad,fun _ hi => z.sub hi,ne,z.inputs.unique,fun i _ => i.compact r⟩
  let a := left.copy s.bc
  let b := right.copy s.bc
  refine ⟨Step s f,z.t,a,b,z.inputs.unique,rfl,
    transferCont a b,transferSize z.inputs.unique a b,?_⟩
  rintro ⟨p,hp⟩
  apply z.bad.no
  refine ⟨M.S ⬝ p ⬝ M.ident,fun i hi => (i.le r).mpr ?_⟩
  rw [M.s,M.ident_app,hp,transfer]
  apply (i.le r).mp
  apply right.inc s.bc _ i hi
  by_cases m : i ∈ z.t
  · exact .inr ⟨m,rr,fun _ hj n => (n hj).elim⟩
  exact .inl m

end Independent.Spectrum
