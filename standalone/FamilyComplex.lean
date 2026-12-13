import SpectrumGap

/-! A finite downward closed family of proper subsets. A compression is
an increasing assignment of a proper superset or the same set to each
face. Its values need not themselves be faces. -/
namespace Independent.Family
open WitnessCube FiniteRange
universe u
variable {m : Nat}

abbrev Subset (m : Nat) := Cube (List.finRange m)

def blank (h : 2 ≤ m) : Subset m :=
  ⟨fun _ => False,fun i _ => List.mem_finRange _,⟨⟨0,by omega⟩,List.mem_finRange _,not_false⟩⟩

def atom (h : 2 ≤ m) (i : Fin m) : Subset m where
  has j := j = i
  sub _ _ := List.mem_finRange _
  miss := by
    let a : Fin m := ⟨0,by omega⟩
    let b : Fin m := ⟨1,by omega⟩
    by_cases e : a = i
    · exact ⟨b,List.mem_finRange _,fun q => by
        have := congrArg Fin.val (q.trans e.symm)
        exact absurd this (by decide : (1:Nat) ≠ 0)⟩
    exact ⟨a,List.mem_finRange _,e⟩

structure Complex (m : Nat) where
  two : 2 ≤ m
  face : Subset m → Prop
  down : ∀ ⦃p q⦄, p ≤ q → face q → face p
  single (i) : face (atom two i)

namespace Complex
variable (A : Complex m)

abbrev Input := {q : Subset m // A.face q}

def empty : A.Input :=
  ⟨blank A.two,A.down (fun _ h => False.elim h) (A.single ⟨0,by have := A.two; omega⟩)⟩

def point (i : Fin m) : A.Input := ⟨atom A.two i,A.single i⟩

structure Assignment where
  value : A.Input → Subset m
  inc : ∀ ⦃p q : A.Input⦄, p.val ≤ q.val → value p ≤ value q
  extensive : ∀ p, p.val ≤ value p

def Fits (n : Nat) := ∃ C : A.Assignment, AtMost n C.value

def Minimum (n : Nat) := A.Fits n ∧ ¬ A.Fits (n-1)

/-- Every face has a common bound in the tuple. -/
def Admissible {D : Type u} [Pos D] (x : Fin m → D) :=
  ∀ p : A.Input, ∃ z, ∀ i, p.val.has i → x i ≤ z

theorem hasMinimum : ∃ n, A.Minimum n := by
  obtain ⟨vs,_,_,all⟩ := enumerate (List.nodup_finRange m)
  let id : A.Assignment := ⟨Subtype.val,fun _ _ h => h,fun _ => rr⟩
  obtain ⟨n,h,k⟩ := Spectrum.leastSize A.Fits (n := vs.length)
    ⟨id,vs,Nat.le_refl _,fun p => all _⟩
  refine ⟨n,h,fun e => ?_⟩
  obtain ⟨c,ys,s,m⟩ := h
  have := List.length_pos_iff_exists_mem.mpr ⟨_,m A.empty⟩
  have := k _ e
  omega

theorem noTwo : ¬ A.Fits 2 := by
  rintro ⟨c,l,b,h⟩
  let x := c.value A.empty
  obtain ⟨i,_,hi⟩ := x.miss
  let y := c.value (A.point i)
  obtain ⟨j,_,hj⟩ := y.miss
  let z := c.value (A.point j)
  have ij : y.has i := c.extensive (A.point i) i rfl
  have jz : z.has j := c.extensive (A.point j) j rfl
  have xy : x ≤ y := c.inc (p := A.empty) (q := A.point i) (fun _ e => False.elim e)
  have d : [x,y,z].Nodup := by
    have a : x ≠ y := fun e => hi (e.symm ▸ ij)
    have w : y ≠ z := fun e => hj (e.symm ▸ jz)
    have s : x ≠ z := fun e => hj (xy j (e.symm ▸ jz))
    simp [a,w,s]
  have g := count d (ys := l) fun _ e =>
    (show [x,y,z] ⊆ l by simp [x,y,z,h _]) e
  simp only [List.length_cons,List.length_nil] at g
  omega

variable {D : Type u} [Pos D] {x : Fin m → D} {f : D → D}

def read (h : ¬ Bounded (fun i => f (x i))) (y : D) : Subset m where
  has i := f (x i) ≤ y
  sub _ _ := List.mem_finRange _
  miss := by
    apply Classical.byContradiction
    intro e
    exact h ⟨y,fun i => Classical.byContradiction fun n => e ⟨i,List.mem_finRange i,n⟩⟩

/-- Only bounded joins, monotonicity, and the specified face bounds
are needed for this direction. -/
theorem fromFailure (bc : BC D) (mono : Mono f) (a : A.Admissible x)
    (h : ¬ Bounded (fun i => f (x i))) {n} (size : AtMost n f) : A.Fits n := by
  let P (p : A.Input) (z : D) := ∃ i, p.val.has i ∧ x i = z
  have ex (p : A.Input) : ∃ z, Join (P p) z := by
    obtain ⟨w,b⟩ := a p
    apply bc
    refine ⟨w,?_⟩
    rintro _ ⟨i,m,rfl⟩
    exact b i m
  let j p := (ex p).choose
  have spec p : Join (P p) (j p) := (ex p).choose_spec
  have inc (p q : A.Input) (b : p.val ≤ q.val) : j p ≤ j q := by
    apply (spec p).least
    rintro _ ⟨i,t,rfl⟩
    exact (spec q).up _ ⟨i,b i t,rfl⟩
  let c : A.Assignment := {
    value := fun p => read h (f (j p))
    inc := fun p q b i y => tr y (mono (inc p q b))
    extensive := fun p i y => mono ((spec p).up _ ⟨i,y,rfl⟩) }
  obtain ⟨ys,b,v⟩ := size
  exact ⟨c,ys.map (read h),by simpa using b,fun p => List.mem_map.mpr ⟨_,v (j p),rfl⟩⟩

end Complex
end Independent.Family
