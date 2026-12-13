import UniformStage

/-! Every failed test contains a full truncated cube in the range,
even before constructing the model. No compactness assumption is needed. -/
namespace Independent.Uniform
open WitnessCube FiniteRange

variable {r : Nat} {D : Type} [Pos D] {f : D → D} {x : Fin r → D}

def readOutput (u : ¬ Bounded (fun i => f (x i))) (y : D) :
    Cube (List.finRange r) where
  has i := f (x i) ≤ y
  sub i _ := List.mem_finRange i
  miss := by
    apply Classical.byContradiction
    intro h
    exact u ⟨y,fun i => Classical.byContradiction fun n => h ⟨i,List.mem_finRange i,n⟩⟩

theorem realized (bc : BC D) (m : Mono f) (p : Proper x)
    (u : ¬ Bounded (fun i => f (x i))) (q : Cube (List.finRange r)) :
    ∃ z, readOutput u (f z) = q := by
  let P := fun t => ∃ i, q.has i ∧ x i = t
  have upper (i) (a : ¬ q.has i) : ∃ w, Upper P w ∧ ∀ k, k ≠ i → x k ≤ w := by
    obtain ⟨w,h⟩ := p i
    refine ⟨w,?_,h⟩
    rintro _ ⟨k,t,rfl⟩
    exact h k fun e => a (e ▸ t)
  obtain ⟨i,_,a⟩ := q.miss
  obtain ⟨w,v,_⟩ := upper i a
  obtain ⟨z,l⟩ := bc P ⟨w,v⟩
  refine ⟨z,Cube.ext (fun k => ⟨?_,fun b => m (l.up _ ⟨k,b,rfl⟩)⟩)⟩
  intro h
  apply Classical.byContradiction
  intro n
  obtain ⟨b,t,c⟩ := upper k n
  apply u
  refine ⟨f b,fun j => ?_⟩
  by_cases e : j = k
  · subst j; exact tr h (m (l.least _ t))
  exact m (c j e)

theorem lowerBound (bc : BC D) (m : Mono f) (p : Proper x)
    (u : ¬ Bounded (fun i => f (x i))) {k} (c : AtMost k f) : 2^r - 1 ≤ k := by
  obtain ⟨l,d,size,all⟩ := enumerate (List.nodup_finRange r)
  obtain ⟨ys,sz,cover⟩ := c
  have sub : ∀ q, q ∈ l → q ∈ ys.map (readOutput u) := by
    intro q _
    obtain ⟨z,e⟩ := realized bc m p u q
    exact List.mem_map.mpr ⟨_,cover z,e⟩
  have h := count d sub
  rw [List.length_map,size,List.length_finRange] at h
  exact Nat.le_trans h sz

theorem powTwo (h : 2 ≤ r) : 4 ≤ 2^r :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

theorem keepsSmall (bc : BC D) (R : Tests r D) (m : Mono f)
    {k : Nat} (sz : AtMost k f) (lt : k < 2^r - 1) : Keeps R f := by
  intro j a h
  apply R.bounded
  exact Classical.byContradiction fun no =>
    Nat.not_le_of_lt lt (lowerBound bc m (R.proper h) no sz)

theorem through [Action D] (two : 2 ≤ r) (bc : BC D) (R : Tests r D)
    (c : Criterion R) : BoundedMaps D ∧ SmallMaps (2^r - 2) D := by
  constructor
  · rintro f g ⟨b,h⟩
    exact (c f).mpr ⟨g,fun j x _ => R.bounded j ⟨b,fun i => h (x i)⟩⟩
  intro f g sz
  have := powTwo two
  exact (c f).mpr ⟨g,keepsSmall bc R g.mono sz (by omega)⟩

end Independent.Uniform
