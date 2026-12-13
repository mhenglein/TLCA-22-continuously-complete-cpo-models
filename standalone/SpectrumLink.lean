import SpectrumSix

/-! The rank-four link at one label of a rank-five table. We count
outputs of true pairs and triples, separately from other values. -/
namespace Independent.Spectrum.Reduced
open FiniteRange
universe u
variable {A D : Type u} [Pos D] {xs : List D} {ys : List A}

theorem linkPairs (u : Reduced 4 xs ys) (l : List D) (d : l.Nodup)
    (m : ∀ v, v ∈ xs → v ∈ l) :
    ∃ ps : List D, ps.Nodup ∧ 10 ≤ ps.length ∧
      ∀ v, v ∈ ps → (∃ j, j ∈ ys ∧ u.atom j = v) ∨ u.PairOut v := by
  have disjoint (v) (hv : v ∈ ys.map u.atom) (w) (hw : w ∈ u.pairs l) : v ≠ w := by
    obtain ⟨i,hi,j,hj,ne,rfl⟩ := (selected.mp hw).2
    intro e
    subst v
    exact (u.pair i hi j hj ne).1.2
      (List.mem_cons_of_mem _ (List.mem_append_left _ hv))
  have nd := (List.nodup_append.mp (List.nodup_cons.mp (u.edges (by decide)).1).2).1
  refine ⟨_,List.nodup_append.mpr ⟨nd,selectedND d,disjoint⟩,?_,?_⟩
  · rw [List.length_append,List.length_map]
    change 10 ≤ ys.length + (u.pairs l).length
    have b := u.pairCount (by decide) l m
    have s := u.large
    change ys.length * 3 ≤ (u.pairs l).length * (ys.length - 2) at b
    have four : 4 ≤ (u.pairs l).length := by
      apply Nat.le_of_not_gt
      intro lt
      have z := Nat.mul_le_mul_right (ys.length - 2)
        (show (u.pairs l).length ≤ 3 by omega)
      omega
    by_cases e : ys.length = 4
    · rw [e] at b; omega
    by_cases g : ys.length = 5
    · rw [g] at b; omega
    omega
  · intro v h
    exact (List.mem_append.mp h).imp List.mem_map.mp (fun hv => (selected.mp hv).2)

variable (t : Reduced 5 xs ys)
def Inside (v : D) :=
  ∃ u : List A, u ⊆ ys ∧ u.length ≤ 3 ∧ t.val u = v ∧
    ∃ i, i ∈ u ∧ ∃ j, j ∈ u ∧ i ≠ j

noncomputable def interior (l : List D) := select l t.Inside

theorem link (i) (hi : i ∈ ys) :
    ∃ (zs : List A) (u : Reduced 4 xs zs), (∀ j, j ∈ zs → j ∈ ys ∧ i ≠ j) ∧
      (∀ j, u.atom j = t.val [i,j]) ∧ ∀ v, u.val v = t.val (i :: v) := by
  classical
  let vs := ys.erase i
  have s : vs ⊆ ys := List.erase_subset
  have add (w : List A) (a : w ⊆ vs) : i :: w ⊆ ys :=
    List.cons_subset.mpr ⟨hi,a.trans s⟩
  have notOnly : 0 < vs.length := by
    have b := t.large
    unfold vs
    rw [List.length_erase_of_mem hi]
    omega
  have existsTable : ∃ tab : Table 4 xs vs, tab.atom = (fun j => t.val [i,j]) ∧
      tab.val = (fun v => t.val (i :: v)) := by
    refine ⟨{
      atom := fun j => t.val [i,j]
      val := fun v => t.val (i :: v)
      row := fun u a b => t.row _ (add _ a) (by simp; omega)
      up := ?_
      inc := ?_
      mem := fun j m => t.row [i,j] (by simp [hi,s m]) (by simp)
      single := fun _ _ => rr
      no := ?_ },rfl,rfl⟩
    · intro u a b j hj
      exact t.inc [i,j] _ (by simp [hj]) (add _ a) (by simp; omega) (by simp)
    · intro u v e a b c
      exact t.inc _ _ (List.cons_subset.mpr ⟨by simp,fun _ h =>
        List.mem_cons_of_mem i (e h)⟩) (add _ a) (by simp; omega) (by simp; omega)
    intro w hw all
    apply t.no _ hw
    intro j hj
    by_cases e : j = i
    · subst j
      obtain ⟨k,hk⟩ := List.length_pos_iff_exists_mem.mp notOnly
      exact tr (t.up [i,k] (by simp [hi,s hk]) (by simp) _ (by simp)) (all k hk)
    exact tr (t.up [i,j] (by simp [hi,hj]) (by simp) _ (by simp))
      (all j ((List.mem_erase_of_ne e).mpr hj))
  obtain ⟨tab,ea,ev⟩ := existsTable
  obtain ⟨zs,u,a,b,c⟩ := reduceSub tab (t.nd.erase i)
  refine ⟨zs,u,fun j hj => ⟨s (a hj),fun e => t.nd.not_mem_erase (e.symm ▸ a hj)⟩,
    fun j => congrFun (b.trans ea) j,fun v => congrFun (c.trans ev) v⟩

theorem localTen (l : List D) (d : l.Nodup) (m : ∀ v, v ∈ xs → v ∈ l)
    (i) (hi : i ∈ ys) :
    10 ≤ tot (t.interior l) (fun v => one (t.atom i ≤ v)) := by
  obtain ⟨zs,u,a,b,c⟩ := t.link i hi
  obtain ⟨ps,nd,n,h⟩ := u.linkPairs l d m
  apply Nat.le_trans n
  apply hits _ nd
  intro v hv
  have inside : ∃ w : List A, w ⊆ ys ∧ w.length ≤ 3 ∧ t.val w = v ∧
      i ∈ w ∧ ∃ j, j ∈ w ∧ i ≠ j := by
    rcases h v hv with ⟨j,hj,rfl⟩ | ⟨j,hj,k,hk,_,rfl⟩
    · exact ⟨[i,j],by simp [hi,(a j hj).1],by simp,(b j).symm,by simp,
        j,by simp,(a j hj).2⟩
    exact ⟨[i,j,k],by simp [hi,(a j hj).1,(a k hk).1],by simp,(c [j,k]).symm,
      by simp,j,by simp,(a j hj).2⟩
  obtain ⟨w,s,len,rfl,p,q⟩ := inside
  exact ⟨selected.mpr ⟨m _ (t.row _ s (by omega)),w,s,len,rfl,i,p,q⟩,
    t.up _ s (by omega) i p⟩

end Independent.Spectrum.Reduced
