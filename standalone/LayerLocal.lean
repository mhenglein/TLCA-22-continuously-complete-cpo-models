import SpectrumThirty

/-! In a reduced table of rank six, restrict to inputs containing a fixed
label and reduce again. The smaller table may have fewer than m-1 labels. -/
namespace Independent.Spectrum
open FiniteRange
universe u
variable {A D : Type u} [Pos D] {xs : List D} {ys : List A}

/-- The old rank-five counts, including all surviving singletons. -/
theorem localBounds {r q n : Nat} (large : 5 ≤ r)
    (pairs : r * 4 ≤ q * (r - 3)) (inc : r * 10 + q ≤ n * (r - 2)) :
    14 ≤ r + q ∧ 23 ≤ r + n := by
  have four : 4 ≤ q := by
    apply Nat.le_of_not_gt
    intro lt
    have := Nat.mul_le_mul_right (r - 3) (show q ≤ 3 by omega)
    omega
  have ten : 10 ≤ n := by
    apply Nat.le_of_not_gt
    intro lt
    have := Nat.mul_le_mul_right (r - 2) (show n ≤ 9 by omega)
    omega
  by_cases e : r = 5
  · subst r; omega
  by_cases e : r = 6
  · subst r; omega
  by_cases e : r = 7
  · subst r; omega
  by_cases e : r = 8
  · subst r; omega
  by_cases e : r = 9
  · subst r; omega
  by_cases e : r = 10
  · subst r; omega
  by_cases e : r = 11
  · subst r; omega
  by_cases e : r = 12
  · subst r; omega
  omega

namespace Reduced
variable (t : Reduced 6 xs ys)

/-- Values on inputs with at least two distinct labels and length at most b. -/
def Layer (b : Nat) (v : D) :=
  ∃ u : List A, u ⊆ ys ∧ u.length ≤ b ∧ t.val u = v ∧
    ∃ i, i ∈ u ∧ ∃ j, j ∈ u ∧ i ≠ j

noncomputable def layer (b : Nat) (l : List D) := select l (t.Layer b)

theorem above (i) (hi : i ∈ ys) :
    ∃ (zs : List A) (u : Reduced 5 xs zs), (∀ j, j ∈ zs → j ∈ ys ∧ i ≠ j) ∧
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
  have existsTable : ∃ tab : Table 5 xs vs, tab.atom = (fun j => t.val [i,j]) ∧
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

/-- A rank-five pair is also a rank-five interior value. -/
theorem pairInside (u : Reduced 5 xs ys) {v : D} (h : u.PairOut v) : u.Inside v := by
  obtain ⟨i,hi,j,hj,ne,rfl⟩ := h
  exact ⟨[i,j],by simp [hi,hj],by simp,rfl,i,by simp,j,by simp,ne⟩

theorem localCounts (l : List D) (d : l.Nodup) (m : ∀ v, v ∈ xs → v ∈ l)
    (i) (hi : i ∈ ys) :
    14 ≤ tot (t.layer 3 l) (fun v => one (t.atom i ≤ v)) ∧
    23 ≤ tot (t.layer 4 l) (fun v => one (t.atom i ≤ v)) := by
  obtain ⟨zs,u,a,b,c⟩ := t.above i hi
  have h := localBounds u.large (u.pairCount (by decide) l m) (u.incidences l d m)
  have single := (List.nodup_append.mp (List.nodup_cons.mp (u.edges (by decide)).1).2).1
  have combine (p : D → Prop) (k : Nat) (two : 2 ≤ k) (four : k ≤ 4)
      (ins : ∀ v, p v → u.Inside v)
      (len : ∀ v, p v → ∃ w : List A, w ⊆ zs ∧ w.length < k ∧ u.val w = v ∧ ∃ j, j ∈ w) :
      zs.length + (select l p).length ≤ tot (t.layer k l) (fun v => one (t.atom i ≤ v)) := by
    have dis (v) (hv : v ∈ zs.map u.atom) (w) (hw : w ∈ select l p) : v ≠ w := by
      rintro rfl
      exact (u.disjoint (ins _ (selected.mp hw).2)).2
        (List.mem_cons_of_mem _ (List.mem_append_left _ hv))
    have nd := List.nodup_append.mpr ⟨single,selectedND (p := p) d,dis⟩
    rw [← List.length_map (f := u.atom),← List.length_append]
    apply hits _ nd
    intro v hv
    have e : ∃ w : List A, w ⊆ zs ∧ w.length < k ∧ u.val w = v ∧ ∃ j, j ∈ w := by
      rcases List.mem_append.mp hv with ha | ha
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
        exact ⟨[j],by simp [hj],by simp; omega,(c [j]).trans (b j).symm,j,by simp⟩
      exact len v (selected.mp ha).2
    obtain ⟨w,s,n,rfl,j,hj⟩ := e
    rw [c]
    have incl : i :: w ⊆ ys :=
      List.cons_subset.mpr ⟨hi,fun z hz => (a z (s hz)).1⟩
    have short : (i :: w).length < 6 := by simp; omega
    refine ⟨selected.mpr ⟨m _ (t.row _ incl short),i :: w,incl,by simp; omega,rfl,
      i,by simp,j,by simp [hj],(a j (s hj)).2⟩, t.up _ incl short _ (by simp)⟩
  refine ⟨Nat.le_trans h.1 (combine u.PairOut 3 (by decide) (by decide) (fun _ => u.pairInside) ?_),
    Nat.le_trans h.2 (combine u.Inside 4 (by decide) (by decide) (fun _ e => e) ?_)⟩
  · rintro _ ⟨j,hj,z,hz,_,rfl⟩
    exact ⟨[j,z],by simp [hj,hz],by simp,rfl,j,by simp⟩
  · rintro _ ⟨w,s,n,rfl,j,hj,_⟩
    exact ⟨w,s,by omega,rfl,j,hj⟩

end Reduced
end Independent.Spectrum
