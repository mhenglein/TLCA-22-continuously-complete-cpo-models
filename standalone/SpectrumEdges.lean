import SpectrumTable

/-! The extremal case has a value for each proper subset. In a larger
reduction we can always count the empty label, the atoms and the coatoms. -/
namespace Independent.Spectrum
open FiniteRange WitnessCube
universe u
variable {A D : Type u} [Pos D]

omit [Pos D] in
theorem injectiveList {ys : List A} (d : ys.Nodup) (g : A → D)
    (inj : ∀ i, i ∈ ys → ∀ j, j ∈ ys → g i = g j → i = j) : (ys.map g).Nodup := by
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp_of_mem (fun {i j} hi hj ne eq => ne (inj i hi j hj eq)) d

namespace Reduced
variable {r : Nat} {xs : List D} {ys : List A} (t : Reduced r xs ys)

theorem miss (w : D) (m : w ∈ xs) : ∃ i, i ∈ ys ∧ ¬ t.atom i ≤ w := by
  apply Classical.byContradiction
  intro h
  exact t.no w m fun i hi => Classical.byContradiction fun n => h ⟨i,hi,n⟩

include t in
theorem tight (e : ys.length = r) : 2^r - 1 ≤ xs.length := by
  classical
  let sub (q : Cube ys) := ys.filter (fun i => decide (q.has i))
  have sublist (q) : (sub q).Sublist ys := List.filter_sublist
  have mem (q) (i) : i ∈ sub q ↔ q.has i := by
    simp only [sub,List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun u => ⟨q.sub _ u,u⟩⟩
  have small (q) : (sub q).length < r := by
    apply Nat.lt_of_not_ge
    intro l
    have eq := (sublist q).eq_of_length_le (e.symm ▸ l)
    obtain ⟨i,hi,n⟩ := q.miss
    exact n ((mem q i).mp (eq.symm ▸ hi))
  have read (q : Cube ys) (i : A) (hi : i ∈ ys) :
      t.atom i ≤ t.val (sub q) ↔ q.has i := by
    refine ⟨?_,fun a => t.up _ (sublist q).subset (small q) _ ((mem q i).mpr a)⟩
    intro a
    apply Classical.byContradiction
    intro n
    let v := ys.erase i
    have b : v ⊆ ys := List.erase_subset
    have sm : v.length < r := by
      have pos := List.length_pos_iff_exists_mem.mpr ⟨i,hi⟩
      rw [show v = ys.erase i from rfl,List.length_erase_of_mem hi]
      omega
    have inc : sub q ⊆ v := by
      intro j hj
      have ne : j ≠ i := fun h => n (h ▸ (mem q j).mp hj)
      exact (List.mem_erase_of_ne ne).mpr ((sublist q).subset hj)
    apply t.no _ (t.row _ b sm)
    intro j hj
    by_cases eq : j = i
    · subst j
      exact tr a (t.inc _ _ inc b sm (small q))
    exact t.up _ b sm _ ((List.mem_erase_of_ne eq).mpr hj)
  obtain ⟨l,d,sz,_⟩ := enumerate t.nd
  have distinct := injectiveList d (fun q => t.val (sub q)) (by
    intro p _ q _ eq
    apply Cube.ext
    intro i
    by_cases h : i ∈ ys
    · rw [← read p i h,← read q i h,eq]
    exact ⟨fun a => (h (p.sub i a)).elim,fun a => (h (q.sub i a)).elim⟩)
  have b := count (ys := xs) distinct (by
    intro y hy
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hy
    exact t.row _ (sublist q).subset (small q))
  rwa [List.length_map,sz,e] at b

theorem anti (i) (hi : i ∈ ys) (j) (hj : j ∈ ys)
    (h : t.atom i ≤ t.atom j) : i = j := by
  apply Classical.byContradiction
  intro n
  exact t.misses i hi (tr h (t.other i hi j hj (Ne.symm n)))

theorem away (u : List A) (a : u ⊆ ys) (b : u.length + 1 < r)
    (i) (hi : i ∈ ys) : t.val u ≠ t.top i := by
  intro eq
  have h := List.cons_subset.mpr ⟨hi,a⟩
  have s : (i :: u).length < r := b
  apply t.no _ (t.row _ h s)
  intro j hj
  by_cases e : j = i
  · exact t.up _ h s _ (List.mem_cons.mpr (.inl e))
  have v := t.other i hi j hj e
  rw [← eq] at v
  exact tr v (t.inc _ _ (fun _ m => List.mem_cons_of_mem _ m) h s (by omega))

def outside := t.val [] :: (ys.map t.atom ++ ys.map t.top)

theorem fresh (two : 2 ≤ r) (i) (hi : i ∈ ys) : ¬ t.atom i ≤ t.val [] := by
  classical
  have p := t.large
  have l : 0 < (ys.erase i).length := by rw [List.length_erase_of_mem hi]; omega
  obtain ⟨j,hj⟩ := List.length_pos_iff_exists_mem.mp l
  have a := List.erase_subset hj
  intro b
  have v := t.inc [] [j] (by simp) (by simp [a]) (by simp; omega) (by simp; omega)
  have eq := t.anti i hi j a (tr b (tr v (t.single j a)))
  subst j
  exact t.nd.not_mem_erase hj

theorem edges (three : 3 ≤ r) :
    t.outside.Nodup ∧ t.outside ⊆ xs ∧ t.outside.length = 2 * ys.length + 1 := by
  have single (i) (hi : i ∈ ys) : t.atom i = t.val [i] :=
    Pos.anti (t.up [i] (by simp [hi]) (by simp; omega) _ (by simp)) (t.single i hi)
  refine ⟨List.nodup_cons.mpr ⟨?_,List.nodup_append.mpr ⟨?_,?_,?_⟩⟩,?_,?_⟩
  · intro m
    rcases List.mem_append.mp m with l | l
    · obtain ⟨i,hi,e⟩ := List.mem_map.mp l
      exact t.fresh (by omega) i hi (by rw [e]; exact rr)
    obtain ⟨i,hi,e⟩ := List.mem_map.mp l
    exact t.away [] (by simp) (by simp; omega) i hi e.symm
  · exact injectiveList t.nd _ fun i hi j hj e =>
      t.anti i hi j hj (by rw [e]; exact rr)
  · apply injectiveList t.nd
    intro i hi j hj e
    apply Classical.byContradiction
    intro n
    apply t.misses i hi
    rw [e]
    exact t.other j hj i hi n
  · intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    rw [single i hi]
    exact t.away [i] (by simp [hi]) (by simp; omega) j hj
  · intro v hv
    rcases List.mem_cons.mp hv with h | h
    · exact h.symm ▸ t.row [] (by simp) (by simp; omega)
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact t.mem i hi
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact t.present i hi
  simp only [outside,List.length_cons,List.length_append,List.length_map]
  omega

end Reduced
end Independent.Spectrum
