import Tournament

/-! Transfer the pair-winner bound to the tables extracted from Scott domains. -/
namespace Independent.Spectrum
open FiniteRange WitnessCube
universe u
variable {A D : Type u} [Pos D] {xs : List D} {ys : List A} {k : Nat}

/-- A table on k+1 labels needs all 2^k-1 slots, even if the output list
has repetitions or includes entries which the table never attains. -/
theorem Table.oneMore (t : Table k xs ys) (nd : ys.Nodup)
    (len : ys.length = k+1) : 2^k - 1 ≤ xs.length := by
  classical
  cases ys with
  | nil => simp at len
  | cons a l =>
  have eq : l.length = k := by simpa using len
  let v := a :: l
  let outside (s : A → Prop) := v.filter (fun i => decide (¬ s i))
  have sub (s) : outside s ⊆ v := List.filter_sublist.subset
  have mem (s) (i : A) : i ∈ outside s ↔ i ∈ v ∧ ¬ s i := by
    simp only [outside,List.mem_filter,decide_eq_true_eq]
  let missing (w : D) (i : A) := i ∈ v ∧ ¬ t.atom i ≤ w
  let H (s : A → Prop) (i : A) := (outside s).length < k ∧ missing (t.val (outside s)) i
  have small (x) (hx : x ∈ v) (y) (hy : y ∈ v) (ne : x ≠ y) :
      (outside (Tournament.pair x y)).length < k := by
    let u := outside (Tournament.pair x y)
    have nx : x ∉ u := fun h => ((mem _ _).mp h).2 (.inl rfl)
    have ny : y ∉ u := fun h => ((mem _ _).mp h).2 (.inr rfl)
    have d : u.Nodup := nd.filter _
    have d' : (x :: y :: u).Nodup :=
      List.nodup_cons.mpr ⟨by simp [ne,nx],List.nodup_cons.mpr ⟨ny,d⟩⟩
    have c := count (ys := v) d' (List.cons_subset.mpr ⟨hx,List.cons_subset.mpr ⟨hy,sub _⟩⟩)
    rw [List.length_cons,List.length_cons,show v.length = k+1 from len] at c
    change u.length < k
    omega
  have contract (s i) (h : H s i) : s i := by
    apply Classical.byContradiction
    intro n
    exact h.2.2 (t.up _ (sub s) h.1 i ((mem _ _).mpr ⟨h.2.1,n⟩))
  have monotone (s u : A → Prop) (inc : ∀ i, s i → u i) (i) (h : H s i) : H u i := by
    have f : outside u ⊆ outside s := by
      intro j m
      obtain ⟨a,b⟩ := (mem _ _).mp m
      exact (mem _ _).mpr ⟨a,fun e => b (inc _ e)⟩
    have d : (outside u).Nodup := nd.filter _
    have n := Nat.lt_of_le_of_lt (count d f) h.1
    exact ⟨n,h.2.1,fun e => h.2.2 (tr e (t.inc _ _ f (sub s) h.1 n))⟩
  have hit (x) (hx : x ∈ v) (y) (hy : y ∈ v) (ne : x ≠ y) :
      ∃ i, H (Tournament.pair x y) i := by
    have k' := small x hx y hy ne
    apply Classical.byContradiction
    intro no
    apply t.no _ (t.row _ (sub _) k')
    intro i hi
    exact Classical.byContradiction fun n => no ⟨i,k',hi,n⟩
  have cover (s) : H s ∈ (fun _ => False) :: xs.map missing := by
    by_cases h : (outside s).length < k
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,t.row _ (sub s) h,by
        funext i
        simp only [H,h,true_and]⟩)
    exact List.mem_cons.mpr (.inl (by funext i; simp [H,h]))
  have b := Tournament.half nd contract monotone hit cover
  rw [List.length_cons,List.length_map,eq] at b
  omega

/-- Any putative failure between consecutive proposed sizes has a reduced
table with at least k+2 labels, and its outer entries already cost 2m+1. -/
theorem Reduced.window (t : Reduced k xs ys) (lo : 3 ≤ k)
    (size : xs.length < 2^k - 1) :
    k + 2 ≤ ys.length ∧ 2 * ys.length + 1 ≤ xs.length := by
  obtain ⟨d,h,e⟩ := t.edges lo
  have b := count d h
  rw [e] at b
  have g := t.large
  have n : ys.length ≠ k := fun eq => Nat.not_le_of_lt size (t.tight eq)
  have p : ys.length ≠ k+1 := fun eq => Nat.not_le_of_lt size (t.toTable.oneMore t.nd eq)
  omega

variable [Action D]

/-- Extract a reduced table in the window for any finite output cover. -/
theorem window [Complete D] (s : Scott D) (M : Core D) (r : Reflects D)
    (lo : 3 ≤ k) (prev : SmallMaps (2^(k-1)-1) D)
    {f : D → D} (c : Cont f) (no : ¬ Code f)
    (h : Covers xs f) (size : xs.length < 2^k - 1) :
    ∃ (ys : List (Step s f)), Nonempty (Reduced k xs ys) ∧
      k + 2 ≤ ys.length ∧ 2 * ys.length + 1 ≤ xs.length := by
  have pow : 2^2 ≤ 2^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨z⟩ := conflict s M r (fewer (by omega) prev) c no
  have long : k ≤ z.t.length := Nat.le_of_not_gt fun lt =>
    missingAt (z.cube M r) (by omega : z.t.length ≤ k-1) prev
  obtain ⟨t⟩ := z.table M r c h (by omega : 2 ≤ k) long
  obtain ⟨ys,⟨u⟩⟩ := reduce t z.bad.unique
  exact ⟨ys,⟨u⟩,u.window lo size⟩

theorem sixWindow [Complete D] (s : Scott D) (M : Core D) (r : Reflects D)
    (prev : SmallMaps 31 D) {f : D → D} (c : Cont f) (no : ¬ Code f)
    (small : AtMost 62 f) :
    ∃ (xs : List D) (ys : List (Step s f)), Nonempty (Reduced 6 xs ys) ∧
      xs.length ≤ 62 ∧ 8 ≤ ys.length ∧ ys.length ≤ 30 := by
  obtain ⟨xs,b,h⟩ := small
  obtain ⟨ys,t,lo,hi⟩ := window s M r (by decide : 3 ≤ 6) prev c no h (by simp; omega)
  exact ⟨xs,ys,t,b,lo,by omega⟩

end Independent.Spectrum
