import SpectrumConflict

/-! Retain as few trigger labels as possible subject to having no common
upper bound among the entries of the proposed output cover. -/
namespace Independent.Spectrum
open FiniteRange WitnessCube
universe u
variable {A D : Type u} [Pos D]

structure Table (r : Nat) (xs : List D) (ys : List A) where
  atom : A → D
  val : List A → D
  row : ∀ u, u ⊆ ys → u.length < r → val u ∈ xs
  up : ∀ u, u ⊆ ys → u.length < r → ∀ i, i ∈ u → atom i ≤ val u
  inc : ∀ u v, u ⊆ v → v ⊆ ys → v.length < r → u.length < r → val u ≤ val v
  mem : ∀ i, i ∈ ys → atom i ∈ xs
  single : ∀ i, i ∈ ys → val [i] ≤ atom i
  no : ∀ w, w ∈ xs → ¬ ∀ i, i ∈ ys → atom i ≤ w

structure Reduced (r : Nat) (xs : List D) (ys : List A) extends Table r xs ys where
  nd : ys.Nodup
  large : r ≤ ys.length
  top : A → D
  present : ∀ i, i ∈ ys → top i ∈ xs
  misses : ∀ i, i ∈ ys → ¬ atom i ≤ top i
  other : ∀ i, i ∈ ys → ∀ j, j ∈ ys → j ≠ i → atom j ≤ top i

theorem reduceSub {r : Nat} {xs : List D} {ys : List A} (t : Table r xs ys)
    (nd : ys.Nodup) :
    ∃ (zs : List A) (u : Reduced r xs zs), zs ⊆ ys ∧ u.atom = t.atom ∧ u.val = t.val := by
  classical
  let B (zs : List A) := ∃ w, w ∈ xs ∧ ∀ i, i ∈ zs → t.atom i ≤ w
  let P (n : Nat) := ∃ zs : List A, zs ⊆ ys ∧ zs.Nodup ∧ ¬ B zs ∧ zs.length = n
  have no : ¬ B ys := fun ⟨w,m,a⟩ => t.no w m a
  obtain ⟨n,⟨zs,sub,d,b,len⟩,le⟩ := leastSize P (n := ys.length)
    ⟨ys,List.Subset.refl _,nd,no,rfl⟩
  have drop (i : A) (hi : i ∈ zs) : B (zs.erase i) := by
    apply Classical.byContradiction
    intro bad
    have k := le _ ⟨_,List.erase_subset.trans sub,d.erase i,bad,rfl⟩
    have pos : 0 < zs.length := List.length_pos_iff_exists_mem.mpr ⟨i,hi⟩
    rw [List.length_erase_of_mem hi] at k
    omega
  let y (i : A) := if m : i ∈ zs then Classical.choose (drop i m) else t.atom i
  have spec (i) (hi : i ∈ zs) :
      y i ∈ xs ∧ ∀ j, j ∈ zs.erase i → t.atom j ≤ y i := by
    unfold y
    rw [dite_eq_left hi]
    exact Classical.choose_spec (drop i hi)
  have other (i) (hi : i ∈ zs) (j) (hj : j ∈ zs) (ne : j ≠ i) :
      t.atom j ≤ y i := (spec i hi).2 j ((List.mem_erase_of_ne ne).mpr hj)
  refine ⟨zs,{
    atom := t.atom, val := t.val
    row := fun u a => t.row u (a.trans sub)
    up := fun u a => t.up u (a.trans sub)
    inc := fun u v e a => t.inc u v e (a.trans sub)
    mem := fun i m => t.mem i (sub m)
    single := fun i m => t.single i (sub m)
    no := fun w m a => b ⟨w,m,a⟩
    nd := d
    large := Nat.le_of_not_gt (fun lt => b ⟨_,t.row zs sub lt,t.up zs sub lt⟩)
    top := y
    present := fun i hi => (spec i hi).1
    misses := ?_
    other := other },sub,rfl,rfl⟩
  intro i hi a
  apply b
  refine ⟨_,(spec i hi).1,fun j hj => ?_⟩
  by_cases e : j = i
  · exact e.symm ▸ a
  exact other i hi j hj e

theorem reduce {r : Nat} {xs : List D} {ys : List A} (t : Table r xs ys)
    (nd : ys.Nodup) : ∃ zs : List A, Nonempty (Reduced r xs zs) := by
  obtain ⟨zs,u,_⟩ := reduceSub t nd
  exact ⟨zs,⟨u⟩⟩

variable [Action D] {s : Scott D} {f : D → D}

theorem Conflict.table (z : Conflict s f) (M : Core D) (r : Reflects D)
    (c : Cont f) {xs} (h : Covers xs f) {k} (lo : 2 ≤ k) (le : k ≤ z.t.length) :
    Nonempty (Table k xs z.ys) := by
  classical
  let P (u : List (Step s f)) (x : D) := ∃ i, i ∈ u ∧ i.k = x
  have ex (u : List (Step s f)) : ∃ w, u ⊆ z.ys → u.length < k → Join (P u) w := by
    by_cases a : u ⊆ z.ys ∧ u.length < k
    · obtain ⟨v,hv⟩ := z.short u a.1 (Nat.lt_of_lt_of_le a.2 le)
      have b : Upper (P u) v := by
        rintro _ ⟨i,m,rfl⟩
        exact hv i m
      obtain ⟨w,l⟩ := s.bc _ ⟨v,b⟩
      exact ⟨w,fun _ _ => l⟩
    exact ⟨s.bot,fun p q => (a ⟨p,q⟩).elim⟩
  let j u := Classical.choose (ex u)
  have good u : u ⊆ z.ys → u.length < k → Join (P u) (j u) :=
    Classical.choose_spec (ex u)
  refine ⟨{
    atom := fun i => f i.k
    val := fun u => f (j u)
    row := fun u _ _ => h (j u)
    up := fun u a b i m => c.mono ((good u a b).up _ ⟨i,m,rfl⟩)
    inc := ?_
    mem := fun i _ => h i.k
    single := ?_
    no := ?_ }⟩
  · intro u v e a b d
    apply c.mono
    apply (good u (e.trans a) d).least
    rintro _ ⟨i,m,rfl⟩
    exact (good v a b).up _ ⟨i,e m,rfl⟩
  · intro i hi
    apply c.mono
    apply (good [i] (by simp [hi]) (by simp; omega)).least
    rintro _ ⟨a,m,rfl⟩
    rw [List.mem_singleton.mp m]
    exact rr
  intro w _ all
  apply z.bad.no
  refine ⟨M.K ⬝ w,fun i hi => (i.le r).mpr ?_⟩
  rw [M.k]
  exact tr i.below (all i hi)

end Independent.Spectrum
