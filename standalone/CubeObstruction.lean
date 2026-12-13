import FiniteRange

namespace Independent.WitnessCube

open FiniteRange

universe u

variable {A D : Type u} [Pos D]

def Upper (P : D → Prop) (z : D) := ∀ x, P x → x ≤ z

structure Join (P : D → Prop) (z : D) : Prop where
  up : Upper P z
  least : ∀ w, Upper P w → z ≤ w

def BC (D : Type u) [Pos D] :=
  ∀ P : D → Prop, (∃ z, Upper P z) → ∃ z, Join P z

def ListBound (v : A → D) (xs : List A) :=
  ∃ z, ∀ i, i ∈ xs → v i ≤ z

structure Obstruction (v : A → D) (ys : List A) : Prop where
  unique : ys.Nodup
  no : ¬ ListBound v ys
  drop : ∀ i, i ∈ ys → ∃ z, ∀ j, j ∈ ys → j ≠ i → v j ≤ z
  two : 2 ≤ ys.length

private def Image (v : A → D) (xs : List A) (z : D) : Prop :=
  ∃ i, i ∈ xs ∧ v i = z

/- Every finite image has a join; appending lists makes these joins directed. -/
theorem finiteObstruction [Complete D] (bc : BC D) (v : A → D)
    (h : ¬ Bounded v) : ∃ xs : List A, ¬ ListBound v xs := by
  classical
  apply Classical.byContradiction
  intro no
  have all : ∀ xs : List A, ListBound v xs := by
    intro xs
    apply Classical.byContradiction
    intro hxs
    exact no ⟨xs, hxs⟩
  have imageBound (xs : List A) : ∃ z, Upper (Image v xs) z := by
    obtain ⟨z, hz⟩ := all xs
    refine ⟨z, ?_⟩
    intro w hw
    obtain ⟨i, hi, rfl⟩ := hw
    exact hz i hi
  let j : List A → D := fun xs =>
    Classical.choose (bc (Image v xs) (imageBound xs))
  have jJoin (xs : List A) : Join (Image v xs) (j xs) := by
    simpa only [j] using Classical.choose_spec (bc (Image v xs) (imageBound xs))
  have directed : Dir j := by
    refine ⟨⟨[]⟩, ?_⟩
    intro xs ys
    refine ⟨xs ++ ys, ?_, ?_⟩
    · apply (jJoin xs).least
      intro z hz
      apply (jJoin (xs ++ ys)).up
      obtain ⟨i, hi, rfl⟩ := hz
      exact ⟨i, List.mem_append_left _ hi, rfl⟩
    · apply (jJoin ys).least
      intro z hz
      apply (jJoin (xs ++ ys)).up
      obtain ⟨i, hi, rfl⟩ := hz
      exact ⟨i, List.mem_append_right _ hi, rfl⟩
  obtain ⟨s, hs⟩ := Complete.sup j directed
  apply h
  refine ⟨s, ?_⟩
  intro i
  have hi : v i ≤ j [i] := by
    apply (jJoin [i]).up
    exact ⟨i, by simp, rfl⟩
  exact tr hi (hs.up [i])

private theorem noBound_length (bot : D) (v : A → D) {xs : List A}
    (h : ¬ ListBound v xs) : 2 ≤ xs.length := by
  cases xs with
  | nil =>
      exact False.elim (h ⟨bot, by simp⟩)
  | cons a rest =>
      cases rest with
      | nil =>
          apply False.elim (h ?_)
          refine ⟨v a, ?_⟩
          intro i hi
          simp only [List.mem_singleton] at hi
          simpa [hi] using (rr : v a ≤ v a)
      | cons b rest =>
          simp only [List.length_cons]
          omega

theorem minimize (bot : D) (v : A → D) (ys : List A) (h : ¬ ListBound v ys) :
    ∃ xs : List A, (∀ i, i ∈ xs → i ∈ ys) ∧ xs.length ≤ ys.length ∧ Obstruction v xs := by
  classical
  have duplicate : ∀ xs : List A, ¬ xs.Nodup →
      ∃ i, i ∈ xs ∧ i ∈ xs.erase i := by
    intro xs
    induction xs with
    | nil =>
        intro hn
        exact (hn (by simp)).elim
    | cons a tail ih =>
        intro hn
        by_cases ha : a ∈ tail
        · refine ⟨a, by simp, ?_⟩
          simpa only [List.erase_cons_head] using ha
        · have ht : ¬ tail.Nodup := by
            intro htail
            exact hn (List.nodup_cons.mpr ⟨ha, htail⟩)
          obtain ⟨i, hi, hie⟩ := ih ht
          have ne : a ≠ i := by
            intro e
            exact ha (e ▸ hi)
          have beq : ¬ (a == i) = true := by
            simp [ne]
          refine ⟨i, by simp [hi], ?_⟩
          rw [List.erase_cons_tail beq]
          exact List.mem_cons_of_mem a hie
  have descend : ∀ n, ∀ xs : List A, xs.length = n →
      (∀ i, i ∈ xs → i ∈ ys) → ¬ ListBound v xs →
      ∃ zs : List A, (∀ i, i ∈ zs → i ∈ xs) ∧ zs.length ≤ xs.length ∧
        Obstruction v zs := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
        intro xs hlen hsub hno
        by_cases nodup : xs.Nodup
        · by_cases keep : ∀ i, i ∈ xs → ListBound v (xs.erase i)
          · refine ⟨xs, fun i hi => hi, Nat.le_refl _, ?_⟩
            refine ⟨nodup, hno, ?_, noBound_length bot v hno⟩
            intro i hi
            obtain ⟨z, hz⟩ := keep i hi
            refine ⟨z, fun j hj hji => hz j ?_⟩
            exact (List.mem_erase_of_ne hji).mpr hj
          · have bad : ∃ i, i ∈ xs ∧ ¬ ListBound v (xs.erase i) := by
              apply Classical.byContradiction
              intro noBad
              apply keep
              intro i hi
              apply Classical.byContradiction
              intro hdrop
              exact noBad ⟨i, hi, hdrop⟩
            obtain ⟨i, hi, hdrop⟩ := bad
            have erasure : (xs.erase i).length < xs.length := by
              have positive : 0 < xs.length := Nat.pos_of_ne_zero (by
                intro zero
                exact (List.ne_nil_of_mem hi) (List.length_eq_zero_iff.mp zero))
              simpa only [List.length_erase_of_mem hi] using
                Nat.sub_lt positive (by decide : 0 < 1)
            have erasedSub : ∀ j, j ∈ xs.erase i → j ∈ ys :=
              fun j hj => hsub j ((List.erase_subset : xs.erase i ⊆ xs) hj)
            obtain ⟨zs, hzsub, hzlen, hzob⟩ := ih (xs.erase i).length
              (by omega) (xs.erase i) rfl erasedSub hdrop
            exact ⟨zs, fun j hj =>
              (List.erase_subset : xs.erase i ⊆ xs) (hzsub j hj),
              Nat.le_trans hzlen (by omega), hzob⟩
        · obtain ⟨i, hi, hdup⟩ := duplicate xs nodup
          have hrest : ¬ ListBound v (xs.erase i) := by
            intro hb
            apply hno
            obtain ⟨z, hz⟩ := hb
            refine ⟨z, ?_⟩
            intro j hj
            by_cases e : j = i
            · subst j
              exact hz i hdup
            · exact hz j ((List.mem_erase_of_ne e).mpr hj)
          have erasure : (xs.erase i).length < xs.length := by
            have positive : 0 < xs.length := Nat.pos_of_ne_zero (by
              intro zero
              exact (List.ne_nil_of_mem hi) (List.length_eq_zero_iff.mp zero))
            simpa only [List.length_erase_of_mem hi] using
              Nat.sub_lt positive (by decide : 0 < 1)
          have erasedSub : ∀ j, j ∈ xs.erase i → j ∈ ys :=
            fun j hj => hsub j ((List.erase_subset : xs.erase i ⊆ xs) hj)
          obtain ⟨zs, hzsub, hzlen, hzob⟩ := ih (xs.erase i).length
            (by omega) (xs.erase i) rfl erasedSub hrest
          exact ⟨zs, fun j hj =>
            (List.erase_subset : xs.erase i ⊆ xs) (hzsub j hj),
            Nat.le_trans hzlen (by omega), hzob⟩
  obtain ⟨xs, hsub, hlen, ho⟩ := descend ys.length ys rfl (fun i hi => hi) h
  exact ⟨xs, hsub, hlen, ho⟩

end Independent.WitnessCube
