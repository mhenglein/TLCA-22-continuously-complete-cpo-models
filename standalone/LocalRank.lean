import PrivateFree

/-! The short local count used at the first failing rank. -/
namespace LocalRank
open PrivateFree
variable {A : Type}

/-- All assignments on this label type satisfy the rank bound. A cover
lists rows by their characteristic functions. -/
def Bound (k : Nat) (A : Type) :=
  ∀ f : List A → A → Bool, Table k f → ∀ rows : List (A → Bool),
    Cover k f (fun a row => row a) rows → 2^k ≤ rows.length + 1

/-- Maximality refers to sets of members, not to raw list length. -/
def Last (k : Nat) (s : List A) :=
  ∀ t : List A, t.length < k → s ⊆ t → t ⊆ s

/-- A nonmaximal input has a short representative even if it repeats labels. -/
theorem shorten {k : Nat} {s : List A} (h : ¬ Last (k+1) s) :
    ∃ t : List A, t.length < k ∧ s ⊆ t ∧ t ⊆ s := by
  classical
  unfold Last at h
  obtain ⟨u,h⟩ := Classical.not_forall.mp h
  obtain ⟨size,h⟩ := Decidable.not_imp_iff_and_not.mp h
  obtain ⟨sub,fail⟩ := Decidable.not_imp_iff_and_not.mp h
  obtain ⟨x,hx⟩ := Classical.not_forall.mp (show ¬ ∀ x, x ∈ u → x ∈ s from
    fun a => fail (fun {_} hx => a _ hx))
  obtain ⟨hu,hs⟩ := Decidable.not_imp_iff_and_not.mp hx
  have pos := List.length_pos_of_mem hu
  let t := (u.erase x).filter (fun a => decide (a ∈ s))
  refine ⟨t,Nat.lt_of_le_of_lt (List.length_filter_le _ _) ?_,?_,?_⟩
  · rw [List.length_erase_of_mem hu]; omega
  · intro a ha
    have ne : a ≠ x := by rintro rfl; exact hs ha
    exact List.mem_filter.mpr ⟨(List.mem_erase_of_ne ne).mpr (sub ha),by simpa using ha⟩
  · intro a ha
    exact of_decide_eq_true (List.mem_filter.mp ha).2

private theorem same {k : Nat} {f : List A → A → Bool} (t : Table k f)
    {s u : List A} (hs : s.length < k) (hu : u.length < k) (su : s ⊆ u) (us : u ⊆ s) :
    f s = f u := by
  funext b
  have h := t.mono s u su hs hu b
  have h' := t.mono u s us hu hs b
  cases bs : f s b <;> cases bu : f u b <;> simp [bs,bu] at h h' ⊢

def coatom [DecidableEq A] (i a : A) : Bool := decide (a ≠ i)

/-- An output already equal to a coatom can be chosen again. The same
output always has the same enlargement, regardless of its input. -/
noncomputable def raiseRow [DecidableEq A] (row : A → Bool) : A → Bool := by
  classical
  exact if h : ∃ a, row a = false then coatom (Classical.choose h) else row

private theorem raised [DecidableEq A] {row : A → Bool} (h : ∃ a, row a = false) :
    ∃ a, row a = false ∧ raiseRow row = coatom a := by
  exact ⟨Classical.choose h,Classical.choose_spec h,by simp [raiseRow,h]⟩

noncomputable def complete [DecidableEq A] (k : Nat) (f : List A → A → Bool)
    (s : List A) : A → Bool := by
  classical
  exact if Last k s then raiseRow (f s) else f s

/-- Enlarging the last layer preserves all the table axioms. -/
theorem admissible [DecidableEq A] {k : Nat} {f : List A → A → Bool}
    (t : Table k f) : Table k (complete k f) := by
  classical
  have up (s : List A) (hs : s.length < k) (a : A) (h : f s a = true) :
      complete k f s a = true := by
    by_cases e : Last k s
    · obtain ⟨x,hx,eq⟩ := raised (t.proper s hs)
      have ne : a ≠ x := by rintro rfl; simp [hx] at h
      simp [complete,e,eq,coatom,ne]
    · simpa [complete,e] using h
  refine ⟨fun s hs a ha => up s hs a (t.ext s hs a ha),?_,?_⟩
  · intro s u su hs hu a ha
    by_cases e : Last k s
    · have us := e u hu su
      have last : Last k u := fun v hv uv => (e v hv (List.Subset.trans su uv)).trans su
      have eq := same t hs hu su us
      simpa [complete,e,last,eq] using ha
    · exact up u hu a (t.mono s u su hs hu a (by simpa [complete,e] using ha))
  · intro s hs
    by_cases e : Last k s
    · obtain ⟨x,_,eq⟩ := raised (t.proper s hs)
      exact ⟨x,by simp [complete,e,eq,coatom]⟩
    · simpa [complete,e] using t.proper s hs

/-- The empty row and one coatom per label suffice to complete any list
covering the nonempty rows below the last layer. -/
theorem interior [DecidableEq A] {k : Nat} {f : List A → A → Bool}
    (bound : Bound (k+1) A) (t : Table (k+1) f)
    (labels : List A) (all : ∀ a, a ∈ labels) (rows : List (A → Bool))
    (h : ∀ s : List A, s ≠ [] → s.length < k → f s ∈ rows) :
    2^(k+1) ≤ rows.length + labels.length + 2 := by
  classical
  let xs := f [] :: (rows ++ labels.map coatom)
  have cov : Cover (k+1) (complete (k+1) f) (fun a row => row a) xs := by
    intro s hs
    suffices mem : complete (k+1) f s ∈ xs from ⟨_,mem,fun _ => rfl⟩
    by_cases e : Last (k+1) s
    · obtain ⟨a,_,eq⟩ := raised (t.proper s hs)
      simp only [complete,ite_eq_left e,eq]
      exact List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map.mpr ⟨a,all a,rfl⟩))
    · obtain ⟨u,hu,su,us⟩ := shorten e
      have hu' : u.length < k+1 := by omega
      have eq := same t hs hu' su us
      simp only [complete,ite_eq_right e,eq]
      by_cases empty : u = []
      · rw [empty]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (h u empty hu))
  simpa [xs,Nat.add_assoc] using bound _ (admissible t) _ cov

/-- Repeating a label at full list length cannot promote a short input
to the last layer. Both tests are on the three-label cube. -/
theorem repetition : Last 3 ([0,1] : List (Fin 3)) ∧ ¬ Last 3 ([0,0] : List (Fin 3)) := by
  constructor
  · intro t ht sub x hx
    apply Decidable.byContradiction
    intro no
    have nd : (x :: [0,1]).Nodup := List.nodup_cons.mpr ⟨no,by decide⟩
    have bad := nd.length_le_of_subset (show x :: [0,1] ⊆ t from
      fun {_} h => (List.mem_cons.mp h).elim (fun eq => eq.symm ▸ hx) (fun h' => sub h'))
    exact (Nat.not_le_of_lt ht) bad
  · intro h
    have sub := h [0,1] (by decide) (by simp)
    exact (show (1 : Fin 3) ∉ [0,0] by decide) (sub (by decide))

end LocalRank
