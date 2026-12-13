import EndpointGroup

/-! The grouping lemma, with a common formula for all input sizes.
The counts at ranks five and six use only small binomial sums. -/
namespace Independent.Spectrum.Reduced
open FiniteRange
universe u
variable {A D : Type u} [Pos D] {xs : List D} {ys : List A} {r : Nat}
variable (t : Reduced r xs ys)

/-- All values on inputs of length at most b, including the empty input. -/
def Short (b : Nat) (v : D) := ∃ u : List A, u ⊆ ys ∧ u.length ≤ b ∧ t.val u = v

variable {t} {w : D} {b : Nat} {l : List D}

theorem Rich.groups (h : t.Rich w) (cover : ∀ v, t.Short b v → v ∈ l) (lt : b < r) :
    binSum (allowance b) (r-2) 0 ≤ l.length := by
  have k := h.size
  rw [show r-2 = (t.holes w).length by omega]
  apply traceCount l (t.holes w) (selectedND t.nd) (fun i v => t.atom i ≤ v)
  intro T d a
  have len := count d (ys := t.holes w) (fun _ m => a m)
  have sub : T ⊆ ys := fun _ m => (selected.mp (a m)).1
  by_cases big : b < T.length
  · simp [allowance,big]
  obtain ⟨i,hi,e,n⟩ := h.first d a
  obtain ⟨z,hz,inside,out,g⟩ := h.second d a i hi
  have p := List.cons_subset.mpr ⟨hi,sub⟩
  have q := List.cons_subset.mpr ⟨hz,sub⟩
  have short : (i :: T).length < r := by simp; omega
  have smaller : T.length < r := by omega
  have trI : t.Trace w T (t.val (i :: T)) := by
    by_cases c : T.length + 2 < r
    · obtain ⟨j,hj,v,_⟩ := h.fourth d a c i hi e
      exact traceSub (List.cons_subset.mpr ⟨hj,p⟩) c (by simp) (by simp) short v
    intro x hx
    have m : x ∈ T := by
      apply Classical.byContradiction
      intro no
      have e := count (List.nodup_cons.mpr ⟨no,d⟩) (ys := t.holes w)
        (fun _ v => (List.cons_subset.mpr ⟨hx,a⟩) v)
      rw [List.length_cons] at e
      omega
    exact ⟨fun _ => m,fun _ => t.up _ p short _ (by simp [m])⟩
  have v0 : t.val T ∈ l ∧ t.Trace w T (t.val T) :=
    ⟨cover _ ⟨T,sub,by omega,rfl⟩,
      traceSub p short (List.Subset.refl _) (by simp) smaller trI⟩
  by_cases only : b = T.length
  · rw [allowance,ite_eq_right big,ite_eq_left only]
    exact hits (t.Trace w T) (v := [t.val T]) (by simp) fun v m =>
      List.mem_singleton.mp m ▸ v0
  have v1 : t.val (i :: T) ∈ l ∧ t.Trace w T (t.val (i :: T)) :=
    ⟨cover _ ⟨_,p,by simp; omega,rfl⟩,trI⟩
  have v2 : t.val (z :: T) ∈ l ∧ t.Trace w T (t.val (z :: T)) :=
    ⟨cover _ ⟨_,q,by simp; omega,rfl⟩,g⟩
  let three := [t.val T,t.val (i :: T),t.val (z :: T)]
  have all (v) (m : v ∈ three) : v ∈ l ∧ t.Trace w T v := by
    simp only [three,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl | rfl
    · exact v0
    · exact v1
    · exact v2
  have i1 := t.up _ p short i (by simp)
  have z2 := t.up _ q (by simp; omega) z (by simp)
  have z0 : ¬ t.atom z ≤ t.val T := fun e =>
    out (tr e (t.inc _ _ (by simp) p short smaller))
  have nd : three.Nodup := by
    have x : t.val T ≠ t.val (i :: T) := fun eq => n (eq.symm ▸ i1)
    have y : t.val T ≠ t.val (z :: T) := fun eq => z0 (eq.symm ▸ z2)
    have yz : t.val (i :: T) ≠ t.val (z :: T) := fun eq => out (eq.symm ▸ z2)
    simp [three,x,y,yz]
  by_cases last : b = T.length + 1
  · rw [allowance,ite_eq_right big,ite_eq_right only,ite_eq_left last]
    exact hits (t.Trace w T) nd all
  obtain ⟨j,hj,v,whole⟩ := h.fourth d a (by omega) i hi e
  have new : t.val (j :: i :: T) ∉ three := by
    intro m
    have a := whole z hz inside
    have f {u} (s : u ⊆ ys) (c : T ⊆ u) (n : u.length ≤ T.length + 1)
        (eq : t.val (j :: i :: T) = t.val u) : False := by
      rw [eq] at whole
      have := (fullTrace k d ‹T ⊆ t.holes w› s (by omega) c (by omega) whole).1
      omega
    simp only [three,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with m | m | m
    · exact z0 (m ▸ a)
    · exact out (m ▸ a)
    · exact f q (by simp) (by simp) m
  rw [allowance,ite_eq_right big,ite_eq_right only,ite_eq_right last]
  apply hits (t.Trace w T) (List.nodup_cons.mpr ⟨new,nd⟩)
  intro x m
  rcases List.mem_cons.mp m with rfl | m
  · exact ⟨cover _ ⟨_,List.cons_subset.mpr ⟨hj,p⟩,by simp; omega,rfl⟩,v⟩
  exact all x m

theorem Rich.rankSix {u : Reduced 6 xs ys} (h : u.Rich w) : 63 ≤ xs.length :=
  h.groups (b := 5) (fun _ ⟨v,a,b,e⟩ => e ▸ u.row _ a (by omega)) (by decide)

end Independent.Spectrum.Reduced
