import EndpointTrace

/-! Distinct entries within one trace. The inputs may contain repeated
labels and the cover may have extra entries. -/
namespace Independent.Spectrum.Reduced
open FiniteRange
universe u
variable {A D : Type u} [Pos D] {xs : List D} {ys : List A} {r : Nat}
variable {t : Reduced r xs ys} {w : D} {T : List A}

theorem Rich.fourth (h : t.Rich w) (d : T.Nodup) (a : T ⊆ t.holes w)
    (s : T.length + 2 < r) (i) (hi : i ∈ ys) (e : t.PairAt w i) :
    ∃ j, j ∈ ys ∧ t.Trace w T (t.val (j :: i :: T)) ∧
      ∀ x, x ∈ ys → t.atom x ≤ w → t.atom x ≤ t.val (j :: i :: T) := by
  obtain ⟨j,hj,_,eq⟩ := e
  have sub : T ⊆ ys := fun _ m => (selected.mp (a m)).1
  have b := List.cons_subset.mpr ⟨hj,List.cons_subset.mpr ⟨hi,sub⟩⟩
  have g : w ≤ t.val (j :: i :: T) := eq ▸
    t.inc [i,j] _ (by simp) b s (by simp; omega)
  have all x (_ : x ∈ ys) (m : t.atom x ≤ w) := tr m g
  exact ⟨j,hj,(fullTrace h.size d a b s (by simp) (by simp) all).2,all⟩

theorem Rich.first (h : t.Rich w) (d : T.Nodup) (a : T ⊆ t.holes w) :
    ∃ i, i ∈ ys ∧ t.PairAt w i ∧ ¬ t.atom i ≤ t.val T := by
  have l := count d (ys := t.holes w) (fun _ m => a m)
  have k := h.size
  have sub : T ⊆ ys := fun _ m => (selected.mp (a m)).1
  apply Classical.byContradiction
  intro n
  have all (i) (hi : i ∈ ys) (m : t.PairAt w i) : t.atom i ≤ t.val T :=
    Classical.byContradiction fun g => n ⟨i,hi,m,g⟩
  suffices ∃ u : List A, u ⊆ ys ∧ T ⊆ u ∧ u.length ≤ T.length+1 ∧
      ∀ i, i ∈ ys → t.atom i ≤ w → t.atom i ≤ t.val u by
    obtain ⟨u,b,g,size,f⟩ := this
    have := (fullTrace k d a b (by omega) g (by omega) f).1
    omega
  by_cases v : ∃ z, z ∈ ys ∧ t.atom z ≤ w ∧ ¬ t.PairAt w z
  · obtain ⟨z,hz,u,b⟩ := v
    have p := List.cons_subset.mpr ⟨hz,sub⟩
    refine ⟨z :: T,p,by simp,by simp,?_⟩
    intro i hi m
    by_cases e : t.PairAt w i
    · exact tr (all i hi e) (t.inc _ _ (by simp) p (by simp; omega) (by omega))
    exact t.up _ p (by simp; omega) _ (List.mem_cons.mpr (.inl (h.many z hz u b i hi m e)))
  exact ⟨T,sub,List.Subset.refl _,by omega,fun i hi m =>
    all i hi (Classical.byContradiction fun e => v ⟨i,hi,m,e⟩)⟩

/-- Restrict a trace on a larger input, keeping all chosen outside labels. -/
theorem traceSub {u z} (b : z ⊆ ys) (len : z.length < r)
    (c : T ⊆ u) (p : u ⊆ z) (small : u.length < r)
    (g : t.Trace w T (t.val z)) : t.Trace w T (t.val u) :=
  fun i hi => ⟨fun m => (g i hi).mp (tr m (t.inc _ _ p b len small)),
    fun m => t.up _ (p.trans b) small _ (c m)⟩

/-- If the other label is the one missing endpoint, adjoining it
together with the first label forces the full support. -/
theorem Rich.second (h : t.Rich w) (d : T.Nodup) (a : T ⊆ t.holes w)
    (i) (hi : i ∈ ys) :
    ∃ z, z ∈ ys ∧ t.atom z ≤ w ∧ ¬ t.atom z ≤ t.val (i :: T) ∧
      t.Trace w T (t.val (z :: T)) := by
  have l := count d (ys := t.holes w) (fun _ m => a m)
  have k := h.size
  have sub : T ⊆ ys := fun _ m => (selected.mp (a m)).1
  have p := List.cons_subset.mpr ⟨hi,sub⟩
  have miss : ∃ z, z ∈ ys ∧ t.atom z ≤ w ∧ ¬ t.atom z ≤ t.val (i :: T) := by
    apply Classical.byContradiction
    intro n
    have f x hx m : t.atom x ≤ t.val (i :: T) :=
      Classical.byContradiction fun e => n ⟨x,hx,m,e⟩
    have := (fullTrace k d a p (by simp; omega) (by simp) (by simp) f).1
    simp at this
  by_cases full : T.length = (t.holes w).length
  · obtain ⟨z,hz,g,n⟩ := miss
    refine ⟨z,hz,g,n,?_⟩
    intro x hx
    have m : x ∈ T := by
      apply Classical.byContradiction
      intro out
      have le := count (List.nodup_cons.mpr ⟨out,d⟩) (ys := t.holes w)
        (fun _ e => (List.cons_subset.mpr ⟨hx,a⟩) e)
      rw [List.length_cons] at le
      omega
    exact ⟨fun _ => m,fun _ => t.up _ (List.cons_subset.mpr ⟨hz,sub⟩)
      (by simp; omega) _ (by simp [m])⟩
  have short : T.length + 2 < r := by omega
  by_cases some : ∃ z, z ∈ ys ∧ t.PairAt w z ∧ ¬ t.atom z ≤ t.val (i :: T)
  · obtain ⟨z,hz,u,n⟩ := some
    obtain ⟨j,hj,g,_⟩ := h.fourth d a short z hz u
    have wt : t.atom z ≤ w := by
      obtain ⟨y,hy,_,eq⟩ := u
      exact eq ▸ t.up [z,y] (by simp [hz,hy]) (by simp; omega) z (by simp)
    exact ⟨z,hz,wt,n,traceSub (List.cons_subset.mpr ⟨hj,List.cons_subset.mpr ⟨hz,sub⟩⟩)
      short (by simp) (by simp) (by simp; omega) g⟩
  obtain ⟨z,hz,u,n⟩ := miss
  have out : ¬ t.PairAt w z := fun m => some ⟨z,hz,m,n⟩
  have b := List.cons_subset.mpr ⟨hz,p⟩
  have f (x) (hx : x ∈ ys) (m : t.atom x ≤ w) : t.atom x ≤ t.val (z :: i :: T) := by
    by_cases e : t.PairAt w x
    · have y : t.atom x ≤ t.val (i :: T) :=
        Classical.byContradiction fun c => some ⟨x,hx,e,c⟩
      exact tr y (t.inc _ _ (by simp) b short (by simp; omega))
    exact t.up _ b short _ (List.mem_cons.mpr (.inl (h.many z hz u out x hx m e)))
  have g := (fullTrace k d a b short (by simp) (by simp) f).2
  exact ⟨z,hz,u,n,traceSub b short (by simp) (by simp) (by simp; omega) g⟩

end Independent.Spectrum.Reduced
