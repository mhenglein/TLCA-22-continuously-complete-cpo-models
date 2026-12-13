import EndpointCharge

/-! Representation through 31 forces representation through 56. -/
namespace Independent.Spectrum
open FiniteRange WitnessCube
universe u
variable {A D : Type u} [Pos D] {xs : List D} {ys : List A}

theorem endpointEstimate {m s n p z : Nat} (lo : 8 ≤ m) (hi : m ≤ 16)
    (base : m * 5 ≤ z * (m - 6))
    (fee : 9 ≤ m → m * 15 ≤ z * (2 * (m - 6)) + s * 5)
    (short : m * 15 + z ≤ p * (m - 3)) (long : m * 24 + s + z + p ≤ n * (m - 2)) :
    57 ≤ 2*m + 1 + n ∧ (2*m + 1 + n < 63 → m ≤ 15) := by
  by_cases e : m = 8
  · subst m; omega
  have := fee (by omega)
  clear fee
  by_cases e : m = 9
  · subst m; omega
  by_cases e : m = 10
  · subst m; omega
  by_cases e : m = 11
  · subst m; omega
  by_cases e : m = 12
  · subst m; omega
  by_cases e : m = 13
  · subst m; omega
  by_cases e : m = 14
  · subst m; omega
  by_cases e : m = 15
  · subst m; omega
  have e : m = 16 := by omega
  subst m; omega

theorem Reduced.endpointsBound (t : Reduced 6 xs ys) (small : xs.length < 63) :
    57 ≤ xs.length ∧ 8 ≤ ys.length ∧ ys.length ≤ 15 := by
  obtain ⟨_,lo,hi⟩ := t.sixLayers small
  have no (v) (e : t.Rich v) : False := Nat.not_le_of_gt small e.rankSix
  obtain ⟨l,d,h⟩ := uniqueCover xs
  have m : ∀ v, v ∈ xs → v ∈ l := fun _ e => (h _).mpr e
  have base := (t.costs (by decide) l m no).2
  obtain ⟨short,long⟩ := t.paidLayers l d m
  obtain ⟨bound,labels⟩ := endpointEstimate lo hi base (t.charges l m no) short long
  obtain ⟨nd,sub,eq⟩ := t.edges (by decide)
  have both : (t.outside ++ t.layer 4 l).Nodup :=
    List.nodup_append.mpr ⟨nd,selectedND d,fun _ ha _ hb x =>
      (t.layerDisjoint (selected.mp hb).2).2 (x ▸ ha)⟩
  have k := count (ys := xs) both (by
    intro v hv
    exact (List.mem_append.mp hv).elim (fun p => sub p)
      (fun q => (t.layerDisjoint (selected.mp q).2).1))
  rw [List.length_append,eq] at k
  exact ⟨Nat.le_trans bound k,lo,labels (Nat.lt_of_le_of_lt k small)⟩

variable [Action D] {f : D → D}

/-- The size is measured by any list covering the output range.
The label count is a separate restriction on the reduced table. -/
theorem endpointWindow [Complete D] (s : Scott D) (M : Core D) (r : Reflects D)
    (prev : SmallMaps 31 D) (c : Cont f) (no : ¬ Code f)
    (h : Covers xs f) (size : xs.length < 63) :
    57 ≤ xs.length ∧ ∃ ys : List (Step s f), Nonempty (Reduced 6 xs ys) ∧
      8 ≤ ys.length ∧ ys.length ≤ 15 := by
  obtain ⟨ys,⟨t⟩,_⟩ := window s M r (by decide : 3 ≤ 6) prev c no h size
  obtain ⟨lo,big,small⟩ := t.endpointsBound size
  exact ⟨lo,ys,⟨t⟩,big,small⟩

theorem throughFiftySix [Complete D] (s : Scott D) (M : Core D) (r : Reflects D)
    (prev : SmallMaps 31 D) : SmallMaps 56 D := by
  rintro f c ⟨xs,len,h⟩
  apply Classical.byContradiction
  intro no
  have := (endpointWindow s M r prev c no h (by omega)).1
  omega

theorem gapFiftySix [Complete D] (s : Scott D) (M : Core D) (r : Reflects D)
    {n} (lo : 32 ≤ n) (hi : n ≤ 56) : ¬ First D n := by
  rintro ⟨sm,no⟩
  exact no (fewer hi (throughFiftySix s M r (fewer (by omega) sm)))

end Independent.Spectrum
