import LayerCounts
import TournamentTable

/-! What the three overlapping layer estimates imply for first omissions. -/
namespace Independent.Spectrum
open FiniteRange WitnessCube
universe u
variable {A D : Type u} [Pos D] {xs : List D} {ys : List A}

/-- The numerical assumptions alone allow m = 8, q = 10, p = 25, n = 37. -/
theorem layerEstimate {m n p q : Nat} (big : 8 ≤ m) (pairs : m * 5 ≤ q * (m - 4))
    (short : m * 14 + q ≤ p * (m - 3)) (long : m * 23 + q + p ≤ n * (m - 2)) :
    54 ≤ 2*m + 1 + n ∧ (2*m + 1 + n < 63 → m ≤ 16) := by
  have many : 23 ≤ n := by
    apply Nat.le_of_not_gt
    intro lt
    have := Nat.mul_le_mul_right (m - 2) (show n ≤ 22 by omega)
    omega
  by_cases e : m = 8
  · subst m; omega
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
  by_cases e : m = 16
  · subst m; omega
  by_cases e : m = 17
  · subst m; omega
  by_cases e : m = 18
  · subst m; omega
  by_cases e : m = 19
  · subst m; omega
  omega

theorem Reduced.sixLayers (t : Reduced 6 xs ys) (small : xs.length < 63) :
    54 ≤ xs.length ∧ 8 ≤ ys.length ∧ ys.length ≤ 16 := by
  obtain ⟨big,_⟩ := t.window (by decide) small
  obtain ⟨l,d,h⟩ := uniqueCover xs
  have m : ∀ v, v ∈ xs → v ∈ l := fun v => (h v).mpr
  obtain ⟨short,long⟩ := t.layerCounts l d m
  obtain ⟨bound,window⟩ := layerEstimate big (t.pairCount (by decide) l m) short long
  obtain ⟨nd,sub,eq⟩ := t.edges (by decide)
  have both : (t.outside ++ t.layer 4 l).Nodup :=
    List.nodup_append.mpr ⟨nd,selectedND d,fun _ ha _ hb x =>
      (t.layerDisjoint (selected.mp hb).2).2 (x ▸ ha)⟩
  have k := count (ys := xs) both (by
    intro v hv
    exact (List.mem_append.mp hv).elim (fun p => sub p)
      (fun q => (t.layerDisjoint (selected.mp q).2).1))
  rw [List.length_append,eq] at k
  exact ⟨Nat.le_trans bound k,big,window (Nat.lt_of_le_of_lt k small)⟩

variable [Action D] {f : D → D}

/-- A failure below 63 needs at least 54 entries and 8 to 16 labels. -/
theorem sixLayers [Complete D] (s : Scott D) (M : Core D) (r : Reflects D)
    (prev : SmallMaps 31 D) (c : Cont f) (no : ¬ Code f)
    (h : Covers xs f) (size : xs.length < 63) :
    54 ≤ xs.length ∧ ∃ ys : List (Step s f), Nonempty (Reduced 6 xs ys) ∧
      8 ≤ ys.length ∧ ys.length ≤ 16 := by
  obtain ⟨ys,⟨t⟩,_⟩ := window s M r (by decide : 3 ≤ 6) prev c no h size
  obtain ⟨lo,big,small⟩ := t.sixLayers size
  exact ⟨lo,ys,⟨t⟩,big,small⟩

theorem throughFiftyThree [Complete D] (s : Scott D) (M : Core D) (r : Reflects D)
    (prev : SmallMaps 31 D) : SmallMaps 53 D := by
  rintro f c ⟨xs,len,h⟩
  apply Classical.byContradiction
  intro no
  have := (sixLayers s M r prev c no h (by omega)).1
  omega

theorem gapFiftyThree [Complete D] (s : Scott D) (M : Core D) (r : Reflects D)
    {n} (lo : 32 ≤ n) (hi : n ≤ 53) : ¬ First D n := by
  rintro ⟨sm,no⟩
  exact no (fewer hi (throughFiftyThree s M r (fewer (by omega) sm)))

end Independent.Spectrum
