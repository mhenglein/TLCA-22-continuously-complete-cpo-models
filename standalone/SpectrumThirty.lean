import SpectrumLink

/-! The jump from fifteen through thirty. -/
namespace Independent.Spectrum
open FiniteRange WitnessCube
universe u
variable {A D : Type u} [Pos D] {xs : List D} {ys : List A}

theorem estimate {m n q : Nat} (b : 6 ≤ m)
    (pairs : m * 4 ≤ q * (m - 3)) (corner : m = 6 → 9 ≤ q)
    (inc : m * 10 + q ≤ n * (m - 2)) : 31 ≤ 2 * m + 1 + n := by
  have ten : 10 ≤ n := by
    apply Nat.le_of_not_gt
    intro lt
    have := Nat.mul_le_mul_right (m - 2) (show n ≤ 9 by omega)
    omega
  by_cases s : m = 6
  · subst m; have := corner rfl; omega
  by_cases s : m = 7
  · subst m; omega
  by_cases s : m = 8
  · subst m; omega
  by_cases s : m = 9
  · subst m; omega
  omega

namespace Reduced
variable (t : Reduced 5 xs ys)

theorem disjoint {v} (e : t.Inside v) : v ∈ xs ∧ v ∉ t.outside := by
  obtain ⟨u,a,b,rfl,i,hi,j,hj,ne⟩ := e
  have x := t.up _ a (by omega) i hi
  have y := t.up _ a (by omega) j hj
  refine ⟨t.row _ a (by omega),?_⟩
  intro m
  rcases List.mem_cons.mp m with h | h
  · rw [h] at x; exact t.fresh (by decide) i (a hi) x
  rcases List.mem_append.mp h with m | m
  · obtain ⟨k,hk,eq⟩ := List.mem_map.mp m
    rw [← eq] at x y
    exact ne ((t.anti i (a hi) k hk x).trans (t.anti j (a hj) k hk y).symm)
  obtain ⟨k,hk,eq⟩ := List.mem_map.mp m
  exact t.away _ a (by omega) k hk eq.symm

theorem incidences (l : List D) (d : l.Nodup) (m : ∀ v, v ∈ xs → v ∈ l) :
    ys.length * 10 + (t.pairs l).length ≤ (t.interior l).length * (ys.length - 2) := by
  have lower := sumLo (t.localTen l d m)
  rw [swap ys (t.interior l) (fun i v => one (t.atom i ≤ v))] at lower
  have extra : (t.pairs l).length ≤ tot (t.interior l) (fun v => one (t.PairOut v)) := by
    apply hits _ (selectedND d)
    intro v hv
    obtain ⟨hl,p⟩ := selected.mp hv
    refine ⟨selected.mpr ⟨hl,?_⟩,p⟩
    obtain ⟨i,hi,j,hj,ne,rfl⟩ := p
    exact ⟨[i,j],by simp [hi,hj],by simp,rfl,i,by simp,j,by simp,ne⟩
  have b := Nat.add_le_add lower extra
  rw [← sumPlus] at b
  apply Nat.le_trans b
  apply sumHi
  intro v hv
  by_cases h : t.PairOut v
  · rw [one,ite_eq_left h]
    obtain ⟨i,hi,j,hj,_,rfl⟩ := h
    have k := t.cap [i,j] (by simp [hi,hj]) (by simp)
    simp only [List.length_cons,List.length_nil] at k
    omega
  rw [one,ite_eq_right h]
  obtain ⟨u,a,len,rfl,_⟩ := (selected.mp hv).2
  have k := t.cap u a (by omega)
  omega

include t in
theorem thirtyOne : 31 ≤ xs.length := by
  by_cases e : ys.length = 5
  · exact t.tight e
  obtain ⟨l,d,h⟩ := uniqueCover xs
  have m : ∀ v, v ∈ xs → v ∈ l := fun v => (h v).mpr
  have g := t.large
  have b := estimate (by omega : 6 ≤ ys.length) (t.pairCount (by decide) l m)
    (t.six l d m) (t.incidences l d m)
  obtain ⟨nd,sub,eq⟩ := t.edges (by decide)
  have both : (t.outside ++ t.interior l).Nodup :=
    List.nodup_append.mpr ⟨nd,selectedND d,fun _ ha _ hb x =>
      (t.disjoint (selected.mp hb).2).2 (x ▸ ha)⟩
  have k := count (ys := xs) both (by
    intro v hv
    exact (List.mem_append.mp hv).elim (fun p => sub p)
      (fun q => (t.disjoint (selected.mp q).2).1))
  rw [List.length_append,eq] at k
  exact Nat.le_trans b k

end Reduced

variable [Action D] {s : Scott D} {f : D → D}

theorem Conflict.five (z : Conflict s f) (M : Core D) (r : Reflects D) (c : Cont f)
    {n} (h : AtMost n f) (five : 5 ≤ z.t.length) : 31 ≤ n := by
  obtain ⟨xs,len,cover⟩ := h
  obtain ⟨t⟩ := z.table M r c cover (by decide : 2 ≤ 5) five
  obtain ⟨_,⟨u⟩⟩ := reduce t z.bad.unique
  exact Nat.le_trans u.thirtyOne len

theorem throughThirty [Complete D] (s : Scott D) (M : Core D) (r : Reflects D)
    (fifteen : SmallMaps 15 D) : SmallMaps 30 D := by
  intro f c h
  apply Classical.byContradiction
  intro no
  obtain ⟨z⟩ := conflict s M r (fewer (by decide) fifteen) c no
  have lt : z.t.length ≤ 4 := Nat.le_of_not_gt fun five =>
    (by decide : ¬ 31 ≤ 30) (z.five M r c h five)
  exact missingAt (z.cube M r) lt fifteen

theorem gapThirty [Complete D] (s : Scott D) (M : Core D) (r : Reflects D)
    {n} (lo : 16 ≤ n) (hi : n ≤ 30) : ¬ First D n := by
  rintro ⟨sm,no⟩
  exact no (fewer hi (throughThirty s M r (fewer (by omega) sm)))

theorem sharpThirty : First (Uniform.D (r := 5) (by decide)) 31 :=
  Uniform.threshold (r := 5) (by decide)

end Independent.Spectrum
