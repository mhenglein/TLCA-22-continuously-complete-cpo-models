import EndpointWeights

/-! The two local counts. If a pair has almost every possible endpoint,
count four entries in each appropriate group. Otherwise use the weights. -/
namespace Independent.Spectrum
open FiniteRange
universe u
variable {A D : Type u} [Pos D] {xs : List D} {ys : List A}

theorem fiveEstimate {m q z n : Nat} (a : 5 ≤ m)
    (b : m * 4 ≤ q * (m + 1 - 5)) (c : m * 4 ≤ z * (m - 5))
    (e : m * 10 + z ≤ n * (m - 2)) :
    16 ≤ m + q ∧ 24 ≤ m + n ∧ m ≠ 5 := by
  have low : 4 ≤ q := by
    apply Nat.le_of_not_gt
    intro lt
    have := Nat.mul_le_mul_right (m+1-5) (show q ≤ 3 by omega)
    omega
  have ten : 11 ≤ n := by
    apply Nat.le_of_not_gt
    intro lt
    have := Nat.mul_le_mul_right (m-2) (show n ≤ 10 by omega)
    omega
  by_cases k : m = 5
  · subst m; omega
  by_cases k : m = 6
  · subst m; omega
  by_cases k : m = 7
  · subst m; omega
  by_cases k : m = 8
  · subst m; omega
  by_cases k : m = 9
  · subst m; omega
  by_cases k : m = 10
  · subst m; omega
  by_cases k : m = 11
  · subst m; omega
  by_cases k : m = 12
  · subst m; omega
  omega

namespace Reduced
variable (t : Reduced 5 xs ys)

/-- Reduce an input of length at most three to an empty input, a single
label, or an input containing two distinct labels. -/
theorem coverShort {b : Nat} (small : b ≤ 3) (l : List D)
    (more : ∀ u : List A, u ⊆ ys → u.length ≤ b →
      (∃ i, i ∈ u ∧ ∃ j, j ∈ u ∧ i ≠ j) → t.val u ∈ l)
    (v) (h : t.Short b v) : v ∈ t.val [] :: (ys.map t.atom ++ l) := by
  obtain ⟨u,a,len,rfl⟩ := h
  cases u with
  | nil => simp
  | cons i u =>
    apply List.mem_cons_of_mem
    apply List.mem_append.mpr
    by_cases p : ∃ j, j ∈ u ∧ i ≠ j
    · obtain ⟨j,hj,ne⟩ := p
      exact .inr (more _ a len ⟨i,by simp,j,by simp [hj],ne⟩)
    have sub : i :: u ⊆ [i] := by
      intro j m
      rw [List.mem_singleton]
      rcases List.mem_cons.mp m with rfl | m
      · rfl
      exact Classical.byContradiction fun n => p ⟨j,m,Ne.symm n⟩
    have hi := (List.cons_subset.mp a).1
    exact .inl (List.mem_map.mpr ⟨i,hi,Pos.anti (t.up _ a (by omega) _ (by simp))
      (tr (t.inc _ _ sub (by simp [hi]) (by simp) (by omega)) (t.single i hi))⟩)

theorem richFive {w} (e : t.Rich w) (l) (m : ∀ v, v ∈ xs → v ∈ l) :
    15 ≤ ys.length + (t.pairs l).length ∧ 25 ≤ ys.length + (t.interior l).length := by
  have p : 16 ≤ (t.val [] :: (ys.map t.atom ++ t.pairs l)).length := by
    apply e.groups (b := 2) _ (by decide)
    apply t.coverShort (by decide)
    intro u a n two
    obtain ⟨i,hi,j,hj,ne⟩ := two
    apply selected.mpr
    refine ⟨m _ (t.row _ a (by omega)),i,a hi,j,a hj,ne,?_⟩
    have sub : u ⊆ [i,j] := by
      intro x hx
      apply Classical.byContradiction
      intro out
      have nd : [x,i,j].Nodup := List.nodup_cons.mpr ⟨out,by simp [ne]⟩
      have c := count nd (ys := u) (fun _ h => (show [x,i,j] ⊆ u by simp [hx,hi,hj]) h)
      simp only [List.length_cons,List.length_nil] at c
      omega
    have b : [i,j] ⊆ u := by simp [hi,hj]
    exact Pos.anti (t.inc _ _ b a (by omega) (by simp))
      (t.inc _ _ sub (b.trans a) (by simp) (by omega))
  have q : 26 ≤ (t.val [] :: (ys.map t.atom ++ t.interior l)).length := by
    apply e.groups (b := 3) _ (by decide)
    apply t.coverShort (by decide)
    exact fun u a b h => selected.mpr ⟨m _ (t.row _ a (by omega)),u,a,b,rfl,h⟩
  simp only [List.length_cons,List.length_append,List.length_map] at p q
  omega

theorem interiorWeight (l : List D) (d : l.Nodup) (m : ∀ v, v ∈ xs → v ∈ l) :
    ys.length * 10 + tot (t.pairs l) t.cost ≤ (t.interior l).length * (ys.length - 2) := by
  have lower := sumLo (t.localTen l d m)
  rw [swap ys (t.interior l) (fun i v => one (t.atom i ≤ v))] at lower
  have cost (v) (hv : v ∈ t.interior l) : t.support v + t.payment v ≤ ys.length - 2 := by
    by_cases p : t.PairOut v
    · rw [payment,ite_eq_left p]
      have k := (t.pairSize (by decide) p).1
      unfold Reduced.cost
      omega
    rw [payment,ite_eq_right p]
    obtain ⟨u,a,b,rfl,_⟩ := (selected.mp hv).2
    have k := t.cap _ a (by omega)
    unfold support
    omega
  have c := sumHi cost
  rw [sumPlus,show tot (t.interior l) t.payment = _ from
    t.paymentSum l t.Inside (fun _ => t.pairInside)] at c
  exact Nat.le_trans (Nat.add_le_add_right lower _) c

theorem fiveCounts (l : List D) (d : l.Nodup) (m : ∀ v, v ∈ xs → v ∈ l) :
    15 ≤ ys.length + (t.pairs l).length ∧ 24 ≤ ys.length + (t.interior l).length ∧
    (ys.length = 5 → 25 ≤ ys.length + (t.interior l).length) := by
  by_cases e : ∃ v, t.Rich v
  · obtain ⟨v,h⟩ := e
    obtain ⟨a,b⟩ := t.richFive h l m
    exact ⟨a,by omega,fun _ => b⟩
  obtain ⟨b,c⟩ := t.costs (by decide) l m (fun v h => e ⟨v,h⟩)
  have k := fiveEstimate t.large b c (t.interiorWeight l d m)
  omega

end Reduced
end Independent.Spectrum
