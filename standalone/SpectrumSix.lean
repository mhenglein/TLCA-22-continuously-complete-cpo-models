import SpectrumIncidence

/-! Six labels require nine pair values. Every unordered pair has just
one output. Counting its two orders precludes the borderline value eight. -/
namespace Independent.Spectrum.Reduced
open FiniteRange
universe u
variable {A D : Type u} [Pos D] {xs : List D} {ys : List A}
variable (t : Reduced 5 xs ys)

omit [Pos D] in
private theorem atMostOne (l : List D) (d : l.Nodup) (v : D) :
    tot l (fun w => one (v = w)) ≤ 1 := by
  rw [card]
  have b : (select l (fun w => v = w)).length ≤ [v].length := by
    apply count (selectedND d)
    intro w h
    exact List.mem_singleton.mpr (selected.mp h).2.symm
  exact b

noncomputable def arc (v : D) (i j : A) := one (i ≠ j ∧ t.val [i,j] = v)

theorem arcsEven (v : D) :
    ∃ k, tot ys (fun i => tot ys (t.arc v i)) = 2 * k := by
  let a (i j : A) := one (i ∈ ys ∧ j ∈ ys ∧ i ≠ j ∧ t.val [i,j] = v)
  have e : tot ys (fun i => tot ys (t.arc v i)) = tot ys (fun i => tot ys (a i)) := by
    apply sumEq
    intro i hi
    exact sumEq fun j hj => by simp [a,arc,hi,hj]
  rw [e]
  apply parity
  · intro i; simp [a,one]
  intro i j
  by_cases hi : i ∈ ys
  · by_cases hj : j ∈ ys
    · simp [a,hi,hj,t.flip (by decide) i hi j hj,ne_comm]
    simp [a,hj]
  simp [a,hi]

theorem arcsBound (l : List D) (d : l.Nodup) :
    tot l (fun v => tot ys (fun i => tot ys (t.arc v i))) ≤ ys.length * (ys.length - 1) := by
  rw [swap l ys (fun v i => tot ys (t.arc v i))]
  apply sumHi
  intro i hi
  rw [swap l ys (fun v j => t.arc v i j)]
  have lim : tot ys (fun j => tot l (fun v => t.arc v i j)) ≤
      tot ys (fun j => one (i ≠ j)) := by
    apply sumLe
    intro j _
    by_cases h : i = j
    · simp [arc,h,one,sumFixed]
    rw [one,ite_eq_left (show i ≠ j from h)]
    apply Nat.le_trans _ (atMostOne l d (t.val [i,j]))
    apply sumLe
    intro v _
    by_cases e : t.val [i,j] = v
    · simp [arc,one,e]; split <;> omega
    simp [arc,one,e]
  have bound : 1 ≤ tot ys (fun j => one (¬ i ≠ j)) :=
    hits _ (v := [i]) (by simp) (by simp [hi])
  have b := complement ys (fun j => i ≠ j)
  rw [card] at bound
  omega

theorem six (l : List D) (d : l.Nodup) (m : ∀ v, v ∈ xs → v ∈ l)
    (e : ys.length = 6) : 9 ≤ (t.pairs l).length := by
  let n (v : D) := tot ys (fun i => one (t.PairAt v i))
  let edges (v : D) := tot ys (fun i => tot ys (t.arc v i))
  have each v (hv : v ∈ t.pairs l) : n v + n v ≤ edges v + 2 := by
    have c : n v ≤ 3 := by
      have k := t.pairCap (by decide) (selected.mp hv).2
      rw [e] at k
      exact k
    obtain ⟨k,hk⟩ := t.arcsEven v
    change edges v = 2 * k at hk
    have u : n v ≤ edges v := by
      apply sumLe
      intro i _
      by_cases h : t.PairAt v i
      · rw [one,ite_eq_left h]
        obtain ⟨j,hj,a,b⟩ := h
        exact hits (fun j => i ≠ j ∧ t.val [i,j] = v) (v := [j]) (by simp) (by simp [hj,a,b])
      simp [one,h]
    omega
  have b := sumLo (t.through (by decide) l m)
  rw [swap ys (t.pairs l) (fun i v => one (t.PairAt v i)),e] at b
  change 6 * (5 - 1) ≤ tot (t.pairs l) n at b
  have z := sumLe each
  rw [sumPlus,sumPlus,sumFixed] at z
  have g : tot (t.pairs l) edges ≤ 6 * (6 - 1) := by
    have k := t.arcsBound (t.pairs l) (selectedND d)
    rw [e] at k
    exact k
  omega

end Independent.Spectrum.Reduced
