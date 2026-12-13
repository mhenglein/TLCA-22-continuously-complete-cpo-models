import SpectrumSums

/-! Double counting the distinct pair outputs through each label. -/
namespace Independent.Spectrum
open FiniteRange
universe u
variable {A D : Type u} [Pos D] {r : Nat} {xs : List D} {ys : List A}

theorem complement (l : List A) (p : A → Prop) :
    tot l (fun i => one (p i)) + (select l (fun i => ¬ p i)).length = l.length := by
  rw [← card,← sumPlus]
  have e := sumEq (l := l) (f := fun i => one (p i) + one (¬ p i))
    (g := fun _ => 1) (fun i _ => by by_cases h : p i <;> simp [one,h])
  rw [e,sumFixed,Nat.mul_one]

namespace Reduced
variable (t : Reduced r xs ys)

def PairAt (v : D) (i : A) := ∃ j, j ∈ ys ∧ i ≠ j ∧ t.val [i,j] = v

def PairOut (v : D) := ∃ i, i ∈ ys ∧ t.PairAt v i

noncomputable def pairs (l : List D) := select l t.PairOut

theorem flip (h : 3 ≤ r) (i) (hi : i ∈ ys) (j) (hj : j ∈ ys) :
    t.val [i,j] = t.val [j,i] := by
  have e (a b : A) (ha : a ∈ ys) (hb : b ∈ ys) : t.val [a,b] ≤ t.val [b,a] :=
    t.inc _ _ (by simp) (by simp [ha,hb]) (by simp; omega) (by simp; omega)
  exact Pos.anti (e i j hi hj) (e j i hj hi)

theorem cap (u : List A) (a : u ⊆ ys) (b : u.length < r) :
    tot ys (fun i => one (t.atom i ≤ t.val u)) + (r - u.length) ≤ ys.length := by
  let v := select ys (fun i => ¬ t.atom i ≤ t.val u)
  have h := complement ys (fun i => t.atom i ≤ t.val u)
  change _ + v.length = _ at h
  suffices r ≤ (u ++ v).length by rw [List.length_append] at this; omega
  apply Nat.le_of_not_gt
  intro lt
  have sub : u ++ v ⊆ ys := by
    intro i m
    exact (List.mem_append.mp m).elim (fun m => a m) (fun m => (selected.mp m).1)
  apply t.no _ (t.row _ sub lt)
  intro i hi
  by_cases n : t.atom i ≤ t.val u
  · exact tr n (t.inc _ _ (fun _ m => List.mem_append_left _ m) sub lt b)
  exact t.up _ sub lt _ (List.mem_append_right _ (selected.mpr ⟨hi,n⟩))

theorem pairCap (h : 3 ≤ r) {v} (e : t.PairOut v) :
    tot ys (fun i => one (t.PairAt v i)) ≤ ys.length - (r - 2) := by
  have l : tot ys (fun i => one (t.PairAt v i)) ≤ tot ys (fun i => one (t.atom i ≤ v)) := by
    apply sumLe
    intro i hi
    by_cases n : t.PairAt v i
    · obtain ⟨j,hj,_,eq⟩ := n
      have b : t.atom i ≤ v := eq ▸ t.up [i,j] (by simp [hi,hj]) (by simp; omega) i (by simp)
      simp [one,b]; split <;> omega
    simp [one,n]
  obtain ⟨i,hi,j,hj,_,rfl⟩ := e
  have c := t.cap [i,j] (by simp [hi,hj]) (by simp; omega)
  simp only [List.length_cons,List.length_nil] at c
  omega

theorem through (h : 4 ≤ r) (l : List D) (m : ∀ v, v ∈ xs → v ∈ l) (i) (hi : i ∈ ys) :
    r - 1 ≤ tot (t.pairs l) (fun v => one (t.PairAt v i)) := by
  -- Enlarge the input list one label at a time. Each new pair output
  -- differs from all old pairs because they lie below the old joint value.
  have steps : ∀ k : Nat, k < r → ∃ u : List A, u ⊆ ys ∧ i ∈ u ∧ u.length = k+1 ∧
      ∃ w : List D, w.Nodup ∧ w.length = k ∧
        ∀ v, v ∈ w → t.PairAt v i ∧ (u.length < r → v ≤ t.val u) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨[i],by simp [hi],by simp,rfl,[],by simp⟩
    | succ k ih =>
      intro lt
      obtain ⟨u,a,iu,len,w,d,size,all⟩ := ih (by omega)
      have short : u.length < r := by omega
      obtain ⟨j,hj,n⟩ := t.miss _ (t.row _ a short)
      have ne : i ≠ j := fun e => n (e ▸ t.up _ a short i iu)
      have sub : [i,j] ⊆ ys := by simp [hi,hj]
      have fresh : t.val [i,j] ∉ w := fun m =>
        n (tr (t.up _ sub (by simp; omega) j (by simp)) ((all _ m).2 short))
      have b := List.cons_subset.mpr ⟨hj,a⟩
      refine ⟨j :: u,b,by simp [iu],by simp [len],t.val [i,j] :: w,
        List.nodup_cons.mpr ⟨fresh,d⟩,by simp [size],?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | z
      · exact ⟨⟨j,hj,ne,rfl⟩,fun s => t.inc _ _ (by simp [iu]) b s (by simp; omega)⟩
      exact ⟨(all _ z).1,fun s => tr ((all _ z).2 short)
        (t.inc _ _ (fun _ p => List.mem_cons_of_mem _ p) b s short)⟩
  obtain ⟨_,_,_,_,w,d,size,all⟩ := steps (r - 1) (by omega)
  rw [← size]
  apply hits _ d
  intro v hv
  have p := (all v hv).1
  refine ⟨selected.mpr ⟨m _ ?_,i,hi,p⟩,p⟩
  obtain ⟨j,hj,_,rfl⟩ := p
  exact t.row _ (by simp [hi,hj]) (by simp; omega)

theorem pairCount (h : 4 ≤ r) (l : List D) (m : ∀ v, v ∈ xs → v ∈ l) :
    ys.length * (r-1) ≤ (t.pairs l).length * (ys.length - (r-2)) := by
  have b := sumLo (t.through h l m)
  rw [swap ys (t.pairs l) (fun i v => one (t.PairAt v i))] at b
  exact Nat.le_trans b (sumHi fun v hv => t.pairCap (by omega) (selected.mp hv).2)

end Reduced
end Independent.Spectrum
