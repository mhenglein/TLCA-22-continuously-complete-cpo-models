import EndpointCount

/-! Weights of pair values. We count actual endpoints. A label in
the support need not be an endpoint of a pair producing that value. -/
namespace Independent.Spectrum
open FiniteRange
universe u
variable {A D : Type u} [Pos D] {xs : List D} {ys : List A} {r : Nat}

namespace Reduced
variable (t : Reduced r xs ys)

/-- Charge relative to the maximum support of a triple. -/
noncomputable def cost (v : D) := ys.length + 3 - r - t.support v
noncomputable def endpoints (v : D) := tot ys (fun i => one (t.PairAt v i))

open Classical in
noncomputable def payment (v : D) := if t.PairOut v then t.cost v else 0

theorem paymentSum (l : List D) (p : D → Prop) (e : ∀ v, t.PairOut v → p v) :
    tot (select l p) t.payment = tot (t.pairs l) t.cost := by
  classical
  induction l with
  | nil => rfl
  | cons v l ih =>
    unfold pairs select at *
    by_cases h : t.PairOut v
    · simp only [List.filter_cons,decide_eq_true (e v h),decide_eq_true h,ite_true,tot,ih]
      simp [payment,h]
    by_cases q : p v <;> simp [q,h,tot,ih,payment]

theorem pairSize (hr : 4 ≤ r) {v} (e : t.PairOut v) :
    t.support v + (r-2) ≤ ys.length ∧ 1 ≤ t.cost v := by
  obtain ⟨i,hi,j,hj,_,rfl⟩ := e
  have b := t.cap [i,j] (by simp [hi,hj]) (by simp; omega)
  change t.support _ + (r-2) ≤ ys.length at b
  exact ⟨b,by unfold cost; omega⟩

theorem supportAt (hr : 3 ≤ r) (v) (i) (hi : i ∈ ys) (h : t.PairAt v i) :
    t.atom i ≤ v := by
  obtain ⟨j,hj,_,rfl⟩ := h
  exact t.up [i,j] (by simp [hi,hj]) (by simp; omega) _ (by simp)

theorem endpointLe (hr : 3 ≤ r) (v) : t.endpoints v ≤ t.support v := by
  apply sumLe
  intro i hi
  by_cases a : t.PairAt v i
  · simp [one,a,t.supportAt hr v i hi a]
  simp [one,a]

theorem pairTwo (hr : 3 ≤ r) {v} (p : t.PairOut v) : 2 ≤ t.endpoints v := by
  obtain ⟨i,hi,j,hj,ne,rfl⟩ := p
  apply hits (v := [i,j]) _ (by simp [ne])
  intro x h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact ⟨hi,_,hj,ne,rfl⟩
  · exact ⟨hj,_,hi,Ne.symm ne,t.flip hr _ hj _ hi⟩

theorem sparse (hr : 4 ≤ r) {v} (p : t.PairOut v) (no : ¬ t.Rich v)
    (sat : t.cost v = 1) : t.endpoints v + 2 ≤ t.support v := by
  apply Nat.le_of_not_gt
  intro bad
  apply no
  refine ⟨p,?_,?_⟩
  · have k := t.holeCount v
    unfold cost at sat
    omega
  intro i hi a n j hj b m
  apply Classical.byContradiction
  intro ne
  have d : (j :: i :: select ys (t.PairAt v)).Nodup := by
    simp [selected,ne,n,m,selectedND t.nd]
  have c := hits (l := ys) (fun x => t.atom x ≤ v) d (by
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨hj,b⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨hi,a⟩
    obtain ⟨s,e⟩ := selected.mp h
    exact ⟨s,t.supportAt (by omega) _ _ s e⟩)
  unfold endpoints support at bad
  rw [card] at bad
  simp only [List.length_cons] at c
  omega

theorem weighted (hr : 4 ≤ r) {v} (p : t.PairOut v) (no : ¬ t.Rich v) :
    t.endpoints v ≤ ys.length + 1 - r ∧
    t.endpoints v ≤ (ys.length - r) * t.cost v := by
  obtain ⟨s,h⟩ := t.pairSize hr p
  have l := t.endpointLe (by omega) v
  have m := t.pairTwo (by omega) p
  by_cases e : t.cost v = 1
  · have := t.sparse hr p no e
    rw [e,Nat.mul_one]
    omega
  have n : t.endpoints v ≤ ys.length + 1 - r := by unfold cost at *; omega
  have g := Nat.mul_le_mul_left (ys.length - r) (show 2 ≤ t.cost v by omega)
  exact ⟨n,by omega⟩

theorem costs (hr : 4 ≤ r) (l) (m : ∀ v, v ∈ xs → v ∈ l)
    (no : ∀ v, ¬ t.Rich v) :
    ys.length * (r-1) ≤ (t.pairs l).length * (ys.length + 1 - r) ∧
    ys.length * (r-1) ≤ tot (t.pairs l) t.cost * (ys.length - r) := by
  have lower := sumLo (t.through hr l m)
  rw [swap ys (t.pairs l) (fun i v => one (t.PairAt v i))] at lower
  have e (v) (h : v ∈ t.pairs l) := t.weighted hr (selected.mp h).2 (no v)
  constructor
  · exact Nat.le_trans lower (sumHi fun v h => (e v h).1)
  have b := sumLe (fun v h => (e v h).2)
  have dist (vs : List D) : tot vs (fun v => (ys.length - r) * t.cost v) =
      tot vs t.cost * (ys.length - r) := by
    induction vs with
    | nil => simp [tot]
    | cons i l ih => rw [tot,ih,tot,Nat.add_mul,Nat.mul_comm _ (t.cost i)]
  rw [dist] at b
  exact Nat.le_trans lower b

end Reduced
end Independent.Spectrum
