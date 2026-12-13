import EndpointLocal

/-! Integral weights suffice. Each actual endpoint of a pair value pays
two units if marked and three otherwise. The extra unit matters when
the number of labels is nine or ten. -/
namespace Independent.Spectrum
open FiniteRange
universe u
variable {A D : Type u} [Pos D] {xs : List D} {ys : List A}

omit [Pos D] in
theorem sumTimes (l : List D) (f : D → Nat) (c : Nat) :
    tot l (fun v => f v * c) = tot l f * c := by
  induction l with
  | nil => simp [tot]
  | cons v l ih => rw [tot,ih,tot,Nat.add_mul]

namespace Reduced
variable (t : Reduced 6 xs ys)

noncomputable def marks := tot ys (fun i => one (t.Mark i))
noncomputable def fee (i : A) := 3 - one (t.Mark i)

theorem charges (l : List D) (m : ∀ v, v ∈ xs → v ∈ l)
    (no : ∀ v, ¬ t.Rich v) (big : 9 ≤ ys.length) :
    ys.length * 15 ≤ tot (t.pairs l) t.cost * (2 * (ys.length - 6)) + t.marks * 5 := by
  let pay (i : A) (v : D) := one (t.PairAt v i) * t.fee i
  have lo (i) (hi : i ∈ ys) :
      15 ≤ tot (t.pairs l) (pay i) + one (t.Mark i) * 5 := by
    have h := t.through (by decide) l m i hi
    unfold one at h
    unfold pay
    rw [sumTimes]
    by_cases a : t.Mark i <;> simp [fee,one,a] <;> omega
  have hi (v) (hv : v ∈ t.pairs l) :
      tot ys (fun i => pay i v) ≤ t.cost v * (2 * (ys.length - 6)) := by
    have p := (selected.mp hv).2
    obtain ⟨e,g⟩ := t.weighted (by decide) p (no v)
    by_cases sat : t.cost v = 1
    · have bound : tot ys (fun i => pay i v) ≤ t.endpoints v * 2 := by
        rw [endpoints,← sumTimes]
        apply sumLe
        intro i _
        by_cases a : t.PairAt v i
        · have mark : t.Mark i := ⟨_,a,sat⟩
          simp [pay,fee,one,a,mark]
        simp [pay,one,a]
      rw [sat,Nat.mul_one] at g
      rw [sat,Nat.one_mul]
      omega
    have bound : tot ys (fun i => pay i v) ≤ t.endpoints v * 3 := by
      rw [endpoints,← sumTimes]
      exact sumLe (fun _ _ => Nat.mul_le_mul_left _ (Nat.sub_le 3 _))
    have a := (t.pairSize (by decide) p).2
    have b := Nat.mul_le_mul_right (2 * (ys.length-6)) (show 2 ≤ t.cost v by omega)
    omega
  have low := sumLo lo
  rw [sumPlus,swap ys (t.pairs l) pay,sumTimes] at low
  have high := sumLe hi
  rw [sumTimes] at high
  exact Nat.le_trans low (Nat.add_le_add_right high _)

/-- The same charge counts once for every pair value, even when it is
also an output on a triple or quadruple. -/
theorem paidLayers (l : List D) (d : l.Nodup) (m : ∀ v, v ∈ xs → v ∈ l) :
    ys.length * 15 + tot (t.pairs l) t.cost ≤ (t.layer 3 l).length * (ys.length - 3) ∧
    ys.length * 24 + t.marks + tot (t.pairs l) t.cost + (t.layer 3 l).length ≤
      (t.layer 4 l).length * (ys.length - 2) := by
  have low := sumLo (fun i hi => (t.markedCounts l d m i hi).1)
  have high := sumLe (fun i hi => (t.markedCounts l d m i hi).2)
  rw [swap ys (t.layer 3 l) (fun i v => one (t.atom i ≤ v))] at low
  rw [sumPlus,sumFixed,swap ys (t.layer 4 l) (fun i v => one (t.atom i ≤ v))] at high
  have first (v) (hv : t.Layer 3 v) : t.support v + t.payment v ≤ ys.length - 3 := by
    by_cases p : t.PairOut v
    · rw [payment,ite_eq_left p]
      have := (t.pairSize (by decide) p).1
      unfold cost
      omega
    rw [payment,ite_eq_right p]
    obtain ⟨u,a,b,rfl,_⟩ := hv
    have := t.cap _ a (by omega)
    unfold support
    omega
  have second (v) (hv : t.Layer 4 v) :
      t.support v + t.payment v + one (t.Layer 3 v) ≤ ys.length - 2 := by
    by_cases h : t.Layer 3 v
    · rw [one,ite_eq_left h]
      have := first v h
      have := t.large
      omega
    have p : ¬ t.PairOut v := fun e => h (t.pairLayer e)
    rw [payment,ite_eq_right p,one,ite_eq_right h]
    obtain ⟨u,a,b,rfl,_⟩ := hv
    have := t.cap _ a (by omega)
    unfold support
    omega
  have pay3 : tot (t.layer 3 l) t.payment = tot (t.pairs l) t.cost :=
    t.paymentSum l _ fun _ => t.pairLayer
  have pay4 : tot (t.layer 4 l) t.payment = tot (t.pairs l) t.cost :=
    t.paymentSum l _ fun _ p => t.liftLayer (t.pairLayer p)
  constructor
  · have h := sumHi (l := t.layer 3 l) fun v hv => first v (selected.mp hv).2
    rw [sumPlus,pay3] at h
    exact Nat.le_trans (Nat.add_le_add_right low _) h
  have extra : (t.layer 3 l).length ≤ tot (t.layer 4 l) (fun v => one (t.Layer 3 v)) := by
    apply hits _ (selectedND d)
    intro v hv
    obtain ⟨hl,p⟩ := selected.mp hv
    exact ⟨selected.mpr ⟨hl,t.liftLayer p⟩,p⟩
  have h := sumHi (l := t.layer 4 l) fun v hv => second v (selected.mp hv).2
  rw [sumPlus,sumPlus,pay4] at h
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right high _) extra) h

end Reduced
end Independent.Spectrum
