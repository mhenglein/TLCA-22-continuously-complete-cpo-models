import LayerLocal

/-! A value may occur in more than one layer. Each occurrence in a
smaller layer lowers the upper bound on the size of its support. -/
namespace Independent.Spectrum.Reduced
open FiniteRange
universe u
variable {A D : Type u} [Pos D] {xs : List D} {ys : List A} (t : Reduced 6 xs ys)

theorem layerDisjoint {v} (e : t.Layer 4 v) : v ∈ xs ∧ v ∉ t.outside := by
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

theorem pairLayer {v} (p : t.PairOut v) : t.Layer 3 v := by
  obtain ⟨i,hi,j,hj,ne,rfl⟩ := p
  exact ⟨[i,j],by simp [hi,hj],by simp,rfl,i,by simp,j,by simp,ne⟩

theorem liftLayer {v} (p : t.Layer 3 v) : t.Layer 4 v := by
  obtain ⟨u,a,b,h,e⟩ := p
  exact ⟨u,a,by omega,h,e⟩

/-- Count labels against supports. In each larger layer a pair value
costs one unit. In the largest layer all the values from the preceding
layer cost a further unit, including those same pair values. -/
theorem layerCounts (l : List D) (d : l.Nodup) (m : ∀ v, v ∈ xs → v ∈ l) :
    ys.length * 14 + (t.pairs l).length ≤ (t.layer 3 l).length * (ys.length - 3) ∧
    ys.length * 23 + (t.pairs l).length + (t.layer 3 l).length ≤
      (t.layer 4 l).length * (ys.length - 2) := by
  have at3 := sumLo (fun i hi => (t.localCounts l d m i hi).1)
  have at4 := sumLo (fun i hi => (t.localCounts l d m i hi).2)
  rw [swap ys (t.layer 3 l) (fun i v => one (t.atom i ≤ v))] at at3
  rw [swap ys (t.layer 4 l) (fun i v => one (t.atom i ≤ v))] at at4
  have pairHits (k) (inc : ∀ v, t.PairOut v → t.Layer k v) :
      (t.pairs l).length ≤ tot (t.layer k l) (fun v => one (t.PairOut v)) := by
    apply hits _ (selectedND d)
    intro v hv
    obtain ⟨hl,p⟩ := selected.mp hv
    exact ⟨selected.mpr ⟨hl,inc _ p⟩,p⟩
  have cost (v) (hv : t.Layer 3 v) :
      tot ys (fun i => one (t.atom i ≤ v)) + one (t.PairOut v) ≤ ys.length - 3 := by
    by_cases h : t.PairOut v
    · rw [one,ite_eq_left h]
      obtain ⟨i,hi,j,hj,_,rfl⟩ := h
      have k := t.cap [i,j] (by simp [hi,hj]) (by simp)
      simp only [List.length_cons,List.length_nil] at k
      omega
    rw [one,ite_eq_right h]
    obtain ⟨u,a,len,rfl,_⟩ := hv
    have k := t.cap u a (by omega)
    omega
  constructor
  · have b := Nat.add_le_add at3 (pairHits 3 (fun _ => t.pairLayer))
    rw [← sumPlus] at b
    exact Nat.le_trans b (sumHi fun v hv => cost v (selected.mp hv).2)
  have extra : (t.layer 3 l).length ≤ tot (t.layer 4 l) (fun v => one (t.Layer 3 v)) := by
    apply hits _ (selectedND d)
    intro v hv
    obtain ⟨hl,p⟩ := selected.mp hv
    exact ⟨selected.mpr ⟨hl,t.liftLayer p⟩,p⟩
  have b := Nat.add_le_add
    (Nat.add_le_add at4 (pairHits 4 (fun _ p => t.liftLayer (t.pairLayer p)))) extra
  rw [← sumPlus (t.layer 4 l) (fun v => tot ys (fun i => one (t.atom i ≤ v)))
    (fun v => one (t.PairOut v)),← sumPlus] at b
  apply Nat.le_trans b
  apply sumHi
  intro v hv
  by_cases h : t.Layer 3 v
  · have bound := cost v h
    have big := t.large
    rw [show one (t.Layer 3 v) = 1 by simp [one,h]]
    omega
  have np : ¬ t.PairOut v := fun e => h (t.pairLayer e)
  rw [show one (t.Layer 3 v) = 0 by simp [one,h],
    show one (t.PairOut v) = 0 by simp [one,np]]
  obtain ⟨u,a,len,rfl,_⟩ := (selected.mp hv).2
  have k := t.cap u a (by omega)
  omega

end Independent.Spectrum.Reduced
