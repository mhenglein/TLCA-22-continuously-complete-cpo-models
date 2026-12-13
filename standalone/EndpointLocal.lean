import EndpointFive

/-! An endpoint of a maximal pair has a five-label restriction. We do
not need to identify entries with equal support. A bound on the five
new atoms would already cover every old label in the original order. -/
namespace Independent.Spectrum.Reduced
open FiniteRange
universe u
variable {A D : Type u} [Pos D] {xs : List D} {ys : List A}
variable (t : Reduced 6 xs ys)

def Mark (i : A) := ∃ w, t.PairAt w i ∧ t.cost w = 1

theorem chooseAbove (i) (hi : i ∈ ys) :
    ∃ (zs : List A) (u : Reduced 5 xs zs), (∀ j, j ∈ zs → j ∈ ys ∧ i ≠ j) ∧
      (∀ j, u.atom j = t.val [i,j]) ∧ (∀ v, u.val v = t.val (i :: v)) ∧
      (t.Mark i → zs.length = 5) := by
  by_cases h : t.Mark i
  case neg =>
    obtain ⟨zs,u,a,b,c⟩ := t.above i hi
    exact ⟨zs,u,a,b,c,fun e => (h e).elim⟩
  obtain ⟨w,⟨j,hj,ne,eq⟩,sat⟩ := h
  let vs := j :: t.holes w
  have len : vs.length = 5 := by
    have := t.holeCount w
    unfold cost at sat
    rw [show vs = j :: t.holes w from rfl,List.length_cons]
    omega
  have jn : j ∉ t.holes w := fun e => (selected.mp e).2
    (eq ▸ t.up [i,j] (by simp [hi,hj]) (by simp) j (by simp))
  have inn : i ∉ t.holes w := fun e => (selected.mp e).2
    (eq ▸ t.up [i,j] (by simp [hi,hj]) (by simp) i (by simp))
  have nd : vs.Nodup := List.nodup_cons.mpr ⟨jn,selectedND t.nd⟩
  have keep (x) (hx : x ∈ vs) : x ∈ ys ∧ i ≠ x := by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hj,ne⟩
    exact ⟨(selected.mp hx).1,fun p => inn (p.symm ▸ hx)⟩
  have add (u : List A) (a : u ⊆ vs) : i :: u ⊆ ys :=
    List.cons_subset.mpr ⟨hi,fun x hx => (keep x (a hx)).1⟩
  have no (v) (m : v ∈ xs) (all : ∀ k, k ∈ vs → t.val [i,k] ≤ v) : False := by
    apply t.no v m
    intro x hx
    by_cases e : t.atom x ≤ w
    · exact tr e (by rw [← eq]; exact all j (by simp [vs]))
    have sub : [i,x] ⊆ ys := by simp [hi,hx]
    exact tr (t.up _ sub (by simp) x (by simp))
      (all x (List.mem_cons_of_mem _ (selected.mpr ⟨hx,e⟩)))
  let tab : Table 5 xs vs := {
    atom := fun x => t.val [i,x]
    val := fun u => t.val (i :: u)
    row := fun u a b => t.row _ (add _ a) (by simp; omega)
    up := fun u a b x hx => t.inc _ _ (by simp [hx]) (add _ a) (by simp; omega) (by simp)
    inc := fun u v e a b c => t.inc _ _ (List.cons_subset.mpr ⟨by simp,fun _ h =>
      List.mem_cons_of_mem i (e h)⟩) (add _ a) (by simp; omega) (by simp; omega)
    mem := fun x hx => t.row _ (add [x] (by simp [hx])) (by simp)
    single := fun _ _ => rr
    no := no }
  obtain ⟨zs,u,a,b,c⟩ := reduceSub tab nd
  refine ⟨zs,u,fun j hj => keep j (a hj),congrFun b,congrFun c,fun _ => ?_⟩
  have lower := u.large
  have upper := count u.nd (ys := vs) (fun _ m => a m)
  omega

theorem markedCounts (l : List D) (d : l.Nodup) (m : ∀ v, v ∈ xs → v ∈ l)
    (i) (hi : i ∈ ys) :
    15 ≤ tot (t.layer 3 l) (fun v => one (t.atom i ≤ v)) ∧
    24 + one (t.Mark i) ≤ tot (t.layer 4 l) (fun v => one (t.atom i ≤ v)) := by
  obtain ⟨zs,u,a,b,c,e⟩ := t.chooseAbove i hi
  obtain ⟨p,q,k⟩ := u.fiveCounts l d m
  have high : 24 + one (t.Mark i) ≤ zs.length + (u.interior l).length := by
    by_cases h : t.Mark i
    · rw [one,ite_eq_left h]; exact k (e h)
    rw [one,ite_eq_right h]; exact q
  have single := (List.nodup_append.mp (List.nodup_cons.mp (u.edges (by decide)).1).2).1
  have combine (p : D → Prop) (k : Nat) (two : 2 ≤ k) (four : k ≤ 4)
      (ins : ∀ v, p v → u.Inside v)
      (len : ∀ v, p v → ∃ w : List A, w ⊆ zs ∧ w.length < k ∧ u.val w = v ∧ ∃ j, j ∈ w) :
      zs.length + (select l p).length ≤ tot (t.layer k l) (fun v => one (t.atom i ≤ v)) := by
    have dis (v) (hv : v ∈ zs.map u.atom) (w) (hw : w ∈ select l p) : v ≠ w := by
      rintro rfl
      exact (u.disjoint (ins _ (selected.mp hw).2)).2
        (List.mem_cons_of_mem _ (List.mem_append_left _ hv))
    have nd := List.nodup_append.mpr ⟨single,selectedND (p := p) d,dis⟩
    rw [← List.length_map (f := u.atom),← List.length_append]
    apply hits _ nd
    intro v hv
    have e : ∃ w : List A, w ⊆ zs ∧ w.length < k ∧ u.val w = v ∧ ∃ j, j ∈ w := by
      rcases List.mem_append.mp hv with ha | ha
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
        exact ⟨[j],by simp [hj],by simp; omega,(c [j]).trans (b j).symm,j,by simp⟩
      exact len v (selected.mp ha).2
    obtain ⟨w,s,n,rfl,j,hj⟩ := e
    rw [c]
    have incl : i :: w ⊆ ys :=
      List.cons_subset.mpr ⟨hi,fun z hz => (a z (s hz)).1⟩
    have short : (i :: w).length < 6 := by simp; omega
    refine ⟨selected.mpr ⟨m _ (t.row _ incl short),i :: w,incl,by simp; omega,rfl,
      i,by simp,j,by simp [hj],(a j (s hj)).2⟩, t.up _ incl short _ (by simp)⟩
  refine ⟨Nat.le_trans p (combine u.PairOut 3 (by decide) (by decide) (fun _ => u.pairInside) ?_),
    Nat.le_trans high (combine u.Inside 4 (by decide) (by decide) (fun _ e => e) ?_)⟩
  · rintro _ ⟨j,hj,z,hz,_,rfl⟩
    exact ⟨[j,z],by simp [hj,hz],by simp,rfl,j,by simp⟩
  · rintro _ ⟨w,s,n,rfl,j,hj,_⟩
    exact ⟨w,s,by omega,rfl,j,hj⟩

end Independent.Spectrum.Reduced
