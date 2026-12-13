import Tests

/-! A failed join would yield infinitely many strict decreases in two
coordinates, although each coordinate must stabilize. -/
namespace Independent.Kit
open Action
universe u
variable {D : Type u} [Pos D] [Action D] {M : Kit D} {a b x y : D}

variable [Complete D]

structure Bad (M : Kit D) where
  p : D
  q : D
  hp : M.Small p
  hq : M.Small q
  cp : Compact p
  cq : Compact q
  bad : ¬ ∃ z, M.Small z ∧ Join p q z

theorem Bad.smaller (w : M.Bad) :
    ∃ v : M.Bad, v.p ≤ w.p ∧ v.q ≤ w.q ∧ ¬ (w.p ≤ v.p ∧ w.q ≤ v.q) := by
  classical
  apply Classical.byContradiction
  intro n
  let P (t : D) := t = w.p ∨ t = w.q
  have iffB (t) : Bounds P t ↔ w.p ≤ t ∧ w.q ≤ t := by
    refine ⟨fun h => ⟨h _ (.inl rfl),h _ (.inr rfl)⟩,?_⟩
    rintro ⟨j,k⟩ _ (rfl|rfl)
    · exact j
    · exact k
  have sm (t) (h : P t) : M.Small t := by
    rcases h with rfl|rfl
    · exact w.hp
    · exact w.hq
  have cl : Lower (fun t => ¬ Bounds P t) := by
    have eq : (fun t => ¬ Bounds P t) = (fun t => ¬ w.p ≤ t ∨ ¬ w.q ≤ t) := by
      funext t
      rw [iffB]
      exact propext ⟨fun h => (if u : w.p ≤ t then .inr fun v => h ⟨u,v⟩ else .inl u),fun h k => h.elim (· k.1) (· k.2)⟩
    rw [eq]
    exact (avoids w.cp).either (avoids w.cq)
  apply w.bad
  suffices ∃ z, M.Small z ∧ Bounds P z by
    obtain ⟨z,h,k⟩ := this
    exact bounded w.hp w.hq h ((iffB z).mp k).1 ((iffB z).mp k).2
  apply raiseSmall sm cl
  intro t h
  have ex : ∃ z, M.Small z ∧ Join (w.p ⬝ t) (w.q ⬝ t) z := by
    apply Classical.byContradiction
    intro bad
    have u := w.hp.left t
    have v := w.hq.left t
    let r : M.Bad := ⟨_,_,w.hp.act t,w.hq.act t,hereditary w.hp w.cp (w.hp.act t) u,
      hereditary w.hq w.cq (w.hq.act t) v,bad⟩
    exact n ⟨r,u,v,fun k => h ((iffB t).mpr
      ⟨tr k.1 (w.hp.right _),tr k.2 (w.hq.right _)⟩)⟩
  obtain ⟨z,_,j⟩ := ex
  refine ⟨z,?_,fun b k => j.least b (k _ (.inl rfl)) (k _ (.inr rfl))⟩
  rintro _ (rfl|rfl)
  · exact j.fst
  · exact j.snd

theorem joins (ha : M.Small a) (hb : M.Small b) (ca : Compact a) (cb : Compact b) :
    ∃ z, M.Small z ∧ Join a b z := by
  apply Classical.byContradiction
  intro bad
  let first : M.Bad := ⟨a,b,ha,hb,ca,cb,bad⟩
  let seq : Nat → M.Bad := Nat.rec first (fun _ w => w.smaller.choose)
  have step (i) : (seq (i+1)).p ≤ (seq i).p ∧ (seq (i+1)).q ≤ (seq i).q ∧
      ¬ ((seq i).p ≤ (seq (i+1)).p ∧ (seq i).q ≤ (seq (i+1)).q) :=
    (seq i).smaller.choose_spec
  have dec (i j : Nat) (h : i ≤ j) : (seq j).p ≤ (seq i).p ∧ (seq j).q ≤ (seq i).q := by
    induction h with
    | refl => exact ⟨rr,rr⟩
    | @step k _ ih => exact ⟨tr (step k).1 ih.1,tr (step k).2.1 ih.2⟩
  obtain ⟨i,hi⟩ := stops (fun n => (seq n).p) (fun n => (seq n).hp) (seq 0).cp
    (fun i j h => (dec i j h).1)
  obtain ⟨j,hj⟩ := stops (fun n => (seq n).q) (fun n => (seq n).hq) (seq 0).cq
    (fun i j h => (dec i j h).2)
  let k := max i j
  exact (step k).2.2 ⟨tr (dec i k (Nat.le_max_left ..)).1
    (hi _ (Nat.le.step (Nat.le_max_left ..))),tr (dec j k (Nat.le_max_right ..)).2
    (hj _ (Nat.le.step (Nat.le_max_right ..)))⟩

omit [Complete D] [Action D] in
theorem Join.compact (j : Join a b x) (ca : Compact a) (cb : Compact b) : Compact x := by
  intro ι s y d l h
  obtain ⟨i,hi⟩ := ca s d l (tr j.fst h)
  obtain ⟨k,hk⟩ := cb s d l (tr j.snd h)
  obtain ⟨r,v,w⟩ := d.2 i k
  exact ⟨r,j.least _ (tr hi v) (tr hk w)⟩

end Independent.Kit
