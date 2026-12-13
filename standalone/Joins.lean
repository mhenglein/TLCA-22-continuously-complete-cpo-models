import Separation

/-! A failed join would yield infinitely many strict decreases in two
coordinates, although each coordinate must stabilize. -/
namespace Independent.Kit
open Action
universe u
variable {D : Type u} [Pos D] [Action D] {M : Kit D} {a b x y : D}

variable [Complete D]

/-- There is no need for an infimum of the entire set of small upper bounds.
A failure of leastness produces a compact starting point for descent. -/
theorem leastBound {P : D → Prop} (sm : ∀ a, P a → M.Small a)
    (cl : Lower (fun t => ¬ Bounds P t)) (project : Projects P) :
    ∃ z, M.Small z ∧ Bounds P z ∧ ∀ y, Bounds P y → z ≤ y := by
  classical
  obtain ⟨b,hb,ub⟩ := raiseSmall sm cl project
  obtain ⟨f,cf,above,_,low⟩ := extend sm cl project (fun _ => b)
    (fun _ _ => ub) (fun _ _ _ _ => rfl)
  let U := {z // M.Small z ∧ Bounds P z}
  let meet (v : U) {t} (ht : Bounds P t) : U :=
    ⟨v.val ⬝ t,v.property.1.act t,fun a ha => (sm a ha).below (v.property.2 a ha) (ht a ha)⟩
  apply Classical.byContradiction
  intro none
  have fails (v : U) : ∃ t, Bounds P t ∧ ¬ v.val ≤ t := by
    apply Classical.byContradiction
    intro n
    exact none ⟨v.val,v.property.1,v.property.2,fun y hy =>
      Classical.byContradiction fun h => n ⟨y,hy,h⟩⟩
  have up : Bounds P (M.G f) := fun a ha => (sm a ha).code cf (above a ha)
  let r := meet ⟨b,hb,ub⟩ up
  obtain ⟨t,ht,miss⟩ := fails r
  obtain ⟨k,hk,ck,kr,out⟩ := separate r.property.1 miss
  have bk : Bounds P k := by
    apply Classical.byContradiction
    intro n
    have l := hk.below (tr kr (hb.right (M.G f))) (rr : k ≤ k)
    rw [M.beta cf] at l
    exact out (tr l (low k n t ht))
  have next (v : U) : ∃ w : U, w.val ≤ v.val ∧ ¬ v.val ≤ w.val := by
    obtain ⟨y,hy,ne⟩ := fails v
    exact ⟨meet v hy,v.property.1.left y,fun e => ne (tr e (v.property.1.right _))⟩
  let seq : Nat → U := Nat.rec ⟨k,hk,bk⟩ (fun _ v => (next v).choose)
  have step (n) : (seq (n+1)).val ≤ (seq n).val ∧ ¬ (seq n).val ≤ (seq (n+1)).val :=
    (next (seq n)).choose_spec
  have dec (i j : Nat) (h : i ≤ j) : (seq j).val ≤ (seq i).val := by
    induction h with
    | refl => exact rr
    | @step n _ ih => exact tr (step n).1 ih
  obtain ⟨n,h⟩ := stops (fun i => (seq i).val) (fun i => (seq i).property.1) ck dec
  exact (step n).2 (h _ (Nat.le_succ _))

structure Join (p q z : D) : Prop where
  fst : p ≤ z
  snd : q ≤ z
  least (t : D) : p ≤ t → q ≤ t → z ≤ t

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
  suffices ∃ z, M.Small z ∧ Bounds P z ∧ ∀ y, Bounds P y → z ≤ y by
    obtain ⟨z,h,k,g⟩ := this
    exact ⟨z,h,((iffB z).mp k).1,((iffB z).mp k).2,
      fun y l r => g y ((iffB y).mpr ⟨l,r⟩)⟩
  apply leastBound sm cl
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
