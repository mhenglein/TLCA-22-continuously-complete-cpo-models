import Core

/-! A one-sided comparison on a counter and a projected continuation.
Only the finitely many earlier counter states are tested at stage n. -/
namespace Independent.Core
open Action
universe u
variable {D : Type u} [Pos D] [Action D] {M : Core D} {a b x y : D}


structure Clock (M : Core D) where
  d : Nat → D
  e : D
  self (n : Nat) : e ⬝ d n ⬝ d n = M.K
  earlier (i n : Nat) : i < n → e ⬝ d n ⬝ d i = M.L
  w : D
  abstractW : M.N w = w
  abstractAt (t) : M.N (w ⬝ t) = w ⬝ t
  pass (n : Nat) (x : D) : w ⬝ d n ⬝ x = x
  block (t : D) : e ⬝ t ⬝ t ≤ M.K → e ⬝ t ⬝ t ≤ M.L →
    ∀ x, M.Small (w ⬝ t ⬝ x)
  loop : D
  step (v : D) (n : Nat) : loop ⬝ v ⬝ d n = v ⬝ d n ⬝ (loop ⬝ v ⬝ d (n+1))

/-- Only the first alternative needs any supremum existence assumption. -/
def Limits (M : Core D) := (∀ s : Nat → D, (∀ i j, i ≤ j → s i ≤ s j) → ∃ y, Lim s y) ∨
  ∀ x, M.N x ≤ x

theorem limitsOfComplete (M : Core D) [Complete D] : M.Limits := by
  refine .inl fun s h => sup (s := s) ⟨inferInstance,fun i j => ?_⟩
  exact ⟨max i j,h _ _ (Nat.le_max_left ..),h _ _ (Nat.le_max_right ..)⟩

/-- For an increasing sequence of normalized codes, it suffices to
identify the pointwise supremum with the row of a normalized point. -/
theorem rowLimit (o : M.Ordered) (l : M.Limits) (v : Nat → D) (w : D)
    (nv : ∀ i, M.N (v i) = v i) (nw : M.N w = w)
    (inc : ∀ i j, i ≤ j → ∀ t, v i ⬝ t ≤ v j ⬝ t)
    (lim : ∀ t, Lim (fun i => v i ⬝ t) (w ⬝ t)) :
    Dir v ∧ Lim v w := by
  have mono (i j) (h : i ≤ j) : v i ≤ v j := by
    simpa only [nv] using o (inc i j h)
  have d : Dir v := ⟨inferInstance,fun i j =>
    ⟨max i j,mono _ _ (Nat.le_max_left ..),mono _ _ (Nat.le_max_right ..)⟩⟩
  refine ⟨d,fun i => ?_,fun y hy => ?_⟩
  · simpa only [nv,nw] using o (x := v i) (y := w) (fun t => (lim t).up i)
  · have cmp (z) (hz : ∀ i, v i ≤ z) : w ≤ M.N z := by
      rw [← nw]
      exact o fun t => (lim t).least _ fun i => am (hz i) rr
    rcases l with l|l
    · obtain ⟨z,h⟩ := l v mono
      apply tr (cmp z h.up)
      apply ((row (M.S ⬝ (M.K ⬝ M.ident))).lim d h).least
      intro i
      change M.N (v i) ≤ y
      rw [nv]
      exact hy i
    · exact tr (cmp y hy) (l _)

namespace Clock
variable (c : M.Clock)

/-- A closed invariant of every counter state. At the intersection it
transfers the tests against all earlier states to the diagonal. -/
def Safe (n : Nat) (t : D) :=
  c.e ⬝ t ⬝ t ≤ M.K ∧
  (∀ u : {u : D // ∀ i, c.e ⬝ u ⬝ c.d i ≤ M.L}, c.e ⬝ u.val ⬝ t ≤ M.L) ∧
  ∀ i : Fin n, c.e ⬝ t ⬝ c.d i ≤ M.L

theorem safeClosed (n) : Lower (c.Safe n) :=
  ((below M.K).pre ((row c.e).ap cid)).both
    ((lowerAll fun u : {u : D // ∀ i, c.e ⬝ u ⬝ c.d i ≤ M.L} =>
      (below M.L).pre (row (c.e ⬝ u.val))).both
    (lowerAll fun i : Fin n => (below M.L).pre ((col (c.d i)).comp (row c.e))))

theorem safeAt (n) : c.Safe n (c.d n) := by
  refine ⟨by rw [c.self]; exact rr,fun u => u.property n,fun i => ?_⟩
  rw [c.earlier _ _ i.isLt]
  exact rr

theorem allSafe (t) (h : ∀ n, c.Safe n t) (x) : M.Small (c.w ⬝ t ⬝ x) :=
  c.block t (h 0).1 ((h 0).2.1 ⟨t,fun i => (h (i+1)).2.2 ⟨i,Nat.lt_succ_self i⟩⟩) x

open Classical in
/-- Only these countably many two-valued maps are requested. -/
def Cuts (a : D) := ∀ n, ∃ h : D, ∀ t,
  h ⬝ t = if c.Safe n t then a else M.ident

/-- At a stage, compose the chosen action after the continuation, then
normalize the inner and outer rows. All this is expressible with S and K. -/
def stage (h : D) :=
  M.N (M.comp (M.S ⬝ (M.K ⬝ M.ident)) (M.S ⬝ M.comp M.S (M.comp M.K h) ⬝ c.w))

theorem stage_app (h t x) :
    c.stage h ⬝ t ⬝ x = h ⬝ t ⬝ (c.w ⬝ t ⬝ x) := by
  simp only [stage,M.n_app,comp,M.s,M.k,M.ident_app]

theorem limit (o : M.Ordered) (l : M.Limits) (ha : M.Small a)
    (top : ∀ b, M.Small b → b ≤ a) (cuts : c.Cuts a) :
    c.loop ⬝ c.w ⬝ c.d 0 ≤ a := by
  classical
  let h (i) := (cuts i).choose
  let v (i) := c.stage (h i)
  have val (i t x) : v i ⬝ t ⬝ x =
      if c.Safe i t then a ⬝ (c.w ⬝ t ⬝ x) else c.w ⬝ t ⬝ x := by
    unfold v h
    rw [c.stage_app,(cuts i).choose_spec]
    split
    · rfl
    · exact M.ident_app _
  have nn (y) : M.N (M.N y) = M.N y :=
    Pos.anti (o fun x => by rw [M.n_app]; exact rr) (o fun x => by rw [M.n_app]; exact rr)
  have nv (i) : M.N (v i) = v i := nn _
  have nt (i t) : M.N (v i ⬝ t) = v i ⬝ t := by
    unfold v stage
    rw [M.n_app,M.comp_app]
    exact nn _
  have mono (i j : Nat) (ij : i ≤ j) (t : D) : v i ⬝ t ≤ v j ⬝ t := by
    have down (p : c.Safe j t) : c.Safe i t :=
      ⟨p.1,p.2.1,fun m => p.2.2 ⟨m,Nat.lt_of_lt_of_le m.isLt ij⟩⟩
    suffices M.N (v i ⬝ t) ≤ M.N (v j ⬝ t) by simpa only [nt] using this
    apply o
    intro x
    rw [val,val]
    split <;> split
    · exact rr
    · exact ha.right _
    · exact (‹¬ c.Safe i t› (down ‹_›)).elim
    · exact rr
  have lim (t : D) : Lim (fun i => v i ⬝ t) (c.w ⬝ t) := by
    refine ⟨fun i => ?_,fun y hy => ?_⟩
    · suffices M.N (v i ⬝ t) ≤ M.N (c.w ⬝ t) by simpa only [nt,c.abstractAt] using this
      apply o
      intro x
      rw [val]
      split
      · exact ha.right _
      · exact rr
    · obtain ⟨i,hi⟩ : ∃ i, ∀ x, c.w ⬝ t ⬝ x ≤ v i ⬝ t ⬝ x := by
        by_cases p : ∀ n, c.Safe n t
        · refine ⟨0,fun x => ?_⟩
          rw [val,ite_eq_left (p 0)]
          have j := c.allSafe t p x
          exact j.below (top _ j) rr
        · obtain ⟨i,k⟩ := Classical.not_forall.mp p
          exact ⟨i,fun x => by rw [val,ite_eq_right k]; exact rr⟩
      apply tr _ (hy i)
      simpa only [nt,c.abstractAt] using o hi
  obtain ⟨d,s⟩ := rowLimit o l v c.w nv c.abstractW mono lim
  apply (((col (c.d 0)).comp (row c.loop)).lim d s).least
  intro i
  have bound (n : Nat) (x : D) (hx : n = i ∨ x ≤ a) : v i ⬝ c.d n ⬝ x ≤ a := by
    rw [val]
    split
    · exact ha.left _
    · rename_i bad
      rw [c.pass]
      exact hx.resolve_left fun e => bad (e ▸ c.safeAt i)
  have step (k n : Nat) (hn : n + k = i) : c.loop ⬝ v i ⬝ c.d n ≤ a := by
    induction k generalizing n with
    | zero => rw [c.step]; exact bound _ _ (.inl hn)
    | succ k ih =>
      rw [c.step]
      exact bound _ _ (.inr (ih (n+1) (by omega)))
  exact step i 0 (Nat.zero_add _)

end Clock
end Independent.Core
