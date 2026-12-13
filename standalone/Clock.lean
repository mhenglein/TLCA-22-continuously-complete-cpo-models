import Maximum

/-! A one-sided comparison on a counter and a projected continuation.
Only the finitely many earlier counter states are tested at stage n. -/
namespace Independent.Kit
open Action
universe u
variable {D : Type u} [Pos D] [Action D] {M : Kit D} {a b x y : D}


structure Clock (M : Kit D) where
  d : Nat → D
  e : D
  self (n : Nat) : e ⬝ d n ⬝ d n = M.K
  earlier (i n : Nat) : i < n → e ⬝ d n ⬝ d i = M.L
  w : D
  abstractW : M.G (ap w) = w
  abstractAt (t) : M.G (ap (w ⬝ t)) = w ⬝ t
  pass (n : Nat) (x : D) : w ⬝ d n ⬝ x = x
  block (t : D) : e ⬝ t ⬝ t ≤ M.K → e ⬝ t ⬝ t ≤ M.L →
    ∀ x, M.Small (w ⬝ t ⬝ x)
  loop : D
  step (v : D) (n : Nat) : loop ⬝ v ⬝ d n = v ⬝ d n ⬝ (loop ⬝ v ⬝ d (n+1))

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

/-- On each closed set, project the *result* of the continuation to a.
The two branches coincide on the intersection. -/
theorem limit [Complete D] (ha : M.Small a) (top : ∀ b, M.Small b → b ≤ a) :
    c.loop ⬝ c.w ⬝ c.d 0 ≤ a := by
  classical
  let r (t : D) := M.G (ap (M.S ⬝ (M.K ⬝ a) ⬝ (c.w ⬝ t)))
  have cr : Cont r := M.normal.comp ((row _).comp (row _))
  have value (t x) : r t ⬝ x = a ⬝ (c.w ⬝ t ⬝ x) := by
    unfold r
    rw [M.beta (row _),M.s,M.k]
  have low (t) : r t ≤ c.w ⬝ t := by
    conv => rhs; rw [← c.abstractAt t]
    apply M.gm (row _) (row _)
    intro x
    rw [M.s,M.k]
    exact ha.right _
  let f (n : Nat) (t : D) := if c.Safe n t then r t else c.w ⬝ t
  have cf (n) : Cont (f n) := (c.safeClosed n).branch cr (row _) (fun t _ => low t)
  have mono (i j : Nat) (ij : i ≤ j) (t : D) : f i t ≤ f j t := by
    have down (h : c.Safe j t) : c.Safe i t :=
      ⟨h.1,h.2.1,fun m => h.2.2 ⟨m,Nat.lt_of_lt_of_le m.isLt ij⟩⟩
    unfold f
    split <;> split
    · exact rr
    · exact low _
    · exact (‹¬ c.Safe i t› (down ‹_›)).elim
    · exact rr
  have inc (i j) : ∃ k, (∀ t, f i t ≤ f k t) ∧ (∀ t, f j t ≤ f k t) :=
    ⟨max i j,mono _ _ (Nat.le_max_left ..),mono _ _ (Nat.le_max_right ..)⟩
  have lim (t : D) : Lim (fun i => f i t) (c.w ⬝ t) := by
    refine ⟨fun i => ?_,fun y h => ?_⟩
    · unfold f
      split
      · exact low _
      · exact rr
    · by_cases p : ∀ n, c.Safe n t
      · have v := h 0
        simp only [f,ite_eq_left (p 0)] at v
        refine tr ?_ v
        conv => lhs; rw [← c.abstractAt t]
        apply M.gm (row _) (row _)
        intro x
        rw [M.s,M.k]
        have j := c.allSafe t p x
        exact j.below (top _ j) rr
      · obtain ⟨i,k⟩ := Classical.not_forall.mp p
        simpa only [f,ite_eq_right k] using h i
  obtain ⟨d,l⟩ := M.approx f cf inferInstance inc (row _) lim
  rw [c.abstractW] at l
  apply (((col (c.d 0)).comp (row c.loop)).lim d l).least
  intro i
  let v := M.G (f i)
  have bound (n : Nat) (ni : n ≤ i) (x : D) (hx : n = i ∨ x ≤ a) :
      v ⬝ c.d n ⬝ x ≤ a := by
    rw [show v ⬝ c.d n = f i (c.d n) from M.beta (cf i) _]
    unfold f
    split
    · rw [value]
      exact ha.left _
    · rename_i bad
      rw [c.pass]
      exact hx.resolve_left fun e => bad (e ▸ c.safeAt i)
  have step (k n : Nat) (hn : n + k = i) : c.loop ⬝ v ⬝ c.d n ≤ a := by
    induction k generalizing n with
    | zero =>
      rw [c.step]
      exact bound _ (by omega) _ (.inl hn)
    | succ k ih =>
      rw [c.step]
      exact bound _ (by omega) _ (.inr (ih (n+1) (by omega)))
  exact step i 0 (Nat.zero_add _)

end Clock
end Independent.Kit
