import Graph

/-! Two explicit obstructions. One has minimum possible range size.
The other is an order automorphism and is its own inverse. -/
namespace Independent.Web
open Token Label

def singleton (l : Label) : Point where
  has t := t = atom l
  ok := by
    rintro i j rfl rfl
    rw [Co]

theorem atomHit (l : Label) : (singleton l).has (atom l) := rfl

theorem different {l k : Label} (h : l ≠ k) : singleton l ≠ singleton k := by
  intro e
  have v := atomHit l
  rw [e] at v
  exact h (atom.inj v)

/-- No application row can send A to A and B to C. -/
theorem forbidden {f : Point → Point} (a : (f (singleton A)).has (atom A))
    (b : (f (singleton B)).has (atom C)) : ¬ Realized f := by
  have r : Rel (singleton A) (singleton B) := by
    intro i j hi hj
    change i = atom A at hi
    change j = atom B at hj
    subst i j
    simp [R]
  intro e
  have h := (criterion f).mp e |>.2 r a b
  simp [R] at h

/-- Swap only the two bare labels. Rule trees stay fixed, including their leaves. -/
def swap : Label → Label
  | A => A
  | B => C
  | C => B

def perm : Token → Token
  | atom l => atom (swap l)
  | rule u t => rule u t

theorem permPerm (t) : perm (perm t) = t := by
  cases t with
  | atom l => cases l <;> rfl
  | rule => rfl

theorem permCo {i j} (h : Co (perm i) (perm j)) : Co i j := by
  cases i with
  | atom l =>
    cases j with
    | atom k =>
      rw [Co]
      simp only [perm,Co] at h
      cases l <;> cases k <;> simp_all [swap]
    | rule => simp only [Co]
  | rule =>
    cases j with
    | atom => simp only [Co]
    | rule => exact h

def flip (x : Point) : Point :=
  ⟨fun t => x.has (perm t),fun _ _ r s => permCo (x.ok r s)⟩

theorem flipTwice (x) : flip (flip x) = x := by
  have iff (t) : (flip (flip x)).has t ↔ x.has t := by
    change x.has (perm (perm t)) ↔ _
    rw [permPerm]
  exact Pos.anti (fun _ => (iff _).mp) (fun _ => (iff _).mpr)

theorem flipCont : Cont flip := by
  refine ⟨fun _ _ h _ k => h k,?_⟩
  intro ι s x d l y hy t h
  obtain ⟨i,k⟩ := occurs d l (t := perm t) h
  exact hy i k

theorem automorphism :
    Cont flip ∧ (∀ x, flip (flip x) = x) ∧ ¬ Realized flip :=
  ⟨flipCont,flipTwice,forbidden (atomHit A) (atomHit B)⟩

def retain (x : Point) : Point :=
  ⟨fun t => x.has t ∧ (t = atom A ∨ t = atom C),fun _ _ r s => x.ok r.1 s.1⟩

theorem retainCont : Cont retain := by
  refine ⟨fun _ _ h _ k => ⟨h k.1,k.2⟩,?_⟩
  intro ι s x d l y hy t h
  obtain ⟨i,k⟩ := occurs d l h.1
  exact hy i ⟨k,h.2⟩

def three (x) := retain (flip x)

theorem missing : Cont three ∧ ¬ Realized three :=
  ⟨retainCont.comp flipCont,forbidden ⟨rfl,.inl rfl⟩ ⟨rfl,.inr rfl⟩⟩

theorem threeRange (x) :
    three x = bottom ∨ three x = singleton A ∨ three x = singleton C := by
  by_cases h : ∃ t, (three x).has t
  · obtain ⟨t,k⟩ := h
    have one {l} (q : (three x).has (atom l)) : three x = singleton l := by
      apply Pos.anti
      · intro i hi
        have e := (three x).ok hi q
        rcases hi.2 with rfl|rfl <;> rw [Co] at e <;> exact congrArg atom e
      · intro i hi
        change i = atom l at hi
        exact hi.symm ▸ q
    rcases k.2 with rfl|rfl
    · exact .inr (.inl (one k))
    · exact .inr (.inr (one k))
  · exact .inl (Pos.anti (fun t k => (h ⟨t,k⟩).elim) (least _))

def AtMostTwo (f : Point → Point) := ∃ p q, ∀ x, f x = p ∨ f x = q

/-- The value at the empty input is least in the range. With only one
other possible value, any two outputs have a common upper bound. -/
theorem twoValues {f : Point → Point} (c : Cont f) (h : AtMostTwo f) : Realized f := by
  obtain ⟨p,q,k⟩ := h
  have range : ∃ z, ∀ x, f x = f bottom ∨ f x = z := by
    rcases k bottom with e|e
    · exact ⟨q,fun x => by rw [e]; exact k x⟩
    · exact ⟨p,fun x => by rw [e]; exact (k x).symm⟩
  obtain ⟨z,r⟩ := range
  apply (criterion f).mpr
  refine ⟨c,fun x y _ => ?_⟩
  rcases r x with e|e
  · rw [e]
    exact related (c.mono (least y)) rr
  rcases r y with g|g
  · rw [g]
    exact related rr (c.mono (least x))
  · rw [e,g]
    exact same z

theorem minimum :
    (∀ f, Cont f → AtMostTwo f → Realized f) ∧
    Cont three ∧ ¬ Realized three ∧ ¬ AtMostTwo three ∧
    ∀ x, three x = bottom ∨ three x = singleton A ∨ three x = singleton C :=
  ⟨fun _ => twoValues,missing.1,missing.2,fun h => missing.2 (twoValues missing.1 h),threeRange⟩

/-- Extensionality fails. Neither of these distinct points contains a rule. -/
theorem duplicate : bottom ≠ singleton A ∧ ∀ x, bottom ⬝ x = singleton A ⬝ x := by
  constructor
  · intro e
    have k := atomHit A
    rw [← e] at k
    exact k
  · intro x
    apply Pos.anti
    · rintro t ⟨u,k,_⟩
      cases k
    · rintro t ⟨u,k,_⟩
      cases k

/-- All the hypotheses of collapseOfMeet on a pointed dcpo, with a
concrete continuous map for which no representative exists. -/
theorem separation :
    Complete Point ∧ (∀ x, bottom ≤ x) ∧ singleton A ≠ singleton B ∧
    Binary Point ∧ (∀ ρ, (interp.core ρ).Ordered ∧ (interp.core ρ).Limits ∧
      interp.SelectorMeet ρ) ∧
    Cont three ∧ (¬ ∃ r : Point, ∀ x, r ⬝ x = three x) ∧
    ¬ (∀ f : Point → Point, Cont f → ∃ r : Point, ∀ x, r ⬝ x = f x) :=
  ⟨inferInstance,least,different (by intro e; cases e),binary,
    fun ρ => ⟨ordered ρ,(interp.core ρ).limitsOfComplete,selectorMeet ρ⟩,
    missing.1,missing.2,fun h => missing.2 (h three missing.1)⟩

/-- The three rows of the worked example, by token membership alone. -/
theorem values : three bottom = bottom ∧
    three (singleton A) = singleton A ∧ three (singleton B) = singleton C := by
  refine ⟨Pos.anti (fun _ h => h.1) (least _),?_,?_⟩
  · apply Pos.anti
    · intro t h
      rcases h.2 with rfl|rfl
      · rfl
      · have e : atom B = atom A := h.1
        cases e
    · rintro t rfl
      exact ⟨rfl,.inl rfl⟩
  · apply Pos.anti
    · intro t h
      rcases h.2 with rfl|rfl
      · have e : atom A = atom B := h.1
        cases e
      · rfl
    · rintro t rfl
      exact ⟨rfl,.inr rfl⟩

/-- Two closed terms have distinct denotations at every assignment. -/
theorem selectors (ρ : Env) : interp.val Tm.K ρ ≠ interp.val Tm.L ρ := by
  intro e
  have eq := congrArg (fun p => p ⬝ singleton A ⬝ singleton B) e
  change (interp.core ρ).K ⬝ singleton A ⬝ singleton B =
    (interp.core ρ).L ⬝ singleton A ⬝ singleton B at eq
  rw [Core.k,Core.l] at eq
  exact different (by intro e; cases e) eq

/-- For a directed family of pairs take a common stage for the rule
and its finite demand. The two coordinate suprema may vary together. -/
theorem joint {ι : Type} {p x : ι → Point} {a b : Point}
    (ne : Nonempty ι)
    (d : ∀ i j, ∃ k, p i ≤ p k ∧ x i ≤ x k ∧ p j ≤ p k ∧ x j ≤ x k)
    (l : Lim p a) (m : Lim x b) : Lim (fun i => p i ⬝ x i) (a ⬝ b) := by
  have dp : Dir p := ⟨ne,fun i j => by
    obtain ⟨k,h,_,g,_⟩ := d i j
    exact ⟨k,h,g⟩⟩
  have dx : Dir x := ⟨ne,fun i j => by
    obtain ⟨k,_,h,_,g⟩ := d i j
    exact ⟨k,h,g⟩⟩
  refine ⟨fun i => am (l.up i) (m.up i),?_⟩
  rintro y hy t ⟨u,r,h⟩
  obtain ⟨i,ri⟩ := occurs dp l r
  obtain ⟨j,hj⟩ := collect dx m h
  obtain ⟨k,ip,_,_,jx⟩ := d i j
  exact hy k ⟨u,ip ri,fun t ht => jx (hj t ht)⟩

end Independent.Web
