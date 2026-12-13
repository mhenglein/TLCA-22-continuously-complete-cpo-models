import Std

/-! A choice that is stable under restriction. The proof builds stages by
adjoining one unused point and taking unions. No ordinal library is needed. -/
namespace Independent.Priority
universe u
variable {D : Type u}
def Sub (a b : D → Prop) := ∀ ⦃x⦄, a x → b x
variable [nonemptyD : Nonempty D]

open Classical in
noncomputable def pick (a : D → Prop) : D :=
  if h : ∃ x, ¬ a x then h.choose else Classical.choice (inferInstance : Nonempty D)

theorem outside {a : D → Prop} (e : ∃ x, ¬ a x) : ¬ a (pick a) := by
  unfold pick
  rw [dite_eq_left e]
  exact e.choose_spec

def add (a : D → Prop) (x : D) := a x ∨ x = pick a
def union (s : (D → Prop) → Prop) (x : D) := ∃ a, s a ∧ a x

inductive Stage : (D → Prop) → Prop where
  | step {a} : Stage a → Stage (add a)
  | join (s) : (∀ a, s a → Stage a) → Stage (union s)

omit nonemptyD in
theorem equal {a b : D → Prop} (h : Sub a b) (k : Sub b a) : a = b :=
  funext fun _ => propext ⟨fun p => h p,fun p => k p⟩

def Cut (a : D → Prop) := ∀ b, Stage b → Sub a b ∨ Sub (add b) a

theorem reverseCut {a : D → Prop} (h : Cut a) (b) (hb : Stage b) :
    Sub b a ∨ Sub (add a) b := by
  induction hb with
  | @step b s ih =>
    rcases ih with k | k
    · rcases h b s with j | j
      · rw [equal k j]
        exact .inr fun _ p => p
      · exact .inl j
    · exact .inr fun _ p => .inl (k p)
  | join s hs ih =>
    by_cases w : ∀ b, s b → Sub b a
    · left
      rintro _ ⟨b,hb,p⟩
      exact w _ hb p
    · obtain ⟨b,hb⟩ := Classical.not_forall.mp w
      obtain ⟨q,r⟩ := Classical.not_imp.mp hb
      exact .inr fun _ p => ⟨b,q,((ih b q).resolve_left r) p⟩

theorem cut {a : D → Prop} (ha : Stage a) : Cut a := by
  induction ha with
  | @step a s ih =>
    intro b hb
    rcases reverseCut ih b hb with j | j
    · rcases ih b hb with k | k
      · rw [equal k j]
        exact .inr fun _ p => p
      · exact .inr fun _ p => .inl (k p)
    · exact .inl j
  | join s hs ih =>
    intro b hb
    by_cases w : ∀ a, s a → Sub a b
    · left
      rintro _ ⟨a,ha,p⟩
      exact w _ ha p
    · obtain ⟨a,ha⟩ := Classical.not_forall.mp w
      obtain ⟨q,r⟩ := Classical.not_imp.mp ha
      exact .inr fun _ p => ⟨a,q,((ih a q b hb).resolve_left r) p⟩

def before (p : D → Prop) := union fun a => Stage a ∧ ∀ x, a x → ¬ p x

theorem avoids {p : D → Prop} {x} (h : before p x) : ¬ p x := by
  obtain ⟨a,⟨_,k⟩,hx⟩ := h
  exact k x hx

theorem stage (p : D → Prop) : Stage (before p) := Stage.join _ fun _ h => h.1

noncomputable def first (p : D → Prop) := pick (before p)

theorem hits {p : D → Prop} (h : ∃ x, p x) : p (first p) := by
  apply Classical.byContradiction
  intro hp
  obtain ⟨x,hx⟩ := h
  apply outside (a := before p) ⟨x, fun k => avoids k hx⟩
  refine ⟨add (before p), ⟨.step (stage p), ?_⟩, .inr rfl⟩
  rintro y (k|k)
  · exact avoids k
  · rw [k]
    exact hp

theorem stable {p q : D → Prop} (h : Sub p q) (k : p (first q)) : first p = first q := by
  have j : Sub (before q) (before p) := by
    rintro x ⟨a,⟨s,m⟩,e⟩
    exact ⟨a,⟨s,fun y t r => m y t (h r)⟩,e⟩
  rcases cut (stage p) _ (stage q) with t | t
  · rw [first,first,equal t j]
  · exact (avoids (t (.inr rfl)) k).elim

end Independent.Priority
