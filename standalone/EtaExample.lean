import EtaModel

/-! Three outputs still suffice for a missing continuous function,
although every represented map now has exactly one representative. -/
namespace Independent.Eta
open Web (Token Label)
open Web.Token Web.Label

theorem single (l : Label) : Legal [atom l] := by
  simp [Legal,Good,Cross,Co]

def letter (l : Label) := base (single l)

theorem hit (l : Label) : (letter l).has (atom l) :=
  cover (single l) _ (by simp)

theorem one {x : Point} {l k} (a : x.has (atom l)) (b : x.has (atom k)) : l = k := by
  have r := x.ok a b
  rwa [Co] at r

theorem different {l k} (h : l ≠ k) : letter l ≠ letter k := by
  intro e
  have v := hit l
  rw [e] at v
  exact h (one v (hit k))

/-- Bare labels act. They no longer duplicate the empty row. -/
theorem constant (l : Label) (x : Point) : letter l ⬝ x = letter l := by
  apply Pos.anti
  · rintro t ⟨u,⟨g,i,h,e⟩,_⟩
    obtain rfl := List.mem_singleton.mp h
    exact (letter l).close (hit l) (peel e).2 (valid.mp g).1
  · apply baseLe (single l)
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨[],(letter l).close (hit l) (expand (atom l))
      (by simp [Good,Cross]),fun _ h => by cases h⟩

theorem ab : Rel false (letter A) (letter B) :=
  baseRel (single A) (single B) (by simp [Cross,R,tag])

theorem ac : ¬ Rel false (letter A) (letter C) := by
  intro h
  have r := h (hit A) (hit C)
  simp [R,tag] at r

/-- Throw away every output except the consequences of the selected atom.
The two guards cannot be true at the same point. -/
def three (x : Point) : Point where
  has t := (x.has (atom A) ∧ (letter A).has t) ∨ (x.has (atom B) ∧ (letter C).has t)
  good := fun _ h => h.elim (fun k => (letter A).good k.2) (fun k => (letter C).good k.2)
  close := fun _ _ h e g => h.elim
    (fun k => .inl ⟨k.1,(letter A).close k.2 e g⟩)
    (fun k => .inr ⟨k.1,(letter C).close k.2 e g⟩)
  ok := by
    rintro i j (p|p) (q|q)
    · exact (letter A).ok p.2 q.2
    · cases one p.1 q.1
    · cases one p.1 q.1
    · exact (letter C).ok p.2 q.2

theorem threeCont : Cont three := by
  constructor
  · rintro x y h t (p|p)
    · exact .inl ⟨h p.1,p.2⟩
    · exact .inr ⟨h p.1,p.2⟩
  · rintro ι s x d l y h t (p|p)
    · obtain ⟨i,k⟩ := occurs d l p.1
      exact h i (t := t) (.inl ⟨k,p.2⟩)
    · obtain ⟨i,k⟩ := occurs d l p.1
      exact h i (t := t) (.inr ⟨k,p.2⟩)

theorem atA {x : Point} (h : x.has (atom A)) : three x = letter A := by
  apply Pos.anti
  · rintro t (k|k)
    · exact k.2
    · cases one h k.1
  · exact fun _ k => .inl ⟨h,k⟩

theorem atB {x : Point} (h : x.has (atom B)) : three x = letter C := by
  apply Pos.anti
  · rintro t (k|k)
    · cases one h k.1
    · exact k.2
  · exact fun _ k => .inr ⟨h,k⟩

theorem otherwiseEmpty {x : Point} (a : ¬ x.has (atom A)) (b : ¬ x.has (atom B)) :
    three x = bottom :=
  Pos.anti (fun _ k => k.elim (fun h => (a h.1).elim) (fun h => (b h.1).elim)) (least _)

theorem values : three bottom = bottom ∧ three (letter A) = letter A ∧
    three (letter B) = letter C :=
  ⟨otherwiseEmpty (fun h => h) (fun h => h),atA (hit _),atB (hit _)⟩

theorem threeRange (x) : three x = bottom ∨ three x = letter A ∨ three x = letter C := by
  by_cases a : x.has (atom A)
  · exact .inr (.inl (atA a))
  by_cases b : x.has (atom B)
  · exact .inr (.inr (atB b))
  exact .inl (otherwiseEmpty a b)

theorem missing : Cont three ∧ ¬ Realized three := by
  refine ⟨threeCont,fun r => ac ?_⟩
  have k := (criterion three).mp r |>.2 ab
  rwa [values.2.1,values.2.2] at k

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
  refine ⟨c,fun _ x y _ => ?_⟩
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
    ∀ x, three x = bottom ∨ three x = letter A ∨ three x = letter C :=
  ⟨fun _ => twoValues,missing.1,missing.2,fun h => missing.2 (twoValues missing.1 h),threeRange⟩

/-- Two closed terms have distinct denotations at every assignment. -/
theorem selectors (ρ : Env) : interp.val Tm.K ρ ≠ interp.val Tm.L ρ := by
  intro e
  have eq := congrArg (fun p => p ⬝ letter A ⬝ letter B) e
  change (interp.core ρ).K ⬝ letter A ⬝ letter B =
    (interp.core ρ).L ⬝ letter A ⬝ letter B at eq
  rw [Core.k,Core.l] at eq
  exact different (by intro e; cases e) eq

theorem separation :
    Complete Point ∧ (∀ x, bottom ≤ x) ∧ letter A ≠ letter B ∧
    (∀ p q : Point, (∀ x, p ⬝ x = q ⬝ x) → p = q) ∧
    Binary Point ∧ (∀ ρ, (interp.core ρ).Ordered ∧ (interp.core ρ).Limits ∧
      interp.SelectorMeet ρ ∧ ∀ x, (interp.core ρ).N x = x) ∧
    Cont three ∧ (¬ ∃ r : Point, ∀ x, r ⬝ x = three x) ∧
    ¬ (∀ f : Point → Point, Cont f → ∃ r : Point, ∀ x, r ⬝ x = f x) :=
  ⟨inferInstance,least,different (by intro e; cases e),fun _ _ => extensional,binary,
    fun ρ => ⟨ordered ρ,(interp.core ρ).limitsOfComplete,selectorMeet ρ,eta ρ⟩,
    missing.1,missing.2,fun h => missing.2 (h three missing.1)⟩

end Independent.Eta
