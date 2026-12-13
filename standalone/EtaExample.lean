import EtaModel

/-! Three outputs still suffice for a missing continuous function,
although every represented map now has exactly one representative. -/
namespace Independent.Eta
open Web (Token Label)
open Web.Token Web.Label

variable {w : Shape}

theorem single (l : Label) : Legal w [atom l] := by
  simp [Legal,Good,Cross,Co]

def letter (l : Label) : Point w := base (single l)

theorem hit (l : Label) : (letter (w := w) l).has (atom l) :=
  cover (single l) _ (by simp)

theorem one {x : Point w} {l k} (a : x.has (atom l)) (b : x.has (atom k)) : l = k := by
  have r := x.ok a b
  rwa [Co] at r

theorem different {l k} (h : l ≠ k) : letter (w := w) l ≠ letter k := by
  intro e
  have v := hit (w := w) l
  rw [e] at v
  exact h (one v (hit k))

/-- Bare labels act. They no longer duplicate the empty row. -/
theorem constant (l : Label) (x : Point w) : letter l ⬝ x = letter l := by
  apply Pos.anti
  · rintro t ⟨u,⟨g,i,h,e⟩,_⟩
    obtain rfl := List.mem_singleton.mp h
    exact (letter (w := w) l).close (hit l) (peel e).2 (valid.mp g).1
  · apply baseLe (single l)
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨[],(letter (w := w) l).close (hit l) (expand (atom l))
      (by simp [Good,Cross]),fun _ h => by cases h⟩

theorem ab : Rel false (letter (w := w) A) (letter (w := w) B) :=
  baseRel (single A) (single B) (by simp [Cross,R,Edge])

theorem ac : ¬ Rel false (letter (w := w) A) (letter (w := w) C) := by
  intro h
  have r := h (hit A) (hit C)
  simp [R,Edge] at r

/-- Throw away every output except the consequences of the selected atom.
The two guards cannot be true at the same point. -/
def select (j : Label) (ne : A ≠ j) (x : Point w) : Point w where
  has t := (x.has (atom A) ∧ (letter (w := w) A).has t) ∨ (x.has (atom j) ∧ (letter (w := w) C).has t)
  good := fun _ h => h.elim (fun k => (letter (w := w) A).good k.2) (fun k => (letter (w := w) C).good k.2)
  close := fun _ _ h e g => h.elim
    (fun k => .inl ⟨k.1,(letter (w := w) A).close k.2 e g⟩)
    (fun k => .inr ⟨k.1,(letter (w := w) C).close k.2 e g⟩)
  ok := by
    rintro i k (p|p) (q|q)
    · exact (letter (w := w) A).ok p.2 q.2
    · exact (ne (one p.1 q.1)).elim
    · exact (ne (one q.1 p.1)).elim
    · exact (letter (w := w) C).ok p.2 q.2

variable {j : Label} {ne : A ≠ j}

theorem selectCont : Cont (select (w := w) j ne) := by
  constructor
  · rintro x y h t (p|p)
    · exact .inl ⟨h p.1,p.2⟩
    · exact .inr ⟨h p.1,p.2⟩
  · rintro ι s x d l y h t (p|p)
    · obtain ⟨i,k⟩ := occurs d l p.1
      exact h i (t := t) (.inl ⟨k,p.2⟩)
    · obtain ⟨i,k⟩ := occurs d l p.1
      exact h i (t := t) (.inr ⟨k,p.2⟩)

theorem selectA {x : Point w} (h : x.has (atom A)) : select j ne x = letter A := by
  apply Pos.anti
  · rintro t (k|k)
    · exact k.2
    · exact (ne (one h k.1)).elim
  · exact fun _ k => .inl ⟨h,k⟩

theorem selectJ {x : Point w} (h : x.has (atom j)) : select j ne x = letter C := by
  apply Pos.anti
  · rintro t (k|k)
    · exact (ne (one k.1 h)).elim
    · exact k.2
  · exact fun _ k => .inr ⟨h,k⟩

theorem selectEmpty {x : Point w} (a : ¬ x.has (atom A)) (b : ¬ x.has (atom j)) :
    select j ne x = bottom :=
  Pos.anti (fun _ k => k.elim (fun h => (a h.1).elim) (fun h => (b h.1).elim)) (least _)

abbrev three : Point w → Point w := select B (by intro h; cases h)

theorem threeCont : Cont (three (w := w)) := selectCont

theorem values : three (w := w) bottom = bottom ∧ three (letter (w := w) A) = letter A ∧
    three (letter (w := w) B) = letter C :=
  ⟨selectEmpty (fun h => h) (fun h => h),selectA (hit _),selectJ (hit _)⟩

theorem threeRange (x : Point w) : three x = bottom ∨ three x = letter A ∨ three x = letter C := by
  by_cases a : x.has (atom A)
  · exact .inr (.inl (selectA a))
  by_cases b : x.has (atom B)
  · exact .inr (.inr (selectJ b))
  exact .inl (selectEmpty a b)

theorem missing : Cont (three (w := w)) ∧ ¬ Realized (three (w := w)) := by
  refine ⟨threeCont,fun r => ac (w := w) ?_⟩
  have k := (criterion three).mp r |>.2 ab
  rwa [values.2.1,values.2.2] at k

def AtMostTwo (f : Point w → Point w) := ∃ p q, ∀ x, f x = p ∨ f x = q

/-- The value at the empty input is least in the range. With only one
other possible value, any two outputs have a common upper bound. -/
theorem twoValues {f : Point w → Point w} (c : Cont f) (h : AtMostTwo f) : Realized f := by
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
    (∀ f : Point w → Point w, Cont f → AtMostTwo f → Realized f) ∧
    Cont (three (w := w)) ∧ ¬ Realized (three (w := w)) ∧ ¬ AtMostTwo (three (w := w)) ∧
    ∀ x : Point w, three x = bottom ∨ three x = letter A ∨ three x = letter C :=
  ⟨fun _ => twoValues,missing.1,missing.2,fun h => (missing (w := w)).2 (twoValues missing.1 h),threeRange⟩

/-- Two closed terms have distinct denotations at every assignment. -/
theorem selectors (ρ : Env w) : interp.val Tm.K ρ ≠ interp.val Tm.L ρ := by
  intro e
  have eq := congrArg (fun p => p ⬝ letter A ⬝ letter B) e
  change (interp.core ρ).K ⬝ letter A ⬝ letter B =
    (interp.core ρ).L ⬝ letter A ⬝ letter B at eq
  rw [Core.k,Core.l] at eq
  exact different (by intro e; cases e) eq

theorem separation :
    Complete (Point w) ∧ (∀ x : Point w, bottom ≤ x) ∧ letter (w := w) A ≠ letter B ∧
    (∀ p q : Point w, (∀ x, p ⬝ x = q ⬝ x) → p = q) ∧
    Binary (Point w) ∧ (∀ ρ : Env w, (interp.core ρ).Ordered ∧ (interp.core ρ).Limits ∧
      interp.SelectorMeet ρ ∧ ∀ x, (interp.core ρ).N x = x) ∧
    Cont (three (w := w)) ∧ (¬ ∃ r : Point w, ∀ x, r ⬝ x = three x) ∧
    ¬ (∀ f : Point w → Point w, Cont f → ∃ r : Point w, ∀ x, r ⬝ x = f x) :=
  ⟨inferInstance,least,different (by intro e; cases e),fun _ _ => extensional,binary,
    fun ρ => ⟨ordered ρ,(interp.core ρ).limitsOfComplete,selectorMeet ρ,eta ρ⟩,
    missing.1,missing.2,fun h => (missing (w := w)).2 (h three missing.1)⟩

end Independent.Eta
