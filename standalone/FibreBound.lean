import PrivateFree

/-! Project an assignment onto a cover by incident values.
The original and projected ranks are k+1 and k. -/
namespace FibreBound
open PrivateFree

variable {V A : Type} {k : Nat} {C : List V → V → Bool}
  {i : V} {x : A → V} {p : V → A}

/-- For each original label choose an incident value containing it. -/
def Fits (C : List V → V → Bool) (i : V) (x : A → V) (p : V → A) :=
  ∀ v, C [i, x (p v)] v = true

/-- Minimality of the cover supplies a label private to each retained value. -/
def Private (C : List V → V → Bool) (i : V) (x : A → V) :=
  ∀ a, ∃ v, ∀ b, C [i, x b] v = true → b = a

theorem partition (cover : ∀ v, ∃ a, C [i, x a] v = true) :
    ∃ p, Fits C i x p :=
  ⟨fun v => Classical.choose (cover v), fun v => Classical.choose_spec (cover v)⟩

/-- Test every label of a part, even when the other parts overlap
the same incident value. -/
noncomputable def parts (p : V → A) (D : V → Bool) (a : A) : Bool := by
  classical
  exact decide (∀ v, p v = a → D v = true)

theorem present (D : V → Bool) (a : A) :
    parts p D a = true ↔ ∀ v, p v = a → D v = true := by
  classical
  simp only [parts, decide_eq_true_eq]

/-- An injection from the incomplete parts to the missing labels. -/
theorem omissions (p : V → A) (D : V → Bool) :
    ∃ f : {a // parts p D a = false} → {v // D v = false},
      ∀ a b, f a = f b → a = b := by
  let I := {a // parts p D a = false}
  have missing (a : I) : ∃ v : {v // D v = false}, p v.val = a.val := by
    apply Classical.byContradiction
    intro h
    have good : parts p D a.val = true := by
      apply (present _ _).mpr
      intro v hv
      cases e : D v with
      | true => rfl
      | false => exact False.elim (h ⟨⟨v,e⟩,hv⟩)
    rw [a.property] at good
    contradiction
  refine ⟨fun a => Classical.choose (missing a), ?_⟩
  intro a b eq
  apply Subtype.ext
  exact (Classical.choose_spec (missing a)).symm.trans
    ((congrArg (fun v : {v // D v = false} => p v.val) eq).trans
      (Classical.choose_spec (missing b)))

noncomputable def project (C : List V → V → Bool) (i : V) (x : A → V) (p : V → A)
    (s : List A) := parts p (C (i :: s.map x))

theorem lower (T : Table (k+1) C) (fit : Fits C i x p) :
    Table k (project C i x p) := by
  have length (s : List A) (h : s.length < k) : (i :: s.map x).length < k+1 := by
    simpa using h
  constructor
  · intro s hs a ha
    apply (present _ _).mpr
    intro v hv
    have lt : [i, x a].length < k+1 := by
      have := List.length_pos_of_mem ha
      simp only [List.length_cons, List.length_nil]
      omega
    have good := fit v
    rw [hv] at good
    apply T.mono _ _ _ lt (length s hs) _ good
    intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
  · intro s t sub hs ht a ha
    apply (present _ _).mpr
    intro v hv
    apply T.mono _ _ _ (length s hs) (length t ht) _ ((present _ _).mp ha v hv)
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_cons_self
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hw
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b,sub hb,rfl⟩)
  · intro s hs
    obtain ⟨v,hv⟩ := T.proper _ (length s hs)
    refine ⟨p v, ?_⟩
    cases h : project C i x p s (p v) with
    | false => rfl
    | true =>
      have eq := (present _ _).mp h v rfl
      rw [hv] at eq
      contradiction

theorem singleton (T : Table (k+1) C) (rank : 1 < k) (fit : Fits C i x p)
    (priv : Private C i x) (a b : A) :
    project C i x p [a] b = true ↔ b = a := by
  constructor
  · intro h
    obtain ⟨v,uniq⟩ := priv b
    have e := uniq _ (fit v)
    exact (uniq a ((present _ _).mp h v e)).symm
  · rintro rfl
    exact (lower T fit).ext [_] rank _ List.mem_cons_self

/-- Just seeing a part need not mean that the part is present in full. -/
theorem partialPart :
    let p := fun _ : Bool => ()
    (∃ v, p v = () ∧ v = true) ∧ parts p id () = false := by
  refine ⟨⟨true,rfl,rfl⟩, ?_⟩
  cases h : parts (fun _ : Bool => ()) id () with
  | false => rfl
  | true =>
    have bad : false = true := (present _ _).mp h false rfl
    contradiction

end FibreBound
