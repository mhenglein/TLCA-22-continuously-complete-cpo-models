import Core

/-! Two relations on a web of finite rules. The weaker relation can
connect incompatible inputs. Coherence of rules enforces both tests. -/
namespace Independent.Web

inductive Label where
  | A | B | C

inductive Token where
  | atom (l : Label)
  | rule (input : List Token) (output : Token)

open Token Label

/-- R can relate A and B. C is in a different block. -/
def R : Token → Token → Prop
  | atom i, atom j => (i = C ↔ j = C)
  | rule u a, rule v b =>
    (∀ i, i ∈ u → ∀ j, j ∈ v → R i j) → R a b
  | rule _ _, atom _ | atom _, rule _ _ => True
termination_by x _ => sizeOf x
decreasing_by
  all_goals subst_vars; simp_wf
  all_goals first | omega | (rename_i hi _hj; have := List.sizeOf_lt_of_mem hi; omega)

/-- Coherence is stronger. It determines which tokens coexist in a point. -/
def Co : Token → Token → Prop
  | atom i, atom j => i = j
  | rule u a, rule v b => R (rule u a) (rule v b) ∧
    ((∀ i, i ∈ u → ∀ j, j ∈ v → Co i j) → Co a b)
  | rule _ _, atom _ | atom _, rule _ _ => True
termination_by x _ => sizeOf x
decreasing_by
  all_goals subst_vars; simp_wf
  all_goals first | omega | (rename_i hi _hj; have := List.sizeOf_lt_of_mem hi; omega)

variable {a b : Token}

theorem weaker (h : Co a b) : R a b := by
  cases a <;> cases b <;> simp only [Co,R] at h ⊢
  · rw [h]
  · exact h.1

theorem reverseR {a b : Token} (h : R a b) : R b a := by
  cases a with
  | atom => cases b <;> simp only [R] at h ⊢; exact h.symm
  | rule u a =>
    cases b with
    | atom => simp only [R]
    | rule v b =>
      rw [R] at h ⊢
      intro cross
      apply reverseR
      apply h
      exact fun i hi j hj => reverseR (cross j hj i hi)
termination_by sizeOf a + sizeOf b
decreasing_by
  all_goals subst_vars; simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hi; have := List.sizeOf_lt_of_mem hj; omega)

theorem reverseCo {a b : Token} (h : Co a b) : Co b a := by
  cases a with
  | atom => cases b <;> simp only [Co] at h ⊢; exact h.symm
  | rule u a =>
    cases b with
    | atom => simp only [Co]
    | rule v b =>
      rw [Co] at h ⊢
      refine ⟨reverseR h.1,fun cross => ?_⟩
      apply reverseCo
      apply h.2
      exact fun i hi j hj => reverseCo (cross j hj i hi)
termination_by sizeOf a + sizeOf b
decreasing_by
  all_goals subst_vars; simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hi; have := List.sizeOf_lt_of_mem hj; omega)

/-- The carrier. Input lists in rules are syntax, not assumed to be cliques. -/
structure Point where
  has : Token → Prop
  ok : ∀ ⦃i j⦄, has i → has j → Co i j

instance : Pos Point where
  le x y := ∀ ⦃t⦄, x.has t → y.has t
  refl _ _ h := h
  trans h k _ u := k (h u)
  anti := by
    rintro ⟨x,_⟩ ⟨y,_⟩ h k
    have e : x = y := funext fun _ => propext ⟨fun p => h p,fun p => k p⟩
    cases e
    rfl

def bottom : Point := ⟨fun _ => False,fun _ _ h => h.elim⟩
theorem least (x : Point) : bottom ≤ x := fun _ h => h.elim

def meet (x y : Point) : Point :=
  ⟨fun t => x.has t ∧ y.has t,fun _ _ p q => x.ok p.1 q.1⟩

def Rel (x y : Point) := ∀ ⦃i j⦄, x.has i → y.has j → R i j

theorem related {x y z : Point} (h : x ≤ z) (k : y ≤ z) : Rel x y :=
  fun _ _ p q => weaker (z.ok (h p) (k q))

theorem same (x : Point) : Rel x x := related rr rr

variable {ι : Type} {s : ι → Point} {x y : Point}

def union (d : Dir s) : Point where
  has t := ∃ i, (s i).has t
  ok := by
    rintro a b ⟨i,p⟩ ⟨j,q⟩
    obtain ⟨k,u,v⟩ := d.2 i j
    exact (s k).ok (u p) (v q)

theorem unionLim (d : Dir s) : Lim s (union d) :=
  ⟨fun i _ h => ⟨i,h⟩,fun _ u _ h => h.elim fun i p => u i p⟩

instance : Complete Point := ⟨fun _ d => ⟨_,unionLim d⟩⟩

theorem occurs (d : Dir s) (l : Lim s x) {t} (h : x.has t) : ∃ i, (s i).has t :=
  l.least _ (unionLim d).up h

def Fits (u : List Token) (x : Point) := ∀ t, t ∈ u → x.has t

theorem collect (d : Dir s) (l : Lim s x) {u} (h : Fits u x) :
    ∃ i, Fits u (s i) := by
  induction u with
  | nil =>
    obtain ⟨i⟩ := d.1
    exact ⟨i,fun _ k => by cases k⟩
  | cons a u ih =>
    obtain ⟨i,p⟩ := occurs d l (h a (by simp))
    obtain ⟨j,q⟩ := ih fun t k => h t (List.mem_cons.mpr (.inr k))
    obtain ⟨k,r,w⟩ := d.2 i j
    refine ⟨k,fun t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht
    · exact r p
    · exact w (q _ ht)

def part (x : Point) (u : {v // Fits v x}) : Point :=
  ⟨fun t => t ∈ u.val,fun _ _ p q => x.ok (u.property _ p) (u.property _ q)⟩

theorem partsDir (x : Point) : Dir (part x) := by
  refine ⟨⟨⟨[],fun _ h => by cases h⟩⟩,?_⟩
  rintro ⟨u,p⟩ ⟨v,q⟩
  have h : Fits (u ++ v) x :=
    fun t k => (List.mem_append.mp k).elim (p t) (q t)
  exact ⟨⟨_,h⟩,fun _ k => List.mem_append.mpr (.inl k),fun _ k => List.mem_append.mpr (.inr k)⟩

theorem partsLim (x : Point) : Lim (part x) x := by
  refine ⟨fun i t => i.property t,fun _ h t ht => ?_⟩
  have k : Fits [t] x := fun u hu => (List.mem_singleton.mp hu).symm ▸ ht
  exact h ⟨_,k⟩ (t := t) (List.mem_singleton.mpr rfl)

end Independent.Web
