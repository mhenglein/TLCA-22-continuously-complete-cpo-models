import Web

/-! Extensional finite rules. We reuse the syntax of C007, with new
relations and new points. Each label acts as its own nullary rule. -/
namespace Independent.Eta
open Web (Token Label)
open Web.Token Web.Label

def need : Token → List Token
  | atom _ => []
  | rule u _ => u

def out : Token → Token
  | atom l => atom l
  | rule _ a => a

def Cross (P : Token → Token → Prop) (u v : List Token) :=
  ∀ i, i ∈ u → ∀ j, j ∈ v → P i j

/-- The two partitions single out C and B respectively. -/
def tag : Bool → Label
  | false => C
  | true => B

def R (c : Bool) : Token → Token → Prop
  | atom i, atom j => (i = tag c ↔ j = tag c)
  | rule u a, rule v b =>
    (∀ i, i ∈ u → ∀ j, j ∈ v → R c i j) → R c a b
  | rule _ a, atom j => R c a (atom j)
  | atom i, rule _ b => R c (atom i) b
termination_by x y => sizeOf x + sizeOf y
decreasing_by
  all_goals subst_vars; simp_wf
  all_goals first | omega | (rename_i hi hj; have := List.sizeOf_lt_of_mem hi; have := List.sizeOf_lt_of_mem hj; omega)

def Both (a b : Token) := ∀ c, R c a b

/-- Coherence is stronger. It determines which tokens coexist in a point. -/
def Co : Token → Token → Prop
  | atom i, atom j => i = j
  | rule u a, rule v b => Both (rule u a) (rule v b) ∧
    ((∀ i, i ∈ u → ∀ j, j ∈ v → Co i j) → Co a b)
  | rule u a, atom j => Both (rule u a) (atom j) ∧ Co a (atom j)
  | atom i, rule v b => Both (atom i) (rule v b) ∧ Co (atom i) b
termination_by x y => sizeOf x + sizeOf y
decreasing_by
  all_goals subst_vars; simp_wf
  all_goals first | omega | (rename_i hi hj; have := List.sizeOf_lt_of_mem hi; have := List.sizeOf_lt_of_mem hj; omega)

variable {a b : Token} {c : Bool}

theorem weaker (h : Co a b) : Both a b := by
  cases a <;> cases b <;> simp only [Co] at h ⊢
  · subst_vars; simp [Both,R]
  all_goals exact h.1

theorem reverseR {a b : Token} (h : R c a b) : R c b a := by
  cases a with
  | atom =>
    cases b <;> simp only [R] at h ⊢
    · exact h.symm
    · exact reverseR h
  | rule u a =>
    cases b with
    | atom => simp only [R] at h ⊢; exact reverseR h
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
  | atom =>
    cases b <;> simp only [Co] at h ⊢
    · exact h.symm
    · exact ⟨(fun i => reverseR (h.1 i)),reverseCo h.2⟩
  | rule u a =>
    cases b with
    | atom => simp only [Co] at h ⊢; exact ⟨(fun i => reverseR (h.1 i)),reverseCo h.2⟩
    | rule v b =>
      rw [Co] at h ⊢
      refine ⟨(fun i => reverseR (h.1 i)),fun cross => ?_⟩
      apply reverseCo
      apply h.2
      exact fun i hi j hj => reverseCo (cross j hj i hi)
termination_by sizeOf a + sizeOf b
decreasing_by
  all_goals subst_vars; simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hi; have := List.sizeOf_lt_of_mem hj; omega)

theorem rLaw : R c a b ↔ (Cross (R c) (need a) (need b) → R c (out a) (out b)) := by
  cases a <;> cases b <;> simp [R,Cross,need,out]

theorem coLaw :
    Co a b ↔ Both a b ∧ (Cross Co (need a) (need b) → Co (out a) (out b)) := by
  cases a <;> cases b <;> simp [Co,Cross,need,out]
  intro h
  subst_vars
  simp [Both,R]

/-- a entails b. The input variance is reversed. -/
inductive Ent : Token → Token → Prop
  | id (a : Token) : Ent a a
  | trans {a b c : Token} : Ent a b → Ent b c → Ent a c
  | arrow {a b : Token} (w : Token → Token → Prop)
      (cover : ∀ i, i ∈ need a → ∃ j, j ∈ need b ∧ w j i)
      (sub : ∀ i j, w j i → Ent j i) (result : Ent (out a) (out b)) : Ent a b

/-- The separate witness relation in arrow avoids choosing a function
on the input list. Here it can be instantiated with entailment itself. -/
theorem Ent.step (p : ∀ i, i ∈ need a → ∃ j, j ∈ need b ∧ Ent j i)
    (q : Ent (out a) (out b)) : Ent a b :=
  .arrow Ent p (fun _ _ h => h) q

theorem weakR {z} (e : Ent a b) (h : R c a z) : R c b z := by
  induction e generalizing z with
  | id => exact h
  | trans _ _ ih jh => exact jh (ih h)
  | arrow w p sub q ih jh =>
    apply rLaw.mpr
    intro c
    apply jh
    apply (rLaw.mp h)
    intro i hi k hk
    obtain ⟨j,hj,d⟩ := p i hi
    exact ih i j d (c j hj k hk)

theorem weakCo {z} (e : Ent a b) (h : Co a z) : Co b z := by
  induction e generalizing z with
  | id => exact h
  | trans _ _ ih jh => exact jh (ih h)
  | arrow w p sub q ih jh =>
    apply coLaw.mpr
    refine ⟨fun i => weakR (.arrow w p sub q) (weaker h i),fun c => ?_⟩
    apply jh
    apply (coLaw.mp h).2
    intro i hi k hk
    obtain ⟨j,hj,d⟩ := p i hi
    exact ih i j d (c j hj k hk)

def Good : Token → Prop
  | atom _ => True
  | rule u a => Good a ∧ (∀ t, t ∈ u → Good t) ∧ Cross Co u u
termination_by t => sizeOf t
decreasing_by
  all_goals subst_vars; simp_wf
  all_goals first | omega | (rename_i hi; have := List.sizeOf_lt_of_mem hi; omega)

def Legal (u : List Token) := (∀ t, t ∈ u → Good t) ∧ Cross Co u u

theorem valid : Good a ↔ Good (out a) ∧ Legal (need a) := by
  cases a <;> simp [out,need,Good,Legal,Cross]

theorem expand (a : Token) : Ent a (rule (need a) (out a)) :=
  .step (fun i hi => ⟨i,hi,.id i⟩) (.id _)

theorem contract (a : Token) : Ent (rule (need a) (out a)) a :=
  .step (fun i hi => ⟨i,hi,.id i⟩) (.id _)

structure Point where
  has : Token → Prop
  good : ∀ ⦃i⦄, has i → Good i
  close : ∀ ⦃i j⦄, has i → Ent i j → Good j → has j
  ok : ∀ ⦃i j⦄, has i → has j → Co i j

instance : Pos Point where
  le x y := ∀ ⦃t⦄, x.has t → y.has t
  refl _ _ h := h
  trans h k _ u := k (h u)
  anti := by
    rintro ⟨x,_,_,_⟩ ⟨y,_,_,_⟩ h k
    have e : x = y := funext fun _ => propext ⟨fun p => h p,fun p => k p⟩
    cases e
    rfl

def bottom : Point := ⟨fun _ => False,fun _ h => h.elim,
  fun _ _ h => h.elim,fun _ _ h => h.elim⟩
theorem least (x : Point) : bottom ≤ x := fun _ h => h.elim

def meet (x y : Point) : Point :=
  ⟨fun t => x.has t ∧ y.has t,fun _ h => x.good h.1,
   fun _ _ h e g => ⟨x.close h.1 e g,y.close h.2 e g⟩,fun _ _ p q => x.ok p.1 q.1⟩

def Rel (c : Bool) (x y : Point) := ∀ ⦃i j⦄, x.has i → y.has j → R c i j

theorem related {x y z : Point} (h : x ≤ z) (k : y ≤ z) : Rel c x y :=
  fun _ _ p q => weaker (z.ok (h p) (k q)) c

theorem same (x : Point) : Rel c x x := related rr rr

variable {ι : Type} {s : ι → Point} {x y : Point}

def union (d : Dir s) : Point where
  has t := ∃ i, (s i).has t
  good := fun _ h => h.elim fun i k => (s i).good k
  close := fun _ _ h e g => h.elim fun i k => ⟨i,(s i).close k e g⟩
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

variable {u v : List Token}

theorem Fits.legal (h : Fits u x) : Legal u :=
  ⟨fun t k => x.good (h t k),fun i k j l => x.ok (h i k) (h j l)⟩

/-- The least point containing the finite list. -/
def base (g : Legal u) : Point where
  has t := Good t ∧ ∃ i, i ∈ u ∧ Ent i t
  good := fun _ h => h.1
  close := by
    rintro i j ⟨_,k,h,p⟩ e q
    exact ⟨q,k,h,.trans p e⟩
  ok := by
    rintro a b ⟨_,i,hi,p⟩ ⟨_,j,hj,q⟩
    exact reverseCo (weakCo q (reverseCo (weakCo p (g.2 i hi j hj))))

theorem cover (g : Legal u) : Fits u (base g) :=
  fun t h => ⟨g.1 t h,t,h,.id t⟩

theorem baseLe (g : Legal u) (h : Fits u x) : base g ≤ x := by
  rintro t ⟨k,i,hi,p⟩
  exact x.close (h i hi) p k

theorem baseRel (g : Legal u) (k : Legal v) (r : Cross (R c) u v) : Rel c (base g) (base k) := by
  rintro a b ⟨_,i,hi,p⟩ ⟨_,j,hj,q⟩
  exact reverseR (weakR q (reverseR (weakR p (r i hi j hj))))

theorem common (g : Legal u) (k : Legal v) (r : Cross Co u v) :
    ∃ z, base g ≤ z ∧ base k ≤ z := by
  have t : Legal (u ++ v) := by
    refine ⟨fun i h => (List.mem_append.mp h).elim (g.1 i) (k.1 i),?_⟩
    intro i hi j hj
    rcases List.mem_append.mp hi with hi|hi <;> rcases List.mem_append.mp hj with hj|hj
    · exact g.2 i hi j hj
    · exact r i hi j hj
    · exact reverseCo (r j hj i hi)
    · exact k.2 i hi j hj
  exact ⟨base t,baseLe g fun i h => cover t i (List.mem_append.mpr (.inl h)),
    baseLe k fun i h => cover t i (List.mem_append.mpr (.inr h))⟩

def part (x : Point) (u : {v // Fits v x}) : Point := base u.property.legal

theorem partsDir (x : Point) : Dir (part x) := by
  refine ⟨⟨⟨[],fun _ h => by cases h⟩⟩,?_⟩
  rintro ⟨u,p⟩ ⟨v,q⟩
  have h : Fits (u ++ v) x :=
    fun t k => (List.mem_append.mp k).elim (p t) (q t)
  exact ⟨⟨_,h⟩,baseLe p.legal fun i k => cover h.legal i (List.mem_append.mpr (.inl k)),
    baseLe q.legal fun i k => cover h.legal i (List.mem_append.mpr (.inr k))⟩

theorem partsLim (x : Point) : Lim (part x) x := by
  refine ⟨fun i => baseLe i.property.legal i.property,fun _ h t ht => ?_⟩
  have k : Fits [t] x := fun u hu => (List.mem_singleton.mp hu).symm ▸ ht
  exact h ⟨_,k⟩ (cover k.legal t (List.mem_singleton.mpr rfl))

end Independent.Eta
