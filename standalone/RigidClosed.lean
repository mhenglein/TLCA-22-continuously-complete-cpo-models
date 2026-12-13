import Rigid

/-! Recover the comparison on closed inputs without assuming a symmetry.
Changing all leaves to one colour is a one-way transport of membership. -/
namespace Independent.Eta.Rigid
open Web (Token Label)
open Web.Token Web.Label

def paint (l : Label) : Token → Token
  | atom _ => atom l
  | rule u a => rule (u.map (paint l)) (paint l a)

variable (l : Label)

private theorem ins (t) : need (paint l t) = (need t).map (paint l) := by
  cases t <;> simp [need,paint]

private theorem res (t) : out (paint l t) = paint l (out t) := by
  cases t <;> simp [out,paint]

private theorem liftCo {s t} (h : Co .chain (out s) (out t)) : Co .chain s t :=
  coLaw.mpr ⟨fun c => rLaw.mpr fun _ => weaker h c,fun _ => h⟩

theorem monochrome (l : Label) (s t : Token) : Co .chain (paint l s) (paint l t) := by
  cases s with
  | atom i =>
    cases t with
    | atom j => simp [paint,Co]
    | rule v b => apply liftCo; rw [res,res]; exact monochrome l (atom i) b
  | rule u a =>
    cases t with
    | atom j => apply liftCo; rw [res,res]; exact monochrome l a (atom j)
    | rule v b => apply liftCo; rw [res,res]; exact monochrome l a b
termination_by sizeOf s + sizeOf t
decreasing_by all_goals simp_wf; omega

private theorem consistent (u : List Token) :
    Cross (Co .chain) (u.map (paint l)) (u.map (paint l)) := by
  intro i hi j hj
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hj
  exact monochrome l a b

theorem good (l : Label) (t : Token) : Good .chain (paint l t) := by
  cases t with
  | atom => simp [paint,Good]
  | rule u a =>
    rw [paint,Good]
    refine ⟨good l a,?_,consistent l u⟩
    intro i hi
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hi
    exact good l b
termination_by sizeOf t
decreasing_by
  all_goals subst_vars; simp_wf
  all_goals first | omega | (have := List.sizeOf_lt_of_mem hb; omega)

private theorem legal (u : List Token) : Legal .chain (u.map (paint l)) := by
  refine ⟨?_,consistent l u⟩
  intro i hi
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
  exact good l a

theorem paintEnt {s t} (h : Ent s t) : Ent (paint l s) (paint l t) := by
  induction h with
  | id => exact .id _
  | trans _ _ ih jh => exact .trans ih jh
  | arrow w p _ _ ih jh =>
    apply Ent.step
    · rw [ins,ins]
      intro t ht
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
      obtain ⟨j,hj,k⟩ := p i hi
      exact ⟨paint l j,List.mem_map_of_mem hj,ih i j k⟩
    · rw [res,res]
      exact jh

def Sends (x y : D) := ∀ ⦃t⦄, x.has t → y.has (paint l t)

theorem transport (t : Tm) (ρ σ : Env .chain) (h : ∀ i, Sends l (ρ i) (σ i)) :
    Sends l (interp.val t ρ) (interp.val t σ) := by
  induction t generalizing ρ σ with
  | var i => exact h i
  | app a b ih jh =>
    rw [interp.app,interp.app]
    rintro s ⟨u,k,r⟩
    refine ⟨u.map (paint l),?_,?_⟩
    · simpa only [paint] using ih ρ σ h k
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact jh ρ σ h (r _ hj)
  | lam b ih =>
    intro t ht
    change rows (bind (meaning b) ρ).run t at ht
    change rows (bind (meaning b) σ).run (paint l t)
    obtain ⟨g,k⟩ := ht
    unfold rows
    rw [ins,res]
    refine ⟨legal l _,?_⟩
    apply ih (push (base g) ρ) (push (base (legal l (need t))) σ) _ k
    intro i
    cases i with
    | succ i => exact h i
    | zero =>
      rintro s ⟨_,a,ha,e⟩
      exact ⟨good l s,paint l a,List.mem_map_of_mem ha,paintEnt l e⟩

/-- A closed value containing one bare label would contain all three. -/
theorem noLabel {t} (c : Tm.Closed t) (ρ : Env .chain) (i) :
    ¬ (interp.val t ρ).has (atom i) := by
  rw [interp.closed (fun _ => bottom) c ρ]
  intro h
  have all (j) : (interp.val t (fun _ => (bottom : D))).has (atom j) := by
    have k := transport j t (fun _ => bottom) (fun _ => bottom) (fun _ _ r => r.elim) h
    simpa only [paint] using k
  cases one (all A) (all B)

abbrev retain : D → D := select C (by intro h; cases h)

theorem belowInput (x : D) : retain x ≤ x := by
  rintro t (k|k)
  · exact markLe.mpr k.1 k.2
  · exact markLe.mpr k.1 k.2

theorem represented : Realized retain :=
  (criterion retain).mpr ⟨selectCont,fun _ x y r _ _ p q =>
    r (belowInput x p) (belowInput y q)⟩

theorem range (j : Label) (ne : A ≠ j) (y : D) :
    (∃ x, select j ne x = y) ↔ y = bottom ∨ y = mark A ∨ y = mark C := by
  constructor
  · rintro ⟨x,rfl⟩
    by_cases h : x.has (atom A)
    · exact .inr (.inl (selectA h))
    by_cases k : x.has (atom j)
    · exact .inr (.inr (selectJ k))
    exact .inl (selectEmpty h k)
  · rintro (rfl|rfl|rfl)
    · exact ⟨bottom,selectEmpty (fun h => h) (fun h => h)⟩
    · exact ⟨mark A,selectA (hit _)⟩
    · exact ⟨mark j,selectJ (hit _)⟩

theorem comparison :
    Realized retain ∧ ¬ Realized (three (w := .chain)) ∧
    Cont retain ∧ Cont (three (w := .chain)) ∧
    (∀ y, (∃ x, retain x = y) ↔ (∃ x, three x = y)) ∧
    (∀ t, Tm.Closed t → ∀ ρ, retain (interp.val t ρ) = three (interp.val t ρ)) ∧
    retain (mark B) ≠ three (mark B) := by
  refine ⟨represented,missing.2,selectCont,threeCont,?_,?_,?_⟩
  · intro y
    exact (range C (by intro e; cases e) y).trans (range B (by intro e; cases e) y).symm
  · intro t c ρ
    exact (selectEmpty (noLabel c ρ A) (noLabel c ρ C)).trans
      (selectEmpty (noLabel c ρ A) (noLabel c ρ B)).symm
  · intro e
    have h := belowInput (mark B)
    rw [e,values.2.2] at h
    cases one (hit B) (h (hit C))

/-- One carrier, one application, one interpretation. The two comparison
maps and the order-only contrast are proved above and in RigidOrder. -/
theorem separation :
    Complete D ∧ (∀ x : D, bottom ≤ x) ∧ mark A ≠ mark B ∧
    (∀ p q : D, (∀ x, p ⬝ x = q ⬝ x) → p = q) ∧
    Binary D ∧ (∀ ρ : Env .chain, (interp.core ρ).Ordered ∧
      (interp.core ρ).Limits ∧ interp.SelectorMeet ρ ∧ ∀ x, (interp.core ρ).N x = x) ∧
    (∀ f : D → D, Cont f → AtMostTwo f → Realized f) ∧
    Cont (three (w := .chain)) ∧ ¬ Realized (three (w := .chain)) ∧
    (∀ f : D → D, Auto f → f = id) := by
  obtain ⟨c,b,d,e,r,h,m,n,_⟩ := Eta.separation (w := .chain)
  exact ⟨c,b,d,e,r,h,fun _ => twoValues,m,n,fun f a => rigid f a.inj a.onto a.app⟩

end Independent.Eta.Rigid
