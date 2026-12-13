import FiniteRange
import Weak

/-! Gluing with a three-valued selector. Normalizing the three codes lets
us compare them using Core.Ordered even without extensionality. -/

namespace Independent.FiniteRange
universe u
variable {D : Type u} [Pos D]

structure Meets (D : Type u) [Pos D] where
  op : D → D → D
  left (v w) : op v w ≤ v
  right (v w) : op v w ≤ w
  greatest {a v w} : a ≤ v → a ≤ w → a ≤ op v w

theorem Meets.mono (m : Meets D) {v w} (h : v ≤ w) (z) :
    m.op v z ≤ m.op w z := m.greatest (tr (m.left _ _) h) (m.right _ _)

theorem Meets.fixed (m : Meets D) {v z} (h : v ≤ z) :
    m.op v z = v := Pos.anti (m.left _ _) (m.greatest rr h)

variable {f : D → D} {a b : D} {xs : List D}
open Classical
noncomputable def remove (f : D → D) (a b v : D) := if Other f a v then v else b

theorem outside (h : Covers xs f) {v} (hv : Occurs f v) (e : ¬ Other f a v) :
    v ≤ a := by
  obtain ⟨z,m,vz⟩ := above h hv
  by_cases q : z = a
  · exact q ▸ vz
  · exact (e ⟨z,m,q,vz⟩).elim

theorem removeCont (c : Cont f) (h : Covers xs f) (k : Cut f a b) :
    Cont (fun x => remove f a b (f x)) := by
  apply post c h
  intro v w hv hw vw
  unfold remove
  by_cases e : Other f a w
  · rw [ite_eq_left e,ite_eq_left (e.down vw)]
    exact vw
  rw [ite_eq_right e]
  split
  · exact k.overlap v hv (tr vw (outside h hw e)) (by assumption)
  · exact rr

theorem removeSmaller (h : Covers xs f) (k : Cut f a b) :
    ∃ ys : List D, ys.length < xs.length ∧ Covers ys (fun x => remove f a b (f x)) := by
  have m := h.mem k.left.occ
  refine ⟨xs.erase a,?_,?_⟩
  · rw [List.length_erase_of_mem m]
    have n : xs.length ≠ 0 := by
      intro e
      rw [List.length_eq_zero_iff.mp e] at m
      contradiction
    omega
  intro x
  dsimp only
  unfold remove
  split
  · rename_i e
    have ne : f x ≠ a := by
      intro eq
      obtain ⟨z,mz,za,xz⟩ := e
      rw [eq] at xz
      exact za (k.left.top mz.occ xz)
    exact (List.mem_erase_of_ne ne).mpr (h x)
  · exact (List.mem_erase_of_ne k.ne).mpr (h.mem k.right.occ)

noncomputable def select (f : D → D) (a l r t v : D) :=
  if Other f a v then if v ≤ a then t else r else l

theorem selectCont (c : Cont f) (h : Covers xs f) {l r t} (tl : t ≤ l) (tr' : t ≤ r) :
    Cont (fun x => select f a l r t (f x)) := by
  apply post c h
  intro v w _ hw vw
  unfold select
  by_cases e : Other f a w
  · rw [ite_eq_left e,ite_eq_left (e.down vw)]
    by_cases wa : w ≤ a
    · rw [ite_eq_left wa,ite_eq_left (tr vw wa)]
      exact rr
    rw [ite_eq_right wa]
    split
    · exact tr'
    · exact rr
  rw [ite_eq_right e,ite_eq_left (tr vw (outside h hw e))]
  split
  · exact tl
  · exact rr

theorem selectSize (f : D → D) (a l r t : D) :
    AtMost 3 (fun x => select f a l r t (f x)) := by
  refine ⟨[l,r,t],Nat.le_refl _,?_⟩
  intro x
  dsimp only
  unfold select
  split
  · split <;> simp
  · simp

variable [Action D]
def Code (f : D → D) := ∃ p : D, ∀ x, p ⬝ x = f x
def SmallMaps (n : Nat) (D : Type u) [Pos D] [Action D] :=
  ∀ f : D → D, Cont f → AtMost n f → Code f
def BoundedMaps (D : Type u) [Pos D] [Action D] :=
  ∀ f : D → D, Cont f → Bounded f → Code f

theorem combine (M : Core D) (o : M.Ordered) (m : Meets D)
    (bounded : BoundedMaps D) (three : SmallMaps 3 D)
    (c : Cont f) (h : Covers xs f) (k : Cut f a b)
    (right : Code (fun x => remove f a b (f x))) : Code f := by
  have cl := post c h (fun v => m.op v a) (fun _ _ _ _ e => m.mono e a)
  have ct := post c h (fun v => m.op (m.op v a) b)
    (fun _ _ _ _ e => m.mono (m.mono e a) b)
  obtain ⟨l,hl⟩ := bounded _ cl ⟨a,fun _ => m.right _ _⟩
  obtain ⟨t,ht⟩ := bounded _ ct ⟨b,fun _ => m.right _ _⟩
  obtain ⟨r,hr⟩ := right
  have tl : M.N t ≤ M.N l := by
    apply o
    intro x
    rw [ht,hl]
    exact m.left _ _
  have tr' : M.N t ≤ M.N r := by
    apply o
    intro x
    rw [ht,hr]
    dsimp only [remove]
    split
    · exact tr (m.left _ _) (m.left _ _)
    · exact m.right _ _
  obtain ⟨s,hs⟩ := three _ (selectCont (a := a) c h tl tr') (selectSize _ _ _ _ _)
  refine ⟨M.S ⬝ s ⬝ M.ident,fun x => ?_⟩
  rw [M.s,M.ident_app,hs]
  dsimp only [select]
  have hx : Occurs f (f x) := ⟨x,rfl⟩
  by_cases e : Other f a (f x)
  · rw [ite_eq_left e]
    by_cases va : f x ≤ a
    · simp only [ite_eq_left va,M.n_app,ht,m.fixed va,m.fixed (k.overlap _ hx va e)]
    · rw [ite_eq_right va,M.n_app,hr]
      simp only [remove,ite_eq_left e]
  · simp only [ite_eq_right e,M.n_app,hl,m.fixed (outside h hx e)]

/-- No directed completeness, extensionality or continuity of meet is needed. -/
theorem six (M : Core D) (o : M.Ordered) (m : Meets D)
    (bot : D) (least : ∀ v, bot ≤ v) (bounded : BoundedMaps D)
    (three : SmallMaps 3 D) : SmallMaps 6 D := by
  suffices aux : ∀ n : Nat, n ≤ 6 → SmallMaps n D from aux 6 (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    rintro _ _ _ ⟨xs,sz,h⟩
    have e := h bot
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero sz)] at e
    contradiction
  | succ n ih =>
    rintro n6 f c ⟨xs,sz,h⟩
    by_cases u : Bounded f
    · exact bounded f c u
    obtain ⟨a,b,k⟩ := cut c h (Nat.le_trans sz n6) bot least u
    obtain ⟨ys,lt,hy⟩ := removeSmaller h k
    exact combine M o m bounded three c h k
      (ih (by omega) _ (removeCont c h k) ⟨ys,by omega,hy⟩)

/-- The pointwise-reflecting interpretation in the original question about finite ranges. -/
theorem ofReflection (m : Interpretation D)
    (reflect : ∀ ⦃p q : D⦄, (∀ x, p ⬝ x ≤ q ⬝ x) → p ≤ q)
    (meet : Meets D) (bot : D) (least : ∀ v, bot ≤ v)
    (bounded : BoundedMaps D) (three : SmallMaps 3 D) : SmallMaps 6 D := by
  let M := m.core (fun _ => bot)
  have o : M.Ordered := by
    intro p q e
    apply reflect
    intro x
    rw [M.n_app,M.n_app]
    exact e x
  exact six M o meet bot least bounded three

end Independent.FiniteRange
