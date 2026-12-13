import Infimum

/-! The geometry of the set of upper bounds. -/
namespace Independent.Kit
open Action
universe u
variable {D : Type u} [Pos D] [Action D] {M : Kit D} {a b x y : D}


def Bounds (P : D → Prop) (x : D) := ∀ a, P a → a ≤ x
def Linked (P : D → Prop) (x y : D) := ∃ z, Bounds P z ∧ z ≤ x ∧ z ≤ y

variable {P : D → Prop} (sm : ∀ t, P t → M.Small t)
include sm

/-- A roof over two upper bounds can be replaced by a floor. The second
representative is tested against the first, then applied to itself. -/
theorem floor {c d w : D} (u : Bounds P c) (v : Bounds P d)
    (cw : c ≤ w) (dw : d ≤ w) : Linked P c d := by
  classical
  let cut (t : D) := t ⬝ t ≤ c
  have cl : Lower cut := (below c).pre diag
  let g (t : D) := if cut t then d else w
  have cg : Cont g := cl.branch (constC d) (constC w) (fun _ _ => dw)
  let y := M.G g
  let n (t : D) := if cut t then t ⬝ t else c
  have cn : Cont n := cl.branch diag (constC c) (fun _ h => h)
  have ng (t) (h : t ≤ y) : n t ≤ g t := by
    unfold n g
    split
    · rename_i j
      have l : t ⬝ t ≤ y ⬝ t := am h rr
      simpa only [y,M.beta cg,g,ite_eq_left j] using l
    · exact cw
  let f (t : D) := if t ≤ y then n t else g t
  have cf : Cont f := (below y).branch cn cg ng
  let z := M.G f
  have zy : z ≤ y := M.gm cf cg fun t => by
    unfold f
    split
    · exact ng t ‹_›
    · exact rr
  have bz : Bounds P z := by
    intro a ha
    apply (sm _ ha).code cf
    intro t
    have m := (sm _ ha).left t
    unfold f n g
    split <;> split
    · exact (sm _ ha).square t
    · exact tr m (u _ ha)
    · exact tr m (v _ ha)
    · exact tr m (tr (v _ ha) dw)
  have key : cut z := by
    by_cases h : cut z
    · exact h
    · have e : z ⬝ z = f z := M.beta cf z
      simp only [f,ite_eq_left zy,n,ite_eq_right h] at e
      unfold cut
      rw [e]
      exact rr
  refine ⟨z ⬝ z,fun a ha => (sm _ ha).below (bz _ ha) (bz _ ha),key,?_⟩
  have l : z ⬝ z ≤ y ⬝ z := am zy rr
  simpa only [y,M.beta cg,g,ite_eq_left key] using l

omit sm in
theorem Small.ofLower {r : D} (k : r ≤ M.K) (s : r ≤ M.S)
    (i : r ≤ r ⬝ r) : M.Small r := by
  have j : r ⬝ r ≤ r := by
    have e := am (tr i (am k (rr : r ≤ r))) (rr : r ≤ r)
    rwa [M.k] at e
  exact ⟨k,s,Pos.anti j i⟩

/-- If the complement of B is closed and the projected constraints have
a join there, B contains a small point. -/
theorem raiseSmall (cl : Lower (fun t => ¬ Bounds P t))
    (project : ∀ t, ¬ Bounds P t → ∃ z,
      (∀ a, P a → a ⬝ t ≤ z) ∧ (∀ b, (∀ a, P a → a ⬝ t ≤ b) → z ≤ b)) :
    ∃ z, M.Small z ∧ Bounds P z := by
  classical
  have bk : Bounds P M.K := fun a ha => (sm _ ha).k
  let L := M.K ⬝ M.ident
  have bl : Bounds P L := fun a ha => (sm _ ha).below (sm _ ha).k
    ((sm _ ha).below ((sm _ ha).below (sm _ ha).s (sm _ ha).k) (sm _ ha).k)
  have linked : Linked P M.K L := by
    apply Classical.byContradiction
    intro dis
    let f (t : D) := if h : ¬ Bounds P t then (project t h).choose
      else if Linked P t M.K then L else M.K
    have proj {t} (h : ¬ Bounds P t) (b : D) :
        f t ≤ b ↔ ∀ a, P a → a ⬝ t ≤ b := by
      simp only [f,dite_eq_left h]
      exact ⟨fun u a ha => tr ((project t h).choose_spec.1 a ha) u,
        (project t h).choose_spec.2 b⟩
    have hi {t} (h : Bounds P t) : Bounds P (f t) := by
      simp only [f,dite_eq_right (not_not_intro h)]
      split
      · exact bl
      · exact bk
    have same {t r} (h : Bounds P t) (j : t ≤ r) : f t = f r := by
      have hr : Bounds P r := fun _ ha => tr (h _ ha) j
      have e : Linked P t M.K ↔ Linked P r M.K := by
        constructor
        · rintro ⟨a,ha,b,c⟩
          exact ⟨a,ha,tr b j,c⟩
        · rintro ⟨a,ha,b,c⟩
          obtain ⟨v,hv,q,k⟩ := floor sm h ha j b
          exact ⟨v,hv,q,tr k c⟩
      simp only [f,dite_eq_right (not_not_intro h),dite_eq_right (not_not_intro hr),e]
    have above (a) (ha : P a) (t) : a ⬝ t ≤ f t := by
      by_cases h : Bounds P t
      · exact tr ((sm _ ha).left t) (hi h _ ha)
      · exact ((proj h _).mp rr) _ ha
    have cf : Cont f := by
      constructor
      · intro t r j
        by_cases h : Bounds P t
        · rw [same h j]
          exact rr
        · exact (proj h _).mpr fun a ha => tr (am rr j) (above _ ha r)
      · intro ι s t d l y hy
        by_cases h : Bounds P t
        · obtain ⟨i,hi'⟩ := Classical.not_forall.mp fun k => cl.lim s d l k h
          rw [← same (Classical.byContradiction hi') (l.up i)]
          exact hy i
        · exact (proj h _).mpr fun a ha => ((row a).lim d l).least y
            fun i => tr (above a ha _) (hy i)
    obtain ⟨t,e,ht⟩ := M.diagonal cf
    have bt : Bounds P t := fun a ha => ht _ (sm _ ha) (above _ ha)
    simp only [f,dite_eq_right (not_not_intro bt)] at e
    split at e
    · rename_i l
      obtain ⟨a,ha,b,c⟩ := l
      exact dis ⟨a,ha,c,e ▸ b⟩
    · rename_i l
      exact l ⟨t,bt,rr,by rw [e]; exact rr⟩
  obtain ⟨b,hb,bk',bl'⟩ := linked
  let r (t : D) := b ⬝ M.K ⬝ (b ⬝ M.S ⬝ (t ⬝ t))
  have cr : Cont r := (row _).comp ((row _).comp diag)
  obtain ⟨z,e,k⟩ := M.diagonal cr
  have low (x y) : b ⬝ x ⬝ y ≤ x ∧ b ⬝ x ⬝ y ≤ y := by
    have h := am (am bk' (rr : x ≤ x)) (rr : y ≤ y)
    have j := am (am bl' (rr : x ≤ x)) (rr : y ≤ y)
    rw [M.k] at h
    rw [show L ⬝ x ⬝ y = y by unfold L; rw [M.k, M.ident_app]] at j
    exact ⟨h,j⟩
  have ex : z ≤ r z := Eq.mp (congrArg (fun t => z ≤ t) e) rr
  have z1 := tr ex (low M.K _).2
  refine ⟨z,Small.ofLower (tr ex (low _ _).1) (tr z1 (low _ _).1)
    (tr z1 (low _ _).2),fun a ha => k a (sm _ ha) (fun t => ?_)⟩
  have h := sm _ ha
  have j := h.act t
  exact j.below (tr (h.left t) (h.below (hb _ ha) h.k))
    (j.below (tr (h.left t) (h.below (hb _ ha) h.s)) (h.square t))

end Independent.Kit
