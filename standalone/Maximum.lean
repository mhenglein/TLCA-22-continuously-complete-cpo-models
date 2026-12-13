import Joins

/-! A direct separation test, then a greatest small point. -/
namespace Independent.Kit
open Action
universe u
variable {D : Type u} [Pos D] [Action D] {M : Kit D} {a b x y : D}

variable [Complete D]

def Pass (q : D) (us : List D) (t : D) := ∀ u, u ∈ us → t ≤ u ∨ t ⬝ u ≤ q

omit [Complete D] in
theorem closedPass (q : D) (us : List D) : Lower (Pass q us) := by
  have h : Pass q us = fun t => ∀ u : {r // r ∈ us}, t ≤ u.val ∨ t ⬝ u.val ≤ q :=
    funext fun _ => propext ⟨fun k u => k _ u.property,fun k u hu => k ⟨u,hu⟩⟩
  rw [h]
  exact lowerAll fun u => (below u.val).either ((below q).pre (col u.val))

/- Multiplying by a failed input fixes its test and preserves earlier ones. -/
omit [Complete D] in
theorem descend (q : D) (us : List D) (ha : M.Small a) (h : ¬ a ≤ q) :
    ∃ z, M.Small z ∧ z ≤ a ∧ ¬ z ≤ q ∧ Pass q us z := by
  induction us generalizing a with
  | nil => exact ⟨a,ha,rr,h,by simp [Pass]⟩
  | cons u us ih =>
    have ex : ∃ t, M.Small t ∧ t ≤ a ∧ ¬ t ≤ q ∧ (t ≤ u ∨ t ⬝ u ≤ q) := by
      by_cases b : a ⬝ u ≤ q
      · exact ⟨a,ha,rr,h,.inr b⟩
      · exact ⟨a ⬝ u,ha.act u,ha.left u,b,.inl (ha.right u)⟩
    obtain ⟨t,ht,m,k,r⟩ := ex
    obtain ⟨z,hz,l,n,p⟩ := ih ht k
    refine ⟨z,hz,tr l m,n,fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact r.imp (tr l) (tr (am l rr))
    · exact p v hv

theorem separate (ha : M.Small a) (h : ¬ a ≤ x) :
    ∃ k, M.Small k ∧ Compact k ∧ k ≤ a ∧ ¬ k ≤ x := by
  classical
  let p := Pass x
  have fil (i j : List D) : ∃ k, ∀ t, p k t → p i t ∧ p j t := by
    refine ⟨i ++ j,fun t ht => ⟨fun u hu => ht _ ?_,fun u hu => ht _ ?_⟩⟩
    · exact List.mem_append.mpr (.inl hu)
    · exact List.mem_append.mpr (.inr hu)
  have low := ha.left x
  have co (i) := tests (closedPass x i) low
  let f (i) := test (a ⬝ x) a (p i)
  let g := test (a ⬝ x) a (fun t => ∀ i, p i t)
  have finite (i) : a ⬝ M.G (f i) ≤ x := by
    apply Classical.byContradiction
    intro escape
    obtain ⟨z,hz,m,k,r⟩ := descend x i (ha.act _) escape
    have e := hz.below (tr m (ha.right _)) (rr : z ≤ z)
    rw [M.beta (co i)] at e
    simp only [test,ite_eq_left r] at e
    exact k (tr e (ha.right _))
  obtain ⟨d,l⟩ := M.testLimit p (closedPass x) inferInstance fil low
  have cg : Cont g := tests (lowerAll (closedPass x)) low
  have cut : a ⬝ M.G g ≤ x := ((row a).lim d l).least x finite
  have bad : ¬ ∀ t, a ⬝ t ≤ g t :=
    fun k => h (tr (ha.below rr (ha.code cg k)) cut)
  obtain ⟨t,ht⟩ := Classical.not_forall.mp bad
  have good : ∀ i, p i t := by
    apply Classical.byContradiction
    intro j
    simp only [g,test,ite_eq_right j] at ht
    exact ht (ha.left t)
  simp only [g,test,ite_eq_left good] at ht
  have hk := ha.act t
  have outside : ¬ a ⬝ t ≤ x := fun m => ht (hk.below (ha.left _) m)
  refine ⟨a ⬝ t,hk,?_,ha.left _,outside⟩
  intro ι s z ds ls le
  apply Classical.byContradiction
  intro n
  have k : a ⬝ t ⬝ z ≤ x := by
    apply ((row (a ⬝ t)).lim ds ls).least
    intro i
    have u := (closedPass x [s i]).down (ha.right t) (good _)
    exact (u (s i) (by simp)).resolve_left fun e => n ⟨i,e⟩
  exact outside (tr (hk.below rr le) k)

/- No pointedness assumption. A small point exists, hence so does bottom. -/
omit [Complete D] in
theorem bottom (M : Kit D) : ∃ z, M.Small z ∧ ∀ x, z ≤ x := by
  obtain ⟨b,hb,_⟩ := raiseSmall (M := M) (P := fun _ => False)
    (fun _ k => k.elim) (by
      constructor
      · exact fun _ k => (k (fun _ h => h.elim)).elim
      · intro ι s t d l h
        exact d.1.elim fun i => (h i (fun _ j => j.elim)).elim)
    (fun t k => (k (fun _ h => h.elim)).elim)
  obtain ⟨m,hm,u,_⟩ := infimum M.Small (fun _ h => h) hb
  exact ⟨m,hm,fun x => tr (u _ (hb.act x)) (hb.right _)⟩

theorem greatest (M : Kit D) : ∃ z, M.Small z ∧ ∀ a, M.Small a → a ≤ z := by
  obtain ⟨b,hb,min⟩ := M.bottom
  let C := {a : D // M.Small a ∧ Compact a}
  let s : C → D := Subtype.val
  have cb : Compact b := fun t _ d _ _ => d.1.elim fun i => ⟨i,min _⟩
  have d : Dir s := by
    refine ⟨⟨⟨b,hb,cb⟩⟩,fun i j => ?_⟩
    obtain ⟨z,hz,u⟩ := joins i.property.1 j.property.1 i.property.2 j.property.2
    exact ⟨⟨z,hz,u.compact i.property.2 j.property.2⟩,u.fst,u.snd⟩
  obtain ⟨z,l⟩ := sup d
  have law (i) : M.Small (s i) := i.property.1
  have e : z ⬝ z = z := by
    refine Pos.anti ((diag.lim d l).least _ (fun i => ?_))
      (l.least _ (fun i => (law i).below (l.up i) (l.up i)))
    rw [(law i).idem]
    exact l.up _
  refine ⟨z,⟨l.least _ (fun i => (law i).k),l.least _ (fun i => (law i).s),e⟩,fun a ha => ?_⟩
  apply Classical.byContradiction
  intro h
  obtain ⟨k,hk,ck,_,outside⟩ := separate ha h
  exact outside (l.up ⟨k,hk,ck⟩)

end Independent.Kit
