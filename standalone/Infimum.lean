import Machine
import Priority

/-! Simultaneous lower bounds for small points, including noncompact ones. -/

namespace Independent.Kit
open Action
universe u
variable {D : Type u} [Pos D] [Action D] {M : Kit D} {a b x y : D}

/-- Diagonal fixed point preserving every applicable lower constraint. -/
theorem diagonal (M : Kit D) {f : D → D} (cf : Cont f) :
    ∃ z, z = f z ∧ ∀ a, M.Small a → (∀ x, a ⬝ x ≤ f x) → a ≤ z := by
  let v := M.G (fun t => f (t ⬝ t))
  have h := cf.comp diag
  refine ⟨v ⬝ v,M.beta h v,fun a ha k => ?_⟩
  have u : a ≤ v := ha.code h fun x =>
    tr ((ha.act x).below (ha.left _) (ha.square _)) (k _)
  exact ha.below u u

/-- Each lower bound is measured against the first constraint it violates.
The fallback b is itself a constraint. -/
theorem infimum (P : D → Prop) (sm : ∀ x, P x → M.Small x) (hb : P b) :
    ∃ m, M.Small m ∧ (∀ x, P x → m ≤ x) ∧
      ∀ a, M.Small a → (∀ x, P x → a ≤ x) → a ≤ m := by
  classical
  letI : Nonempty D := ⟨b⟩
  let fail (x t : D) := P t ∧ ¬ x ≤ t
  let test (x : D) := if ∃ t, fail x t then Priority.first (fail x) else b
  have ok (x) : P (test x) := by
    unfold test
    split
    · rename_i h
      exact (Priority.hits h).1
    · exact hb
  have pass (x) (u : x ≤ test x) (t) (ht : P t) : x ≤ t := by
    apply Classical.byContradiction
    intro h
    have e : ∃ v, fail x v := ⟨t,ht,h⟩
    apply (Priority.hits e).2
    simpa only [test,ite_eq_left e] using u
  have persist {x y} (h : x ≤ y) (j : ¬ x ≤ test y) : test x = test y := by
    have a : ∃ t, fail x t := ⟨_,ok y,j⟩
    have sub : Priority.Sub (fail x) (fail y) :=
      fun _ v => ⟨v.1, fun w => v.2 (tr h w)⟩
    have c : ∃ t, fail y t := ⟨_,sub a.choose_spec⟩
    simp only [test,ite_eq_left a,ite_eq_left c] at j ⊢
    exact Priority.stable sub ⟨(Priority.hits c).1,j⟩
  let f (x : D) := test x ⬝ x
  have cf : Cont f := by
    constructor
    · intro x y h
      by_cases k : x ≤ test y
      · have g := sm _ (ok x)
        exact (g.act x).below (tr (g.right _) k) (tr (g.right _) h)
      · unfold f
        rw [persist h k]
        exact am rr h
    · intro ι s x d l y hy
      by_cases k : x ≤ test x
      · apply ((row (test x)).lim d l).least y
        intro i
        have g := sm _ (ok x)
        exact tr ((g.act (s i)).below (tr (g.right _) (tr (l.up i) (pass x k _ (ok _))))
          (g.right _)) (hy i)
      · obtain ⟨i,hi⟩ := Classical.not_forall.mp fun h => k (l.least _ h)
        apply ((row (test x)).lim d l).least y
        intro j
        obtain ⟨r,m,n⟩ := d.2 i j
        have w := hy r
        unfold f at w
        rw [persist (l.up r) (fun u => hi (tr m u))] at w
        exact tr (am rr n) w
  obtain ⟨z,eq,e⟩ := M.diagonal cf
  have hz := sm _ (ok z)
  refine ⟨z,show M.Small z by rw [eq]; exact hz.act z,pass z (tr (show z ≤ f z from Eq.mp (congrArg (fun t => z ≤ t) eq) rr) (hz.left _)),
    fun a ha h => e a ha (fun x => am (h _ (ok x)) rr)⟩

/-- An upper bound in the small points suffices to get a join in the ambient D. -/
structure Join (p q z : D) : Prop where
  fst : p ≤ z
  snd : q ≤ z
  least (t : D) : p ≤ t → q ≤ t → z ≤ t

theorem bounded {p q : D} (hp : M.Small p) (hq : M.Small q)
    (hb : M.Small b) (u : p ≤ b) (v : q ≤ b) :
    ∃ z, M.Small z ∧ Join p q z := by
  obtain ⟨z,hz,f,g⟩ := infimum (fun t => M.Small t ∧ p ≤ t ∧ q ≤ t)
    (fun _ h => h.1) ⟨hb,u,v⟩
  refine ⟨z,hz,g _ hp (fun _ h => h.2.1),g _ hq (fun _ h => h.2.2),fun t a c => ?_⟩
  exact tr (f _ ⟨hb.act t,hp.below u a,hq.below v c⟩) (hb.right _)

end Independent.Kit
