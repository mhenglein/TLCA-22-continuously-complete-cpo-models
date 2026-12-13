import UniformStage
import Substitution

/-! A single related-environment invariant suffices for abstraction.
The missing-coordinate bounds are chosen variable by variable. -/

namespace Independent.Uniform

open Action Tm

variable {n : Nat} {D : Type} [Pos D] [Action D]

noncomputable def Rules.code (r : Rules n D) (f : D → D) (c : Cont f)
    (k : Keeps r.R f) : D :=
  Classical.choose ((r.char f).mpr ⟨c,k⟩)

theorem Rules.code_app (r : Rules n D) (f : D → D) (c : Cont f)
    (k : Keeps r.R f) (x : D) : r.code f c k ⬝ x = f x := by
  exact (Classical.choose_spec ((r.char f).mpr ⟨c,k⟩)) x

theorem Rules.code_mono (r : Rules n D) {f g : D → D}
    (cf : Cont f) (kf : Keeps r.R f) (cg : Cont g) (kg : Keeps r.R g)
    (h : ∀ x, f x ≤ g x) : r.code f cf kf ≤ r.code g cg kg := by
  apply r.reflects
  intro x
  rw [r.code_app,r.code_app]
  exact h x

theorem Rules.code_eq (r : Rules n D) {f g : D → D}
    (cf : Cont f) (kf : Keeps r.R f) (cg : Cont g) (kg : Keeps r.R g)
    (h : ∀ x, f x = g x) : r.code f cf kf = r.code g cg kg := by
  apply Pos.anti
  · apply r.code_mono cf kf cg kg
    intro x
    rw [h x]
    exact rr
  · apply r.code_mono cg kg cf kf
    intro x
    rw [h x]
    exact rr

structure Meaning (r : Rules n D) where
  val : (Nat → D) → D
  /-- Varying every environment coordinate continuously varies the value. -/
  vary (σ : D → Nat → D) : (∀ i, Cont (fun x => σ x i)) →
    Cont (fun x => val (σ x))
  /-- Pointwise order of environments implies order of values. -/
  mono {ρ σ : Nat → D} : (∀ i, ρ i ≤ σ i) → val ρ ≤ val σ
  resp {j : Fin n} {ρ : Fin n → Nat → D} :
    (∀ i, r.R.rel j (fun k => ρ k i)) → r.R.rel j (fun k => val (ρ k))

namespace Rules

variable (r : Rules n D)

def body (b : Meaning r) (ρ : Nat → D) : D → D :=
  fun x => b.val (push x ρ)

theorem body_cont (b : Meaning r) (ρ : Nat → D) : Cont (r.body b ρ) := by
  apply b.vary (fun _ => push _ ρ)
  intro i
  cases i with
  | zero => exact cid
  | succ i => exact constC _

theorem body_keep (b : Meaning r) (ρ : Nat → D) : Keeps r.R (r.body b ρ) := by
  intro j x h
  apply b.resp (ρ := fun k => push (x k) ρ)
  intro i
  cases i with
  | zero => exact h
  | succ i =>
      apply r.R.bounded j
      exact ⟨ρ i,fun _ => rr⟩

noncomputable def abstraction (b : Meaning r) (ρ : Nat → D) : D :=
  r.code (r.body b ρ) (r.body_cont b ρ) (r.body_keep b ρ)

theorem abstraction_app (b : Meaning r) (ρ : Nat → D) (x : D) :
    r.abstraction b ρ ⬝ x = b.val (push x ρ) := by
  exact r.code_app _ _ _ _

theorem absMono (b : Meaning r) {ρ σ : Nat → D} (h : ∀ i, ρ i ≤ σ i) :
    r.abstraction b ρ ≤ r.abstraction b σ := by
  apply r.reflects
  intro x
  rw [r.abstraction_app, r.abstraction_app]
  exact b.mono (fun i => by
    cases i with
    | zero => exact rr
    | succ i => exact h i)

theorem properCode (b : Meaning r) {j : Fin n} {ρ : Fin n → Nat → D}
    (h : ∀ i, r.R.rel j (fun k => ρ k i)) :
    Proper (fun k => r.abstraction b (ρ k)) := by
  intro a
  have bound (i) := r.R.proper (h i) a
  let σ := fun i => (bound i).choose
  exact ⟨r.abstraction b σ,fun k ne =>
    r.absMono b (fun i => (bound i).choose_spec k ne)⟩

noncomputable def absMeaning (b : Meaning r) : Meaning r where
  val := r.abstraction b
  vary := by
    intro σ hσ
    constructor
    · intro x y xy
      apply r.reflects
      intro z
      rw [r.abstraction_app, r.abstraction_app]
      exact (b.vary (fun q => push z (σ q)) (by
        intro i
        cases i with
        | zero => exact constC _
        | succ i => exact hσ i)).mono xy
    · intro ι s x d l y hy
      apply r.reflects
      intro z
      have hz : Cont (fun q => b.val (push z (σ q))) :=
        b.vary (fun q => push z (σ q)) (by
          intro i
          cases i with
          | zero => exact constC _
          | succ i => exact hσ i)
      rw [r.abstraction_app]
      apply hz.bound s d l (y ⬝ z)
      intro i
      have hrow := am (hy i) (rr : z ≤ z)
      rw [r.abstraction_app] at hrow
      exact hrow
  mono := fun h => r.absMono b h
  resp := by
    intro j ρ hρ
    refine r.lift (r.properCode b hρ) ?_
    intro x hx
    simp only [r.abstraction_app]
    apply b.resp (ρ := fun k => push (x k) (ρ k))
    intro i
    cases i with
    | zero => exact hx
    | succ i => exact hρ i

noncomputable def meaning (r : Rules n D) : Tm → Meaning r
  | .var i => {
      val := fun ρ => ρ i
      vary := by
        intro σ hσ
        exact hσ i
      mono := fun h => h _
      resp := fun h => h _ }
  | .app t u =>
      let p := meaning r t
      let q := meaning r u
      {
        val := fun ρ => p.val ρ ⬝ q.val ρ
        vary := by
          intro σ hσ
          exact (p.vary σ hσ).ap (q.vary σ hσ)
        mono := by
          intro ρ σ h
          exact am (p.mono h) (q.mono h)
        resp := by
          intro j ρ h
          exact r.eval (p.resp h) (q.resp h) }
  | .lam b => absMeaning r (meaning r b)

noncomputable def interp (r : Rules n D) : Interpretation D where
  val t := (meaning r t).val
  var _ _ := rfl
  app _ _ _ := rfl
  beta t ρ d := r.abstraction_app (meaning r t) ρ d
  xi t u ρ σ h := by
    apply r.code_eq
    · exact r.body_cont (meaning r t) ρ
    · exact r.body_keep (meaning r t) ρ
    · exact r.body_cont (meaning r u) σ
    · exact r.body_keep (meaning r u) σ
    intro x
    exact h x

theorem closed (r : Rules n D) (t : Tm)
    (ht : Tm.Closed t) (ρ : Nat → D) : r.Z ((interp r).val t ρ) := by
  have go : ∀ (n : Nat) (t : Tm) (ρ : Nat → D), Tm.Scoped n t →
      (∀ i, i < n → r.Z (ρ i)) → r.Z ((interp r).val t ρ) := by
    intro n t ρ
    induction t generalizing n ρ with
    | var i =>
        intro h env
        exact env i h
    | app t u ihT ihU =>
        intro h env
        exact r.zApp (ihT n ρ h.1 env) (ihU n ρ h.2 env)
    | lam b ih =>
        intro h env
        apply r.zLam
        intro x hx
        rw [(interp r).beta]
        apply ih (n + 1) (push x ρ) h
        intro i hi
        cases i with
        | zero => exact hx
        | succ i => exact env i (Nat.lt_of_succ_lt_succ hi)
  apply go 0 t ρ ht
  intro i hi
  exact (Nat.not_lt_zero _ hi).elim

end Rules
end Independent.Uniform
