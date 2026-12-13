import SevenStage
import Substitution

/-! Interpretation for the ternary binder rules in `SevenStage`.

The representative supplied by `Criterion` is not chosen continuously.  This
file records the useful replacement: `reflects` makes every choice of a row
representative monotone in the represented map, and the same pointwise test
proves its continuity.  The extra pair-bound invariant is what allows `lift`
to be used at an abstraction.
-/

namespace Independent.Seven

open Action Tm

variable {D : Type} [Pos D] [Action D]

noncomputable def Rules.code (r : Rules D) (f : D → D) (c : Cont f)
    (k : Keeps r.R f) : D :=
  Classical.choose ((r.char f).mpr ⟨c,k⟩)

theorem Rules.code_app (r : Rules D) (f : D → D) (c : Cont f)
    (k : Keeps r.R f) (x : D) : r.code f c k ⬝ x = f x := by
  exact (Classical.choose_spec ((r.char f).mpr ⟨c,k⟩)) x

theorem Rules.code_mono (r : Rules D) {f g : D → D}
    (cf : Cont f) (kf : Keeps r.R f) (cg : Cont g) (kg : Keeps r.R g)
    (h : ∀ x, f x ≤ g x) : r.code f cf kf ≤ r.code g cg kg := by
  apply r.reflects
  intro x
  rw [r.code_app,r.code_app]
  exact h x

theorem Rules.code_eq (r : Rules D) {f g : D → D}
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

structure Meaning (r : Rules D) where
  val : (Nat → D) → D
  /-- Varying every environment coordinate continuously varies the value. -/
  vary (σ : D → Nat → D) : (∀ i, Cont (fun x => σ x i)) →
    Cont (fun x => val (σ x))
  /-- Pointwise order of environments implies order of values. -/
  mono {ρ σ : Nat → D} : (∀ i, ρ i ≤ σ i) → val ρ ≤ val σ
  /-- Pairwise bounded environments have pairwise bounded values. -/
  pair {ρ σ : Nat → D} : (∀ i, Pair (ρ i) (σ i)) → Pair (val ρ) (val σ)
  /-- Related environments have related values. -/
  resp {j : Fin 3} {ρ σ τ : Nat → D} :
    (∀ i, r.R.rel j (ρ i) (σ i) (τ i)) →
      r.R.rel j (val ρ) (val σ) (val τ)

namespace Rules

variable (r : Rules D)

def body (b : Meaning r) (ρ : Nat → D) : D → D :=
  fun x => b.val (push x ρ)

theorem body_cont (b : Meaning r) (ρ : Nat → D) : Cont (r.body b ρ) := by
  apply b.vary (fun _ => push _ ρ)
  intro i
  cases i with
  | zero => exact cid
  | succ i => exact constC _

theorem body_keep (b : Meaning r) (ρ : Nat → D) : Keeps r.R (r.body b ρ) := by
  intro j x y z h
  apply b.resp
  intro i
  cases i with
  | zero => exact h
  | succ i =>
      apply r.R.bounded j
      exact ⟨ρ i, rr, rr, rr⟩

noncomputable def abstraction (b : Meaning r) (ρ : Nat → D) : D :=
  r.code (r.body b ρ) (r.body_cont b ρ) (r.body_keep b ρ)

theorem abstraction_app (b : Meaning r) (ρ : Nat → D) (x : D) :
    r.abstraction b ρ ⬝ x = b.val (push x ρ) := by
  exact r.code_app _ _ _ _

theorem pair_code (b : Meaning r) {ρ σ : Nat → D}
    (h : ∀ i, Pair (ρ i) (σ i)) :
    Pair (r.abstraction b ρ) (r.abstraction b σ) := by
  let υ : Nat → D := fun i => Classical.choose (h i)
  have hρ : ∀ i, ρ i ≤ υ i := fun i => (Classical.choose_spec (h i)).1
  have hσ : ∀ i, σ i ≤ υ i := fun i => (Classical.choose_spec (h i)).2
  let q := r.abstraction b υ
  refine ⟨q, ?_, ?_⟩
  · apply r.reflects
    intro x
    rw [r.abstraction_app, r.abstraction_app]
    exact b.mono (fun i => by
      cases i with
      | zero => exact rr
      | succ i => exact hρ i)
  · apply r.reflects
    intro x
    rw [r.abstraction_app, r.abstraction_app]
    exact b.mono (fun i => by
      cases i with
      | zero => exact rr
      | succ i => exact hσ i)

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
  mono := by
    intro ρ σ hρ
    apply r.reflects
    intro x
    rw [r.abstraction_app, r.abstraction_app]
    exact b.mono (fun i => by
      cases i with
      | zero => exact rr
      | succ i => exact hρ i)
  pair := by
    intro ρ σ hρσ
    exact r.pair_code b hρσ
  resp := by
    intro j ρ σ τ hρστ
    apply r.lift
    · apply r.pair_code b
      intro i
      exact (r.R.pairs (hρστ i)).1
    · apply r.pair_code b
      intro i
      exact (r.R.pairs (hρστ i)).2.1
    · apply r.pair_code b
      intro i
      exact (r.R.pairs (hρστ i)).2.2
    · intro x y z hxyz
      rw [r.abstraction_app, r.abstraction_app, r.abstraction_app]
      apply b.resp
      intro i
      cases i with
      | zero => exact hxyz
      | succ i => exact hρστ i

noncomputable def meaning (r : Rules D) : Tm → Meaning r
  | .var i => {
      val := fun ρ => ρ i
      vary := by
        intro σ hσ
        exact hσ i
      mono := fun h => h _
      pair := fun h => h _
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
        pair := by
          intro ρ σ h
          obtain ⟨a,ha,hb⟩ := p.pair h
          obtain ⟨b,hc,hd⟩ := q.pair h
          exact ⟨a ⬝ b, am ha hc, am hb hd⟩
        resp := by
          intro j ρ σ τ h
          exact r.eval (p.resp h) (q.resp h) }
  | .lam b => absMeaning r (meaning r b)

theorem meaning_cont (r : Rules D) (t : Tm) (σ : D → Nat → D)
    (hσ : ∀ i, Cont (fun x => σ x i)) :
    Cont (fun x => (meaning r t).val (σ x)) :=
  (meaning r t).vary σ hσ

theorem meaning_mono (r : Rules D) (t : Tm) {ρ σ : Nat → D}
    (h : ∀ i, ρ i ≤ σ i) :
    (meaning r t).val ρ ≤ (meaning r t).val σ :=
  (meaning r t).mono h

theorem meaning_pair (r : Rules D) (t : Tm) {ρ σ : Nat → D}
    (h : ∀ i, Pair (ρ i) (σ i)) :
    Pair ((meaning r t).val ρ) ((meaning r t).val σ) :=
  (meaning r t).pair h

theorem meaning_related (r : Rules D) (t : Tm) {j : Fin 3}
    {ρ σ τ : Nat → D} (h : ∀ i, r.R.rel j (ρ i) (σ i) (τ i)) :
    r.R.rel j ((meaning r t).val ρ) ((meaning r t).val σ) ((meaning r t).val τ) :=
  (meaning r t).resp h

noncomputable def interp (r : Rules D) : Interpretation D where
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

theorem interp_meaning (t : Tm) :
    ((interp r).val t) = (meaning r t).val := rfl

theorem eta (ρ : Nat → D) (p : D) :
    ((interp r).core ρ).N p = p := by
  apply Pos.anti
  · apply r.reflects
    intro x
    rw [Core.n_app]
    exact rr
  · apply r.reflects
    intro x
    rw [Core.n_app]
    exact rr

theorem closed (r : Rules D) (_z : D) (_hz : r.Z _z) (t : Tm)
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

open Tm in
theorem renameVal (t : Tm) (q : Nat → Nat) (ρ σ : Nat → D)
    (h : ∀ i, ρ (q i) = σ i) :
    (interp r).val (rename q t) ρ = (interp r).val t σ := by
  induction t generalizing q ρ σ with
  | var => exact h _
  | app a b ih jh =>
      rw [rename_app,(interp r).app,(interp r).app,ih q ρ σ h,jh q ρ σ h]
  | lam a ih =>
      rw [rename_lam]
      apply (interp r).xi
      intro d
      apply ih
      intro i
      cases i with
      | zero => rfl
      | succ i => exact h i

theorem shiftVal (t : Tm) (ρ : Nat → D) (x : D) :
    (interp r).val (Tm.shift 0 t) (push x ρ) = (interp r).val t ρ := by
  rw [Tm.sh]
  exact r.renameVal _ _ _ _ (fun _ => rfl)

open Tm in
theorem substVal (t : Tm) (s : Nat → Tm) (ρ σ : Nat → D)
    (h : ∀ i, (interp r).val (s i) ρ = σ i) :
    (interp r).val (subst s t) ρ = (interp r).val t σ := by
  induction t generalizing s ρ σ with
  | var => exact h _
  | app a b ih jh =>
      rw [subst_app,(interp r).app,(interp r).app,ih s ρ σ h,jh s ρ σ h]
  | lam a ih =>
      rw [subst_lam]
      apply (interp r).xi
      intro d
      apply ih
      intro i
      cases i with
      | zero => rfl
      | succ i => exact (r.shiftVal (s i) ρ d).trans (h i)

theorem betaVal {t u : Tm} (h : Tm.Beta t u) (ρ : Nat → D) :
    (interp r).val t ρ = (interp r).val u ρ := by
  induction h generalizing ρ with
  | red b a =>
      rw [(interp r).app,(interp r).beta,Tm.substTop]
      symm
      apply r.substVal
      intro i
      cases i <;> rfl
  | appLeft _ ih | appRight _ ih =>
      rw [(interp r).app,(interp r).app,ih]
  | lam _ ih =>
      apply (interp r).xi
      intro d
      exact ih (push d ρ)

theorem sound {t u : Tm} (h : Tm.BetaEta t u) (ρ : Nat → D) :
    (interp r).val t ρ = (interp r).val u ρ := by
  induction h generalizing ρ with
  | refl => rfl
  | symm _ ih => exact (ih ρ).symm
  | trans _ _ ih jh => exact (ih ρ).trans (jh ρ)
  | app _ _ ih jh => rw [(interp r).app,(interp r).app,ih,jh]
  | lam _ ih =>
      apply (interp r).xi
      intro x
      exact ih _
  | beta h => exact r.betaVal h ρ
  | eta h =>
      cases h
      apply Pos.anti
      · apply r.reflects
        intro x
        rw [(interp r).beta,(interp r).app,r.shiftVal,(interp r).var]
        exact rr
      · apply r.reflects
        intro x
        rw [(interp r).beta,(interp r).app,r.shiftVal,(interp r).var]
        exact rr

end Rules

end Independent.Seven
