import Quantitative
import Substitution

/-! Soundness for an arbitrary interpretation with reflecting application. -/
namespace Independent.Uniform
open Tm WitnessCube
variable {D : Type} [Pos D] [Action D] (m : Interpretation D)

open Tm in
theorem renameVal (t : Tm) (q : Nat → Nat) (ρ σ : Nat → D)
    (h : ∀ i, ρ (q i) = σ i) :
    m.val (rename q t) ρ = m.val t σ := by
  induction t generalizing q ρ σ with
  | var => simp only [Tm.rename_var, m.var]; exact h _
  | app a b ih jh =>
      rw [rename_app,m.app,m.app,ih q ρ σ h,jh q ρ σ h]
  | lam a ih =>
      rw [rename_lam]
      apply m.xi
      intro d
      apply ih
      intro i
      cases i with
      | zero => rfl
      | succ i => exact h i

theorem shiftVal (t : Tm) (ρ : Nat → D) (x : D) :
    m.val (Tm.shift 0 t) (push x ρ) = m.val t ρ := by
  rw [Tm.sh]
  exact renameVal m _ _ _ _ (fun _ => rfl)

open Tm in
theorem substVal (t : Tm) (s : Nat → Tm) (ρ σ : Nat → D)
    (h : ∀ i, m.val (s i) ρ = σ i) :
    m.val (subst s t) ρ = m.val t σ := by
  induction t generalizing s ρ σ with
  | var i => rw [m.var]; exact h i
  | app a b ih jh =>
      rw [subst_app,m.app,m.app,ih s ρ σ h,jh s ρ σ h]
  | lam a ih =>
      rw [subst_lam]
      apply m.xi
      intro d
      apply ih
      intro i
      cases i with
      | zero => exact m.var _ _
      | succ i => exact (shiftVal m (s i) ρ d).trans (h i)

theorem betaVal {t u : Tm} (h : Tm.Beta t u) (ρ : Nat → D) :
    m.val t ρ = m.val u ρ := by
  induction h generalizing ρ with
  | red b a =>
      rw [m.app,m.beta,Tm.substTop]
      symm
      apply substVal m
      intro i
      cases i with
      | zero => rfl
      | succ i => exact m.var _ _
  | appLeft _ ih | appRight _ ih =>
      rw [m.app,m.app,ih]
  | lam _ ih =>
      apply m.xi
      intro d
      exact ih (push d ρ)

theorem sound (ref : Reflects D) {t u : Tm} (h : Tm.BetaEta t u) (ρ : Nat → D) :
    m.val t ρ = m.val u ρ := by
  induction h generalizing ρ with
  | refl => rfl
  | symm _ ih => exact (ih ρ).symm
  | trans _ _ ih jh => exact (ih ρ).trans (jh ρ)
  | app _ _ ih jh => rw [m.app,m.app,ih,jh]
  | lam _ ih =>
      apply m.xi
      intro x
      exact ih _
  | beta h => exact betaVal m h ρ
  | eta h =>
      cases h
      apply Pos.anti
      · apply ref
        intro x
        rw [m.beta,m.app,shiftVal m,m.var]
        exact rr
      · apply ref
        intro x
        rw [m.beta,m.app,shiftVal m,m.var]
        exact rr

end Independent.Uniform
