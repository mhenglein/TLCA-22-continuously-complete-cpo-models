import Std

/-!
  A small, independent de Bruijn presentation of untyped lambda terms.

  This file intentionally has no dependency on the repository's semantic
  development.  The zero-based operations below are total on raw syntax; the
  `Scoped` predicate records the usual well-scoped fragment.
-/

namespace Independent

inductive Tm where
  | var (index : Nat)
  | app (fn arg : Tm)
  | lam (body : Tm)
  deriving DecidableEq, Repr

namespace Tm

/-! A variable is free when its de Bruijn index reaches the current binder. -/

def Free (index : Nat) : Tm → Prop
  | .var j => index = j
  | .app p q => Free index p ∨ Free index q
  | .lam b => Free (index + 1) b

def Scoped : Nat → Tm → Prop
  | n, .var i => i < n
  | n, .app p q => Scoped n p ∧ Scoped n q
  | n, .lam b => Scoped (n + 1) b

def Closed (t : Tm) : Prop := Scoped 0 t

/-! Lift all variables at or above `cutoff` by one. -/

def shift (cutoff : Nat) : Tm → Tm
  | .var i => .var (if cutoff ≤ i then i + 1 else i)
  | .app p q => .app (shift cutoff p) (shift cutoff q)
  | .lam b => .lam (shift (cutoff + 1) b)

def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => ρ i + 1

/-! Capture-avoiding simultaneous renaming. -/

def rename (ρ : Nat → Nat) : Tm → Tm
  | .var i => .var (ρ i)
  | .app p q => .app (rename ρ p) (rename ρ q)
  | .lam b => .lam (rename (liftRen ρ) b)

def liftSubst (σ : Nat → Tm) : Nat → Tm
  | 0 => .var 0
  | i + 1 => shift 0 (σ i)

/-! Capture-avoiding simultaneous substitution. -/

def subst (σ : Nat → Tm) : Tm → Tm
  | .var i => σ i
  | .app p q => .app (subst σ p) (subst σ q)
  | .lam b => .lam (subst (liftSubst σ) b)

def substTop (arg body : Tm) : Tm :=
  subst (fun
    | 0 => arg
    | i + 1 => .var i) body

theorem not_free_shift : ∀ (cutoff : Nat) (t : Tm),
    ¬ Free cutoff (shift cutoff t) := by
  intro cutoff t
  induction t generalizing cutoff with
  | var i =>
      simp [Free, shift]
      split <;> omega
  | app p q ihp ihq => simp [Free, shift, ihp, ihq]
  | lam b ih =>
      simp [Free, shift]
      exact ih (cutoff + 1)

theorem not_free_zero_shift (t : Tm) : ¬ Free 0 (shift 0 t) :=
  not_free_shift 0 t

/-! Some standard closed terms used by the separation theorem. -/

def K : Tm := .lam (.lam (.var 1))
def I : Tm := .lam (.var 0)

/-! A one-step full beta contraction. -/

inductive Beta : Tm → Tm → Prop where
  | red (body arg : Tm) : Beta (.app (.lam body) arg) (substTop arg body)
  | appLeft {p p' q : Tm} : Beta p p' → Beta (.app p q) (.app p' q)
  | appRight {p q q' : Tm} : Beta q q' → Beta (.app p q) (.app p q')
  | lam {b b' : Tm} : Beta b b' → Beta (.lam b) (.lam b')

inductive BetaStar : Tm → Tm → Prop where
  | refl (t : Tm) : BetaStar t t
  | tail {t u v : Tm} : Beta t u → BetaStar u v → BetaStar t v

/-! Eta contraction uses the lifted body under its binder. -/

inductive Eta : Tm → Tm → Prop where
  | red (t : Tm) :
      Eta (.lam (.app (shift 0 t) (.var 0))) t

/-!
  `BetaEta` is the least equivalence and congruence containing beta and eta.
  Keeping the closure constructors explicit makes the intended conversion
  relation available without importing a rewriting library.
-/

inductive BetaEta : Tm → Tm → Prop where
  | refl (t : Tm) : BetaEta t t
  | symm {t u : Tm} : BetaEta t u → BetaEta u t
  | trans {t u v : Tm} : BetaEta t u → BetaEta u v → BetaEta t v
  | app {p p' q q' : Tm} :
      BetaEta p p' → BetaEta q q' → BetaEta (.app p q) (.app p' q')
  | lam {b b' : Tm} : BetaEta b b' → BetaEta (.lam b) (.lam b')
  | beta {t u : Tm} : Beta t u → BetaEta t u
  | eta {t u : Tm} : Eta t u → BetaEta t u

inductive BetaConv : Tm → Tm → Prop where
  | refl (t : Tm) : BetaConv t t
  | symm {t u : Tm} : BetaConv t u → BetaConv u t
  | trans {t u v : Tm} : BetaConv t u → BetaConv u v → BetaConv t v
  | app {p p' q q' : Tm} :
      BetaConv p p' → BetaConv q q' → BetaConv (.app p q) (.app p' q')
  | lam {b b' : Tm} : BetaConv b b' → BetaConv (.lam b) (.lam b')
  | beta {t u : Tm} : Beta t u → BetaConv t u

/-! Weak-head beta only follows the function spine. -/

inductive WHBeta : Tm → Tm → Prop where
  | red (body arg : Tm) :
      WHBeta (.app (.lam body) arg) (substTop arg body)
  | app {p p' q : Tm} : WHBeta p p' → WHBeta (.app p q) (.app p' q)

inductive WHStar : Tm → Tm → Prop where
  | refl (t : Tm) : WHStar t t
  | tail {t u v : Tm} : WHBeta t u → WHStar u v → WHStar t v

def ReachesLambda (t : Tm) : Prop :=
  ∃ body, WHStar t (.lam body)

def NoHeadLambda (t : Tm) : Prop := ¬ ReachesLambda t

/-!
  A block is a positive finite number of weak-head steps.  `InfiniteWH`
  records an explicit infinite sequence of such blocks and is useful for
  recursive witnesses: it is stronger and more informative than a bare
  negation of `ReachesLambda`.
-/

def WHSteps : Nat → Tm → Tm → Prop
  | 0, t, u => t = u
  | n + 1, t, u => ∃ v, WHBeta t v ∧ WHSteps n v u

def WHBlock (t u : Tm) : Prop :=
  ∃ n, 0 < n ∧ WHSteps n t u

def InfiniteWH (t : Tm) : Prop :=
  ∃ (state : Nat → Tm), state 0 = t ∧
    ∀ n, WHBlock (state n) (state (n + 1))

/-! Every constructor is respected by raw substitution and renaming. -/

@[simp] theorem rename_var (ρ : Nat → Nat) (i : Nat) :
    rename ρ (.var i) = .var (ρ i) := rfl

@[simp] theorem rename_app (ρ : Nat → Nat) (p q : Tm) :
    rename ρ (.app p q) = .app (rename ρ p) (rename ρ q) := rfl

@[simp] theorem rename_lam (ρ : Nat → Nat) (b : Tm) :
    rename ρ (.lam b) = .lam (rename (liftRen ρ) b) := rfl

@[simp] theorem subst_var (σ : Nat → Tm) (i : Nat) :
    subst σ (.var i) = σ i := rfl

@[simp] theorem subst_app (σ : Nat → Tm) (p q : Tm) :
    subst σ (.app p q) = .app (subst σ p) (subst σ q) := rfl

@[simp] theorem subst_lam (σ : Nat → Tm) (b : Tm) :
    subst σ (.lam b) = .lam (subst (liftSubst σ) b) := rfl

theorem K_closed : Closed K := by
  simp [K, Closed, Scoped]

theorem I_closed : Closed I := by
  simp [I, Closed, Scoped]

theorem WHSteps.zero (t u : Tm) (h : WHSteps 0 t u) : t = u := h

theorem WHSteps.succ {n : Nat} {t u : Tm} (h : WHSteps (n + 1) t u) :
    ∃ v, WHBeta t v ∧ WHSteps n v u := h

theorem WHStar.len {u v} (j : WHStar u v) : ∃ n, WHSteps n u v := by
  induction j with
  | refl => exact ⟨0,rfl⟩
  | tail a _ ih =>
    obtain ⟨n,l⟩ := ih
    exact ⟨n+1,_,a,l⟩

end Tm

end Independent
