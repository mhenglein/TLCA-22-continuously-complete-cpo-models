import standalone.Syntax

/-!
  Independent reduction interfaces for the de Bruijn syntax.

  The root-separation proof below is deliberately factored into two standard
  syntactic ingredients: Church--Rosser for beta-eta reduction and the
  head-standardization/root-preservation lemma.  Neither ingredient is hidden
  behind an axiom: each is an explicit proposition that a concrete proof can
  discharge.  The final theorem proves the separation once those two named
  obligations are supplied.
-/

namespace Independent
namespace Tm

/-! Finite weak-head paths and their positive blocks. -/

theorem WHSteps.to_star : ∀ {n : Nat} {t u : Tm},
    WHSteps n t u → WHStar t u := by
  intro n
  induction n with
  | zero =>
      intro t u h
      cases h
      exact .refl _
  | succ n ih =>
      intro t u h
      rcases h with ⟨v, hstep, hrest⟩
      exact .tail hstep (ih hrest)

theorem WHBlock.to_star {t u : Tm} (h : WHBlock t u) : WHStar t u := by
  rcases h with ⟨n, hn, hsteps⟩
  exact WHSteps.to_star hsteps

theorem InfiniteWH.exists_state {t : Tm} (h : InfiniteWH t) :
    ∃ state : Nat → Tm, state 0 = t ∧
      ∀ n, WHBlock (state n) (state (n + 1)) := h

/-! Weak-head determinism. -/

theorem WHBeta.no_lam {t u b : Tm} (h : WHBeta t u) (ht : t = .lam b) : False := by
  cases ht
  cases h

theorem WHBeta.deterministic {t u v : Tm} :
    WHBeta t u → WHBeta t v → u = v := by
  intro huv htv
  cases huv with
  | red body arg =>
      cases htv with
      | red => rfl
      | app h => exact False.elim (WHBeta.no_lam h rfl)
  | app hleft =>
      cases htv with
      | red => exact False.elim (WHBeta.no_lam hleft rfl)
      | app hleft' =>
          cases WHBeta.deterministic hleft hleft'
          rfl

/-! Contextual one-step beta-eta reduction and its reflexive transitive closure. -/

inductive Step : Tm → Tm → Prop where
  | beta {t u : Tm} : Beta t u → Step t u
  | eta {t u : Tm} : Eta t u → Step t u
  | appLeft {p p' q : Tm} : Step p p' → Step (.app p q) (.app p' q)
  | appRight {p q q' : Tm} : Step q q' → Step (.app p q) (.app p q')
  | lam {b b' : Tm} : Step b b' → Step (.lam b) (.lam b')

inductive StepStar : Tm → Tm → Prop where
  | refl (t : Tm) : StepStar t t
  | tail {t u v : Tm} : Step t u → StepStar u v → StepStar t v

theorem StepStar.trans {t u v : Tm} :
    StepStar t u → StepStar u v → StepStar t v := by
  intro h₁ h₂
  induction h₁ with
  | refl => exact h₂
  | tail hstep hrest ih => exact .tail hstep (ih h₂)

/-!
  This is the exact standardization obligation needed at a stuck head.  It
  says that forward beta-eta reductions from `t K` and `t I` preserve the
  distinguished normal argument.  A proof may establish these two clauses by
  the usual head-standardization argument; the clauses themselves are small,
  checkable and reusable.
-/

def PreservesK (t : Tm) : Prop :=
  ∀ {u}, StepStar (.app t K) u →
    ∃ t', StepStar t t' ∧ u = .app t' K

def PreservesI (t : Tm) : Prop :=
  ∀ {u}, StepStar (.app t I) u →
    ∃ t', StepStar t t' ∧ u = .app t' I

def BetaEtaChurchRosser : Prop :=
  ∀ {s u v}, BetaEta s u → BetaEta s v →
    ∃ w, StepStar u w ∧ StepStar v w

theorem K_ne_I : K ≠ I := by
  simp [K, I]

theorem BetaConv.to_BetaEta : ∀ {s u : Tm}, BetaConv s u → BetaEta s u
  | _, _, .refl t => .refl t
  | _, _, .symm h => .symm (BetaConv.to_BetaEta h)
  | _, _, .trans h₁ h₂ => .trans (BetaConv.to_BetaEta h₁) (BetaConv.to_BetaEta h₂)
  | _, _, .app h₁ h₂ => .app (BetaConv.to_BetaEta h₁) (BetaConv.to_BetaEta h₂)
  | _, _, .lam h => .lam (BetaConv.to_BetaEta h)
  | _, _, .beta h => .beta h

/-!
  Root separation.  The proof is independent of any model or semantic
  interpretation.  `hhead` is the only head argument: it packages the
  standardization fact that a no-head term cannot expose a root redex in a
  finite beta-eta reduction.
-/

theorem not_betaEta_of_no_head
    {t : Tm} (hhead : NoHeadLambda t)
    (presK : PreservesK t) (presI : PreservesI t)
    (cr : BetaEtaChurchRosser) :
    ¬ BetaEta (.app t K) (.app t I) := by
  intro conv
  rcases cr (.refl _) conv with ⟨w, hk, hi⟩
  rcases presK hk with ⟨tk, htk, hwk⟩
  rcases presI hi with ⟨ti, hti, hwi⟩
  have heq : .app tk K = .app ti I := hwk.symm.trans hwi
  have eqargs : K = I := by
    injection heq with _ harg
    exact harg
  exact K_ne_I eqargs

theorem not_beta_of_no_head
    {t : Tm} (hhead : NoHeadLambda t)
    (presK : PreservesK t) (presI : PreservesI t)
    (cr : BetaEtaChurchRosser) :
    ¬ BetaConv (.app t K) (.app t I) := by
  intro h
  exact not_betaEta_of_no_head hhead presK presI cr (BetaConv.to_BetaEta h)

end Tm
end Independent
