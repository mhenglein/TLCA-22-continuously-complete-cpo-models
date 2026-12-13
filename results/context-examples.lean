import Context

open Independent Independent.Tm

/-- The two-variable example in the paper. -/
example : ¬ BetaEta (app (contextBase 2) (var 0)) (app (contextBase 2) (var 1)) := by
  have fixed {a b} (n : Normal a) (p : Many a b) : b = a := by
    induction p with
    | refl => rfl
    | step r _ ih => cases n r; exact ih n
  have frozen {i y} (p : Many (var i) y) : y = var i := fixed (by intro _ r; exact r.atVar) p
  intro h
  obtain ⟨_,i,j⟩ := common ((keepsSyntax 2).mp h)
  cases (frozen i).symm.trans (frozen j)

/-- Cancellation fails for prefixes which can consume the suffix. -/
example : BetaEta (app (lam I) K) (app (lam I) I) ∧ ¬ BetaEta K I :=
  ⟨.trans (.beta (.red I K)) (.symm (.beta (.red I I))), normalPair⟩

/-- Reducible suffixes may still be convertible. -/
example : BetaEta (app T (app I K)) (app T K) :=
  (keepsSyntax 0).mpr (.beta (.red (var 0) K))

/-- Obtain both exclusions with just the restricted hypotheses in one environment. -/
example {D : Type} [Pos D] [Action D] (m : Interpretation D) (ρ : Nat → D)
    (o : (m.core ρ).Ordered) (contract : ∀ x, (m.core ρ).N x ≤ x)
    (meet : m.SelectorMeet ρ) (bin : Binary D) :
    ¬ Exact m BetaConv ∧ ¬ Exact m BetaEta :=
  exclude m ρ (collapseOfMeet m ρ o (.inr contract) meet bin 0)
