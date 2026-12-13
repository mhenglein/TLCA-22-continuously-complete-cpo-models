import Evaluate
import Head

/-! In context n the same prefix collapses all denotations and
preserves every distinction modulo βη. -/

namespace Independent.Tm
variable {a u v : Tm}

def contextBase : Nat → Tm
  | 0 => T
  | n+1 => .app (contextBase n) (.var n)

theorem baseScoped (n) : Scoped n (contextBase n) := by
  have weak (t) (i j) (l : i ≤ j) (h : Scoped i t) : Scoped j t := by
    induction t generalizing i j with
    | var k => exact Nat.lt_of_lt_of_le h l
    | app a b ih jh =>
      change Scoped i a ∧ Scoped i b at h
      exact And.intro (ih _ _ l h.1) (jh _ _ l h.2)
    | lam _ ih => exact ih _ _ (Nat.succ_le_succ l) h
  induction n with
  | zero => exact T_closed
  | succ n ih => exact And.intro (weak _ n _ (Nat.le_succ _) ih) (Nat.lt_succ_self n)

theorem baseInfinite (n) : InfiniteWH (contextBase n) := by
  induction n with
  | zero => exact infinite
  | succ n ih =>
    obtain ⟨s,h,k⟩ := ih
    refine ⟨fun i => app (s i) (var n),congrArg (fun t => app t (var n)) h,fun j => ?_⟩
    obtain ⟨l,d,e⟩ := k j
    have lift {p q l} (v : WHSteps l p q) : WHSteps l (app p (var n)) (app q (var n)) := by
      induction l generalizing p with
      | zero => exact congrArg (fun t => app t (var n)) v
      | succ l il =>
        obtain ⟨z,a,b⟩ := WHSteps.succ v
        exact ⟨_,.app a,il b⟩
    exact ⟨l,d,lift e⟩

theorem keepsSyntax (n) : BetaEta (.app (contextBase n) u) (.app (contextBase n) v) ↔ BetaEta u v :=
  cancelHead (baseInfinite n).diverges

universe u
variable {D : Type u} [Pos D] [Action D] [Complete D] (m : Model D) (ρ : Nat → D)

theorem smallBelowVars (n) :
    (m.kit ρ).Small (m.val (contextBase n) ρ) ∧
    ∀ i, i < n → m.val (contextBase n) ρ ≤ ρ i := by
  induction n with
  | zero => exact ⟨m.counter ρ,fun _ k => (Nat.not_lt_zero _ k).elim⟩
  | succ n ih =>
    rw [contextBase,m.app,m.var]
    refine ⟨ih.1.act _,fun i k => ?_⟩
    by_cases h : i = n
    · subst i
      exact ih.1.right _
    · exact tr (ih.1.left _) (ih.2 i (by omega))

theorem collapses (n) (h : Scoped n a) :
    m.val (contextBase n) ρ ≤ m.val a ρ ∧ m.val (.app (contextBase n) a) ρ = m.val (contextBase n) ρ := by
  obtain ⟨b,l⟩ := smallBelowVars m ρ n
  have j := m.lower ρ a n h b ρ l
  rw [m.app]
  exact ⟨j,b.fix j⟩

/-- Every n-variable βη class can be distinguished syntactically inside
a single semantic class. The common value is least among n-variable
term values at this same environment, which may assign arbitrary points. -/
theorem contextCollapse (n : Nat) :
    Scoped n (contextBase n) ∧
    (∀ t, Scoped n t → m.val (contextBase n) ρ ≤ m.val t ρ ∧
      m.val (.app (contextBase n) t) ρ = m.val (contextBase n) ρ) ∧
    (∀ t s, BetaEta (.app (contextBase n) t) (.app (contextBase n) s) ↔ BetaEta t s) :=
  ⟨baseScoped n,fun _ h => collapses m ρ n h,fun _ _ => keepsSyntax n⟩

/-- A small point below all supplied variables lies below the context base.
Conversely the base is itself such a point. -/
theorem greatestSmallBelow (n : Nat) {p : D} (hp : (m.kit ρ).Small p) :
    p ≤ m.val (contextBase n) ρ ↔ ∀ i, i < n → p ≤ ρ i :=
  ⟨fun h i hi => tr h ((smallBelowVars m ρ n).2 i hi),
    fun e => m.lower ρ _ n (baseScoped n) hp ρ e⟩

end Independent.Tm
