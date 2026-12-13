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
variable {D : Type u} [Pos D] [Action D] (m : Interpretation D) (ρ : Nat → D)

/-- A single value at the fixed environment, with cancellation on syntax. -/
def Collapse (n : Nat) : Prop :=
    Scoped n (contextBase n) ∧
    (∀ t, Scoped n t → m.val (contextBase n) ρ ≤ m.val t ρ ∧
      m.val (.app (contextBase n) t) ρ = m.val (contextBase n) ρ) ∧
    (∀ t s, BetaEta (.app (contextBase n) t) (.app (contextBase n) s) ↔ BetaEta t s)

variable (o : (m.core ρ).Ordered) (l : (m.core ρ).Limits)
  (h : m.Bridge ρ) (tests : m.Tests ρ)
include o l h tests

theorem smallBelowVars (n) :
    (m.core ρ).Small (m.val (contextBase n) ρ) ∧
    ∀ i, i < n → m.val (contextBase n) ρ ≤ ρ i := by
  induction n with
  | zero => exact ⟨m.counter ρ o l h tests,fun _ k => (Nat.not_lt_zero _ k).elim⟩
  | succ n ih =>
    rw [contextBase,m.app,m.var]
    refine ⟨ih.1.act _,fun i k => ?_⟩
    by_cases h : i = n
    · subst i
      exact ih.1.right _
    · exact tr (ih.1.left _) (ih.2 i (by omega))

theorem collapses (n) (scope : Scoped n a) :
    m.val (contextBase n) ρ ≤ m.val a ρ ∧ m.val (.app (contextBase n) a) ρ = m.val (contextBase n) ρ := by
  obtain ⟨b,p⟩ := smallBelowVars m ρ o l h tests n
  have j := m.lower ρ o a n scope b ρ p
  rw [m.app]
  exact ⟨j,b.fix j⟩

theorem collapseOfTests (n : Nat) : Collapse m ρ n :=
  ⟨baseScoped n,fun _ p => collapses m ρ o l h tests n p,fun _ _ => keepsSyntax n⟩

/-- A small point below all supplied variables lies below the context base.
Conversely the base is itself such a point. -/
theorem greatestSmallBelow (n : Nat) {p : D} (hp : (m.core ρ).Small p) :
    p ≤ m.val (contextBase n) ρ ↔ ∀ i, i < n → p ≤ ρ i :=
  ⟨fun k i hi => tr k ((smallBelowVars m ρ o l h tests n).2 i hi),
    fun e => m.lower ρ o _ n (baseScoped n) hp ρ e⟩

end Independent.Tm

namespace Independent
open Tm
universe u
variable {D : Type u} [Pos D] [Action D] (m : Interpretation D)

def Exact (R : Tm → Tm → Prop) :=
  ∀ s t, Closed s → Closed t → ((∀ ρ, m.val s ρ = m.val t ρ) ↔ R s t)

theorem distinct : ¬ BetaEta (.app T K) (.app T I) :=
  fun h => normalPair ((keepsSyntax 0).mp h)

theorem distinctBeta : ¬ BetaConv (.app T K) (.app T I) :=
  fun h => distinct h.weaken

open Classical in
/-- Represent the two-valued functions given by closed cuts and
comparable outputs. This includes the specific counter tests. -/
def Binary (D : Type u) [Pos D] [Action D] :=
  ∀ (p : D → Prop), Lower p → ∀ a b : D, a ≤ b →
    ∃ h : D, ∀ x, h ⬝ x = if p x then a else b

variable (ρ : Nat → D)

theorem Interpretation.testsOfBinary (bin : Binary D) : m.Tests ρ :=
  fun _ ha _ n => bin _ ((m.clock ρ).safeClosed n) _ _
    (ha.below (ha.below ha.s ha.k) ha.k)

theorem Tm.collapseOfMeet (o : (m.core ρ).Ordered) (l : (m.core ρ).Limits)
    (meet : m.SelectorMeet ρ) (bin : Binary D) (n) : Collapse m ρ n :=
  collapseOfTests m ρ o l (m.ofMeet ρ o meet) (m.testsOfBinary ρ bin) n

/-- A single environment suffices for the closed exclusions. -/
theorem exclude (h : Collapse m ρ 0) : ¬ Exact m BetaConv ∧ ¬ Exact m BetaEta := by
  have eq (σ) : m.val (.app T K) σ = m.val (.app T I) σ := by
    rw [m.closed ρ (t := .app T K) (And.intro T_closed K_closed),
      m.closed ρ (t := .app T I) (And.intro T_closed I_closed)]
    exact (h.2.1 _ K_closed).2.trans (h.2.1 _ I_closed).2.symm
  have bad {R} (e : Exact m R) := (e (.app T K) (.app T I) (And.intro T_closed K_closed)
    (And.intro T_closed I_closed)).mp eq
  exact ⟨fun e => distinctBeta (bad e),fun e => distinct (bad e)⟩

end Independent
