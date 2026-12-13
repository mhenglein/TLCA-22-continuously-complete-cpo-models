import Std

/-! The arithmetic in the rank-six count. Each input inequality is a hypothesis.
This file does not assume or prove their validity for an arbitrary table. -/
namespace PrivateBound

/-- Variables count labels, two exceptional types of labels, two classes of
pair outputs, the excess weight, and the cumulative counts through sizes
three and four. No input is assumed to be realized by a table. -/
structure Profile (m t h M L E P N : Nat) : Prop where
  lo : 8 ≤ m
  hi : m ≤ 15
  disjoint : t + h ≤ m
  small : 3*t + 7*h ≤ (m-6)*E
  other : 3*m + 2*t + 4*h + E ≤ (m-5)*L
  allPairs : 6*m + h + E ≤ (m-6)*M + (m-5)*L + t
  short : 15*m + (M + 2*L + E) ≤ (m-3)*P
  long : 26*m + (M + 2*L + E) + P ≤ (m-2)*N + t + 2*h

/-- The final lower bound conditional on the incidence inequalities. -/
theorem sixty {m t h M L E P N : Nat} (a : Profile m t h M L E P N) :
    60 ≤ 2*m + 1 + N := by
  obtain ⟨lo,hi,disjoint,small,other,allPairs,short,long⟩ := a
  by_cases ten : m = 10
  · subst m
    have charge : 390 + 22*(t + 3*h) ≤ 20*(M + 2*L + E) := by omega
    have integral : 20 + t + 2*h ≤ M + 2*L + E := by omega
    have shortCount : 25 ≤ P := by omega
    omega
  have cases : m = 8 ∨ m = 9 ∨ m = 11 ∨
      m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

/-- The inequalities alone allow 60. This is no existence claim for a table. -/
theorem boundary : Profile 10 0 0 8 6 0 26 39 ∧ 2*10 + 1 + 39 = 60 := by
  constructor
  · constructor <;> decide
  · decide

end PrivateBound
