import SevenLower
import Quantitative

/-! The extra condition is three-coherence of each relation, considered
as a suborder of the product. Families may be empty. -/
namespace Independent.Seven
open WitnessCube FiniteRange

variable {D : Type} [Pos D]

def Within (a b c t : D) := a ≤ t ∧ b ≤ t ∧ c ≤ t

def Strong (R : Tests D) :=
  ∀ (j : Fin 3) (I : Type) (a b c : I → D),
    (∀ i k l, ∃ x y z, R.rel j x y z ∧ Within (a i) (a k) (a l) x ∧
      Within (b i) (b k) (b l) y ∧ Within (c i) (c k) (c l) z) →
    ∃ x y z, R.rel j x y z ∧ (∀ i, a i ≤ x) ∧ (∀ i, b i ≤ y) ∧ (∀ i, c i ≤ z)

structure Stage where
  E : Type
  [pos : Pos E]
  zero : E
  least : ∀ x, zero ≤ x
  tests : Tests E
  finite : ∃ xs : List E, ∀ x, x ∈ xs
  bc : BC E
  strong : Strong tests

attribute [instance] Stage.pos

/-- Purely finite data to transfer to the limit. -/
structure Example (S : Stage) where
  bad : S.E → S.E
  good : S.E → S.E
  bm : Mono bad
  gm : Mono good
  breaks : ¬ Keeps S.tests bad
  preserves : Keeps S.tests good
  small : AtMost 7 bad
  same : ∀ v, Occurs bad v ↔ Occurs good v
  equal : bad S.zero = good S.zero
  below : ∀ x, good x ≤ x
  swap : ∀ x, x ≠ S.zero → ∃ y f, y ≠ x ∧ Mono f ∧ Keeps S.tests f ∧ f x = y ∧ f y = x
  rigid : ∀ u : S.E → S.E, (∀ y, ∃ x, u x = y) → (∀ x y, u x ≤ u y ↔ x ≤ y) →
    (∀ f : S.E → S.E, Mono f → Keeps S.tests f →
      ∃ g : S.E → S.E, Mono g ∧ Keeps S.tests g ∧ ∀ x, g (u x) = u (f x)) →
    ∀ x, u x = x

/-- A semantic test for interpreting binders. The last predicate will
only be used to compare the two rows on closed inputs. -/
structure Rules (D : Type) [Pos D] [Action D] where
  R : Tests D
  char : Criterion R
  reflects : Reflects D
  eval : ∀ ⦃j a b c x y z⦄, R.rel j a b c → R.rel j x y z →
    R.rel j (a ⬝ x) (b ⬝ y) (c ⬝ z)
  lift : ∀ ⦃j a b c⦄, Pair a b → Pair a c → Pair b c →
    (∀ ⦃x y z⦄, R.rel j x y z → R.rel j (a ⬝ x) (b ⬝ y) (c ⬝ z)) → R.rel j a b c
  Z : D → Prop
  zApp : ∀ ⦃a x⦄, Z a → Z x → Z (a ⬝ x)
  zLam : ∀ ⦃a⦄, (∀ ⦃x⦄, Z x → Z (a ⬝ x)) → Z a

end Independent.Seven
