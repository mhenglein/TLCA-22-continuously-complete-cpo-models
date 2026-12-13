import Quantitative
import Glue

/-! Arity r and the set of tests have the same size. All tuple orders
are coordinatewise, throughout the finite stages and at the limit. -/
namespace Independent.Uniform
open FiniteRange WitnessCube
variable {r : Nat} {D : Type} [Pos D]

def Proper (x : Fin r → D) :=
  ∀ i, ∃ u, ∀ k, k ≠ i → x k ≤ u

structure Tests (r : Nat) (D : Type) [Pos D] where
  rel : Fin r → (Fin r → D) → Prop
  bounded : ∀ j {x}, Bounded x → rel j x
  proper : ∀ {j x}, rel j x → Proper x
  lower : ∀ {j x y}, rel j x → (∀ i, y i ≤ x i) → rel j y

def Keeps (R : Tests r D) (f : D → D) :=
  ∀ ⦃j x⦄, R.rel j x → R.rel j (fun i => f (x i))

def Strong (R : Tests r D) :=
  ∀ (j : Fin r) (I : Type) (x : I → Fin r → D),
    (∀ a : Fin r → I, ∃ u, R.rel j u ∧ ∀ k i, x (a k) i ≤ u i) →
    ∃ u, R.rel j u ∧ ∀ k i, x k i ≤ u i

structure Stage (r : Nat) where
  two : 2 ≤ r
  E : Type
  [pos : Pos E]
  zero : E
  least : ∀ x, zero ≤ x
  tests : Tests r E
  finite : ∃ xs : List E, ∀ x, x ∈ xs
  bc : BC E
  strong : Strong tests

attribute [instance] Stage.pos

structure Example (S : Stage r) where
  bad : S.E → S.E
  good : S.E → S.E
  bm : Mono bad
  gm : Mono good
  breaks : ¬ Keeps S.tests bad
  preserves : Keeps S.tests good
  small : AtMost (2^r - 1) bad
  same : ∀ v, Occurs bad v ↔ Occurs good v
  equal : bad S.zero = good S.zero
  below : ∀ x, good x ≤ x
  swap : ∀ x, x ≠ S.zero → ∃ y f, y ≠ x ∧ Mono f ∧ Keeps S.tests f ∧ f x = y ∧ f y = x
  rigid : ∀ u : S.E → S.E, (∀ y, ∃ x, u x = y) → (∀ x y, u x ≤ u y ↔ x ≤ y) →
    (∀ f : S.E → S.E, Mono f → Keeps S.tests f →
      ∃ g : S.E → S.E, Mono g ∧ Keeps S.tests g ∧ ∀ x, g (u x) = u (f x)) →
    ∀ x, u x = x

variable [Action D]
def Criterion (R : Tests r D) := ∀ f : D → D, Code f ↔ Cont f ∧ Keeps R f

structure Rules (r : Nat) (D : Type) [Pos D] [Action D] where
  R : Tests r D
  char : Criterion R
  reflects : Reflects D
  eval : ∀ ⦃j a x⦄, R.rel j a → R.rel j x → R.rel j (fun i => a i ⬝ x i)
  lift : ∀ ⦃j a⦄, Proper a →
    (∀ ⦃x⦄, R.rel j x → R.rel j (fun i => a i ⬝ x i)) → R.rel j a
  Z : D → Prop
  zApp : ∀ ⦃a x⦄, Z a → Z x → Z (a ⬝ x)
  zLam : ∀ ⦃a⦄, (∀ ⦃x⦄, Z x → Z (a ⬝ x)) → Z a

end Independent.Uniform
