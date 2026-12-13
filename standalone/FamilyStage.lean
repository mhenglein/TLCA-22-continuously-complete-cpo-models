import FamilyComplex
import UniformArrow

/-! Adapt the finite-stage construction of C013 to one test, with face
bounds in place of all codimension-one bounds. No coherence is assumed. -/
namespace Independent.Family
open FiniteRange WitnessCube
variable {r : Nat} {K : Complex r} {D : Type} [Pos D]

structure Tests {r : Nat} (K : Complex r) (D : Type) [Pos D] where
  rel : (Fin r → D) → Prop
  bounded : ∀ {x}, Bounded x → rel x
  faces : ∀ {x}, rel x → K.Admissible x
  lower : ∀ {x y}, rel x → (∀ i, y i ≤ x i) → rel y

def Keeps (R : Tests K D) (f : D → D) :=
  ∀ ⦃x⦄, R.rel x → R.rel (fun i => f (x i))

structure Stage {r : Nat} (K : Complex r) where
  E : Type
  [pos : Pos E]
  zero : E
  least : ∀ x, zero ≤ x
  tests : Tests K E
  finite : ∃ xs : List E, ∀ x, x ∈ xs
  bc : BC E

attribute [instance] Stage.pos

variable [Action D]
def Criterion (R : Tests K D) := ∀ f : D → D, Code f ↔ Cont f ∧ Keeps R f

structure Rules {r : Nat} (K : Complex r) (D : Type) [Pos D] [Action D] where
  R : Tests K D
  char : Criterion R
  reflects : Reflects D
  eval : ∀ ⦃a x⦄, R.rel a → R.rel x → R.rel (fun i => a i ⬝ x i)
  lift : ∀ ⦃a⦄, K.Admissible a →
    (∀ ⦃x⦄, R.rel x → R.rel (fun i => a i ⬝ x i)) → R.rel a

end Independent.Family
