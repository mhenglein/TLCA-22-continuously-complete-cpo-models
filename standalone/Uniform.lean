import UniformBase
import UniformSupport
import UniformExchange
import UniformFace
import UniformLabels
import UniformResult

/-! One model for each arity, with every ground hypothesis discharged. -/
namespace Independent.Uniform
open FiniteRange WitnessCube
variable {r : Nat}

namespace Ground

def base (h : 2 ≤ r) : Stage r where
  two := h
  E := E r
  zero := zero h
  least := least h
  tests := tests h
  finite := finite_ground
  bc := bc_ground
  strong j _ x := supportStrong h j x

def data (h : 2 ≤ r) : Example (base h) where
  bad := changeFace 0 (Fin.last r)
  good := changeFace (Fin.last r) (Fin.last r)
  bm := changeMono _ _
  gm := changeMono _ _
  breaks := changeFails h
  preserves := fun _ _ t => (tests h).lower t (fun _ => changeBelow _ _)
  small := changeSize _ _
  same v := (changeRange 0 _ v).trans (changeRange _ _ v).symm
  equal := (changeZero h _ _).trans (changeZero h _ _).symm
  below := changeBelow _
  swap := exchange h (tests h) rfl
  rigid := rigid h

end Ground

abbrev D (h : 2 ≤ r) := Point (Ground.base h)

noncomputable def model (h : 2 ≤ r) : Interpretation (D h) :=
  (rules (Ground.base h)).interp

theorem separation (r : Nat) (h : 2 ≤ r) : Sharp r (D h) (model h) :=
  sharp (Ground.data h)

theorem inhabited (h : 2 ≤ r) : ∃ x : D h, x ≠ bottom (Ground.base h) :=
  nontrivial (Ground.data h)

theorem threshold (h : 2 ≤ r) :
    SmallMaps (2^r - 2) (D h) ∧ ¬ SmallMaps (2^r - 1) (D h) :=
  ⟨(small (Ground.base h)).2,fun f => missing (Ground.data h)
    (f _ (groundCont (Ground.data h).bm) (exactValues (Ground.data h)).1)⟩

theorem three : SmallMaps 2 (D (r := 2) (by decide)) ∧
    ¬ SmallMaps 3 (D (r := 2) (by decide)) := threshold (r := 2) (by decide)

theorem seven : SmallMaps 6 (D (r := 3) (by decide)) ∧
    ¬ SmallMaps 7 (D (r := 3) (by decide)) := threshold (r := 3) (by decide)

theorem fifteen : SmallMaps 14 (D (r := 4) (by decide)) ∧
    ¬ SmallMaps 15 (D (r := 4) (by decide)) := threshold (r := 4) (by decide)

end Independent.Uniform
