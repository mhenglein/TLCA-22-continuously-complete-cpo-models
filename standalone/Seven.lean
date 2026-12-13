import SevenConsistency
import SevenResult

/-! An unconditional example. No ground data, test relation, existence
hypothesis or choice of representatives is required from the reader. -/
namespace Independent.Seven

def ground : Stage where
  E := Ground.E
  zero := Ground.zero
  least := Ground.least
  tests := groundTests
  finite := ⟨Ground.all,Ground.mem_all⟩
  bc := Ground.bc
  strong := Ground.strong

def exGround : Example ground where
  bad := Ground.bad
  good := Ground.good
  bm := Ground.badMono
  gm := Ground.goodMono
  breaks := Ground.badFails
  preserves := Ground.goodKeep
  small := Ground.badSmall
  same := Ground.same
  equal := rfl
  below := Ground.goodBelow
  swap := Ground.exchange
  rigid := Ground.fixed

abbrev D := Point ground
noncomputable def model : Interpretation D := (rules ground).interp

theorem separation : Sharp D model := sharp exGround

theorem inhabited : ∃ x : D, x ≠ bottom ground := nontrivial exGround

theorem precise : FiniteRange.SmallMaps 6 D ∧ ¬ FiniteRange.SmallMaps 7 D :=
  ⟨(small ground).2, fun h => missing exGround
    (h _ (groundCont exGround.bm) (sevenValues exGround).1)⟩

theorem rigid (f : D → D) (onto : ∀ y, ∃ x, f x = y)
    (app : ∀ p x, f (p ⬝ x) = f p ⬝ f x) : f = id :=
  surjRigid exGround f onto app

end Independent.Seven
