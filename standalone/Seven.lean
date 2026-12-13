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

universe u v

/-- Separate continuity suffices for simultaneous variation of the two arguments.
The index type can be larger than the carrier. -/
theorem joint {X : Type u} [Pos X] [Action X] {I : Type v} {p x : I → X} {a b : X}
    (ne : Nonempty I)
    (d : ∀ i j, ∃ k, p i ≤ p k ∧ x i ≤ x k ∧ p j ≤ p k ∧ x j ≤ x k)
    (l : Lim p a) (m : Lim x b) : Lim (fun i => p i ⬝ x i) (a ⬝ b) := by
  have dp : Dir p := ⟨ne,fun i j => by
    obtain ⟨k,h,_,g,_⟩ := d i j
    exact ⟨k,h,g⟩⟩
  have dx : Dir x := ⟨ne,fun i j => by
    obtain ⟨k,_,h,_,g⟩ := d i j
    exact ⟨k,h,g⟩⟩
  refine ⟨fun i => am (l.up i) (m.up i),fun y hy => ?_⟩
  apply ((Action.col b).lim dp l).least y
  intro i
  apply ((Action.row (p i)).lim dx m).least y
  intro j
  obtain ⟨k,ip,_,_,jx⟩ := d i j
  exact tr (am ip jx) (hy k)

end Independent.Seven
