import Quantitative
import FiniteControls

/-! The coherent case is sharp, in the very same rigid model as C009. -/
namespace Independent.WitnessCube

open FiniteRange Eta

variable {w : Shape}
theorem pairJoin (P : Point w → Prop)
    (pair : ∀ x, P x → ∀ y, P y → ∃ z, x ≤ z ∧ y ≤ z) :
    ∃ z, Join P z := by
  let z : Point w := {
    has t := ∃ x, P x ∧ x.has t
    good := by
      rintro t ⟨x,_,h⟩
      exact x.good h
    close := by
      rintro a b ⟨x,p,h⟩ e g
      exact ⟨x,p,x.close h e g⟩
    ok := by
      rintro a b ⟨x,p,h⟩ ⟨y,q,k⟩
      obtain ⟨u,hx,hy⟩ := pair x p y q
      exact u.ok (hx h) (hy k) }
  refine ⟨z,fun x p _ h => ⟨x,p,h⟩,?_⟩
  rintro u hu t ⟨x,p,h⟩
  exact hu x p h

theorem pairCoherent : Coherent 2 (Point w) := by
  intro A v h
  apply Classical.byContradiction
  intro no
  have pair : ∀ x, Occurs v x → ∀ y, Occurs v y → ∃ z, x ≤ z ∧ y ≤ z := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    have b : ListBound v [i,j] :=
      Classical.byContradiction fun n => no ⟨[i,j],Nat.le_refl _,n⟩
    obtain ⟨z,hz⟩ := b
    exact ⟨z,hz i (by simp),hz j (by simp)⟩
  obtain ⟨z,hz⟩ := pairJoin _ pair
  exact h ⟨z,fun i => hz.up _ ⟨i,rfl⟩⟩

theorem finiteCompact {u : List Web.Token} (g : Legal w u) : Compact (base g) := by
  intro I s x d l h
  obtain ⟨j,hj⟩ := collect d l (show Fits u x from fun t ht => h (cover g t ht))
  exact ⟨j,baseLe g hj⟩

def pointScott : Scott (Point w) where
  bot := bottom
  least := least
  bc := by
    rintro P ⟨z,h⟩
    exact pairJoin P (fun _ p _ q => ⟨z,h _ p,h _ q⟩)
  alg x := by
    let k (i : {u // Fits u x}) : Approx x :=
      ⟨part x i,finiteCompact i.property.legal,(partsLim x).up i⟩
    have d := partsDir x
    have l := partsLim x
    refine ⟨⟨d.1.elim (fun i => ⟨k i⟩),?_⟩,fun a => a.property.2,?_⟩
    · intro a b
      obtain ⟨i,ai⟩ := a.property.1 _ d l a.property.2
      obtain ⟨j,bj⟩ := b.property.1 _ d l b.property.2
      obtain ⟨t,it,jt⟩ := d.2 i j
      exact ⟨k t,tr ai it,tr bj jt⟩
    · exact fun y h => l.least y (fun i => h (k i))

theorem sharpTwo :
    Coherent 2 Eta.Rigid.D ∧ Nonempty (Scott Eta.Rigid.D) ∧
    SmallMaps 2 Eta.Rigid.D ∧ MissingCube Eta.Rigid.D 2 := by
  have two := twoInsufficient.2.1
  have r : Reflects Eta.Rigid.D := fun _ _ h => Eta.reflect h
  have c := Eta.missing (w := .chain)
  obtain ⟨j,lo,hi,wit⟩ := boundedWitness pointScott (interp.core (fun _ => bottom))
    r two pairCoherent c.1 c.2
  exact ⟨pairCoherent,⟨pointScott⟩,two,Nat.le_antisymm hi lo ▸ wit⟩

end Independent.WitnessCube
