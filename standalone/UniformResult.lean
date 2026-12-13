import UniformRigid
import UniformBind
import UniformSound
import RigidHom

/-! All conclusions are about one application on one carrier. The finite
ground data are discharged in the final file. -/
namespace Independent.Uniform
variable {r : Nat}

open WitnessCube FiniteRange
variable {G : Stage r}

theorem binary (G : Stage r) : Binary (Point G) :=
  fun P l a b le => WitnessCube.binary (twoValues G) P l a b le

theorem surjRigid (e : Example G) (f : Point G → Point G)
    (onto : ∀ y, ∃ x, f x = y) (app : ∀ a x, f (a ⬝ x) = f a ⬝ f x) : f = id := by
  obtain ⟨z,hz⟩ := nontrivial e
  obtain ⟨x,hx⟩ := onto z
  obtain ⟨y,hy⟩ := onto (bottom G)
  have ne : f x ≠ f y := by rw [hx,hy]; exact hz
  have inj := injective_of_nonconstant _ least (binary G) Action.ap app ⟨x,y,ne⟩
  exact Auto.rigid (f := f) ⟨inj,onto,app⟩ e

theorem closedAgree (e : Example G) (t : Tm) (h : Tm.Closed t) (ρ : Nat → Point G) :
    groundMap G e.bad ((rules G).interp.val t ρ) =
      groundMap G e.good ((rules G).interp.val t ρ) :=
  safeAgree e ((rules G).closed t h ρ)

theorem exactCoherence (e : Example G) (k) (lt : k < r) : ¬ Coherent k (Point G) := by
  intro h
  obtain ⟨j,_,le,w⟩ := boundedWitness (scott G) ((rules G).interp.core (fun _ => bottom G))
    (reflects G) (twoValues G) h (groundCont e.bm) (missing e)
  have p : 2^k < 2^r := Nat.pow_lt_pow_right (by decide : 1 < 2) lt
  have := powTwo G.two
  exact missingAt w le (fewer (by omega) (small G).2)

theorem missingUnbounded (e : Example G) : ¬ Bounded (groundMap G e.bad) :=
  fun b => missing e ((small G).1 _ (groundCont e.bm) b)

theorem comparisonSize (e : Example G) : Exactly (2^r - 1) (groundMap G e.good) := by
  have same (k) : AtMost k (groundMap G e.good) ↔ AtMost k (groundMap G e.bad) := by
    constructor
    · rintro ⟨xs,h,u⟩
      exact ⟨xs,h,fun x => u.mem ((sameRange e _).mp ⟨x,rfl⟩)⟩
    rintro ⟨xs,h,u⟩
    exact ⟨xs,h,fun x => u.mem ((sameRange e _).mpr ⟨x,rfl⟩)⟩
  exact ⟨(same _).mpr (exactValues e).1,fun k h => (exactValues e).2 k ((same k).mp h)⟩

/-- The negative controls are part of the conclusion. -/
def Sharp (r : Nat) (D : Type) [Pos D] [Action D] (m : Interpretation D) :=
  Complete D ∧ Nonempty (Scott D) ∧ Coherent r D ∧ (∀ k, k < r → ¬ Coherent k D) ∧
  Reflects D ∧ (∀ p q : D, (∀ x, p ⬝ x = q ⬝ x) → p = q) ∧
  (∀ t u, Tm.BetaEta t u → ∀ ρ, m.val t ρ = m.val u ρ) ∧
  (∀ f : D → D, (∀ y, ∃ x, f x = y) → (∀ a x, f (a ⬝ x) = f a ⬝ f x) → f = id) ∧
  BoundedMaps D ∧ SmallMaps (2^r - 2) D ∧ ¬ SmallMaps (2^r - 1) D ∧
  ∃ f g : D → D, Cont f ∧ Cont g ∧ Exactly (2^r - 1) f ∧ Exactly (2^r - 1) g ∧
    ¬ Code f ∧ Code g ∧ ¬ Bounded f ∧ (∀ x, g x ≤ x) ∧
    (∀ v, Occurs f v ↔ Occurs g v) ∧
    ∀ t, Tm.Closed t → ∀ ρ, f (m.val t ρ) = g (m.val t ρ)

theorem sharp (e : Example G) : Sharp r (Point G) (rules G).interp :=
  ⟨inferInstance,⟨scott G⟩,coherent G,exactCoherence e,reflects G,fun _ _ => extensional,
   fun _ _ h => sound _ (reflects G) h,surjRigid e,(small G).1,(small G).2,
   fun h => missing e (h _ (groundCont e.bm) (exactValues e).1),
   groundMap G e.bad,groundMap G e.good,groundCont e.bm,groundCont e.gm,
   exactValues e,comparisonSize e,missing e,represented e,missingUnbounded e,
   goodBelow e,sameRange e,closedAgree e⟩

end Independent.Uniform
