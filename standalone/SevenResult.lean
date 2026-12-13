import SevenRigid
import SevenBind
import RigidHom

/-! All conclusions are about one application on one carrier. The finite
ground data are discharged in the final file. -/
namespace Independent.Seven

open WitnessCube FiniteRange
variable {G : Stage}

theorem binary (G : Stage) : Binary (Point G) :=
  fun P l a b le => WitnessCube.binary (fewer (by decide : 2 ≤ 6) (small G).2) P l a b le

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

theorem notTwo (e : Example G) : ¬ Coherent 2 (Point G) := by
  intro h
  have full := quantitativeModel (n := 2) (by decide) (scott G) (rules G).interp
    (reflects G) h (fewer (by decide) (small G).2)
  exact missing e (full _ (groundCont e.bm))

theorem missingUnbounded (e : Example G) : ¬ Bounded (groundMap G e.bad) :=
  fun b => missing e ((small G).1 _ (groundCont e.bm) b)

theorem comparisonSize (e : Example G) : Exactly 7 (groundMap G e.good) := by
  have same (k) : AtMost k (groundMap G e.good) ↔ AtMost k (groundMap G e.bad) := by
    constructor
    · rintro ⟨xs,h,u⟩
      exact ⟨xs,h,fun x => u.mem ((sameRange e _).mp ⟨x,rfl⟩)⟩
    rintro ⟨xs,h,u⟩
    exact ⟨xs,h,fun x => u.mem ((sameRange e _).mpr ⟨x,rfl⟩)⟩
  exact ⟨(same _).mpr (sevenValues e).1,fun k h => (sevenValues e).2 k ((same k).mp h)⟩

/-- The negative controls are part of the conclusion. -/
def Sharp (D : Type) [Pos D] [Action D] (m : Interpretation D) :=
  Complete D ∧ Nonempty (Scott D) ∧ Coherent 3 D ∧ ¬ Coherent 2 D ∧
  Reflects D ∧ (∀ p q : D, (∀ x, p ⬝ x = q ⬝ x) → p = q) ∧
  (∀ t u, Tm.BetaEta t u → ∀ ρ, m.val t ρ = m.val u ρ) ∧
  (∀ f : D → D, (∀ y, ∃ x, f x = y) → (∀ a x, f (a ⬝ x) = f a ⬝ f x) → f = id) ∧
  BoundedMaps D ∧ SmallMaps 6 D ∧ ¬ SmallMaps 7 D ∧
  ∃ f g : D → D, Cont f ∧ Cont g ∧ Exactly 7 f ∧ Exactly 7 g ∧
    ¬ Code f ∧ Code g ∧ ¬ Bounded f ∧ (∀ x, g x ≤ x) ∧
    (∀ v, Occurs f v ↔ Occurs g v) ∧
    ∀ t, Tm.Closed t → ∀ ρ, f (m.val t ρ) = g (m.val t ρ)

theorem sharp (e : Example G) : Sharp (Point G) (rules G).interp :=
  ⟨inferInstance,⟨scott G⟩,coherent G,notTwo e,reflects G,fun _ _ => extensional,
   fun _ _ h => (rules G).sound h,surjRigid e,(small G).1,(small G).2,
   fun h => missing e (h _ (groundCont e.bm) (sevenValues e).1),
   groundMap G e.bad,groundMap G e.good,groundCont e.bm,groundCont e.gm,
   sevenValues e,comparisonSize e,missing e,represented e,missingUnbounded e,
   goodBelow e,sameRange e,closedAgree e⟩

end Independent.Seven
