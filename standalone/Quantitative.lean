import WitnessCube

/-! Tests for full representation. Coherence controls the number of triggers
needed for a missing transfer, even when compact elements are uncountable. -/
namespace Independent.WitnessCube
open FiniteRange
universe u
variable {D : Type u} [Pos D]

/-- Every unbounded family contains an unbounded subfamily of at most n
members. Repetitions in the list give no advantage. -/
def Coherent (n : Nat) (D : Type u) [Pos D] :=
  ∀ (A : Type u) (v : A → D), ¬ Bounded v →
    ∃ xs : List A, xs.length ≤ n ∧ ¬ ListBound v xs

variable [Action D]

def Full (D : Type u) [Pos D] [Action D] :=
  ∀ f : D → D, Cont f → Code f

theorem fewer {m n : Nat} (h : m ≤ n) (sm : SmallMaps n D) : SmallMaps m D := by
  rintro f c ⟨l,hz,hl⟩
  exact sm f c ⟨l,Nat.le_trans hz h,hl⟩

theorem missingAt {r n : Nat} (w : MissingCube D r) (le : r ≤ n) :
    ¬ SmallMaps (2 ^ n - 1) D := by
  obtain ⟨A,t,a,b,_,_,c,ex,no⟩ := w
  intro sm
  have h : 2^r - 1 ≤ 2^n - 1 := Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) le) _
  exact no (fewer h sm _ c ex.1)

theorem boundedWitness {n : Nat} (s : Scott D) (M : Core D) (r : Reflects D)
    (two : SmallMaps 2 D) (co : Coherent n D) {f : D → D} (c : Cont f)
    (no : ¬ Code f) : ∃ j, 2 ≤ j ∧ j ≤ n ∧ MissingCube D j := by
  have u : ¬ Bounded (Step.point (s := s) (f := f)) :=
    fun h => no (ofUpper M r two c h)
  obtain ⟨xs,sz,h⟩ := co _ _ u
  obtain ⟨j,hj,k,w⟩ := fromList M r c xs h
  exact ⟨j,hj,Nat.le_trans k sz,w⟩

/-- The quantitative theorem does not need directed completeness separately:
coherence already gives the finite obstruction. -/
theorem quantitative {n : Nat} (hn : 2 ≤ n) (s : Scott D) (M : Core D)
    (r : Reflects D) (co : Coherent n D) (sm : SmallMaps (2 ^ n - 1) D) : Full D := by
  have h : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have two : SmallMaps 2 D := fewer (by omega) sm
  intro f c
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,le,w⟩ := boundedWitness s M r two co c no
  exact missingAt w le sm

theorem quantitativeModel [Complete D] {n : Nat} (hn : 2 ≤ n) (s : Scott D)
    (m : Interpretation D) (r : Reflects D) (co : Coherent n D)
    (sm : SmallMaps (2 ^ n - 1) D) :
    ∀ f : D → D, Cont f → ∃ p : D, ∀ x, p ⬝ x = f x :=
  quantitative hn s (m.core (fun _ => s.bot)) r co sm

theorem finiteComplete [Complete D] (s : Scott D) (M : Core D) (r : Reflects D)
    (sm : ∀ n, SmallMaps n D) : Full D := by
  intro f c
  apply Classical.byContradiction
  intro no
  obtain ⟨n,_,w⟩ := finiteWitness s M r (sm 2) c no
  exact missingAt w (Nat.le_refl n) (sm _)

/-- With the two-valued base case, it suffices to test all transfers between
split copies of the same finite truncated cube. -/
theorem cubeCriterion [Complete D] (s : Scott D) (M : Core D) (r : Reflects D)
    (two : SmallMaps 2 D) :
    Full D ↔ ∀ (A : Type u) (t : List A), t.Nodup → 2 ≤ t.length →
      ∀ a b : Copy D t, Code (transfer a b) := by
  constructor
  · exact fun full _ _ _ _ a b => full _ (transferCont a b)
  intro all f c
  apply Classical.byContradiction
  intro no
  obtain ⟨n,hn,A,t,a,b,nd,eq,_,_,bad⟩ := finiteWitness s M r two c no
  exact bad (all A t nd (eq.symm ▸ hn) a b)

end Independent.WitnessCube
