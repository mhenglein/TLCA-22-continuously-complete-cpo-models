import SevenSection

/-! Directed extrema stabilize coordinatewise. To obtain a bounded join,
join one coordinate at a time, embed, and take a directed supremum.
This does not assume that projections preserve bounded joins. -/
namespace Independent.Seven
open WitnessCube FiniteRange
variable {I D : Type} [Pos D] {G : Stage}

theorem chain {s : Nat → D} (h : ∀ n, s n ≤ s (n+1)) {n k} (le : n ≤ k) :
    s n ≤ s k :=
  above (P := fun i => s n ≤ s i) rr (fun i _ ih => tr ih (h i)) le

theorem chainDir {s : Nat → D} (h : ∀ n, s n ≤ s (n+1)) : Dir s :=
  ⟨⟨0⟩,fun i k => ⟨max i k,chain h (Nat.le_max_left i k),chain h (Nat.le_max_right i k)⟩⟩

theorem coordinate {s : I → Point G} (d : Dir s) (n : Nat) :
    ∃ i, ∀ k, (s k).get n ≤ (s i).get n := by
  apply maximum (stage G n) (v := fun i => (s i).get n)
  refine ⟨d.1,fun i k => ?_⟩
  obtain ⟨l,p,q⟩ := d.2 i k
  exact ⟨l,p n,q n⟩

theorem direct {s : I → Point G} (d : Dir s) :
    ∃ x, Lim s x ∧ ∀ n, ∃ i, x.get n = (s i).get n := by
  let k n := (coordinate d n).choose
  have m (n i) : (s i).get n ≤ (s (k n)).get n := (coordinate d n).choose_spec i
  let x : Point G := ⟨fun n => (s (k n)).get n,by
    intro n
    apply Pos.anti
    · rw [(s _).ok]; exact m _ _
    rw [← (s (k n)).ok n]
    exact (link G n).p.mono (m _ _)⟩
  exact ⟨x,⟨fun i n => m n i,fun _ h n => h (k n) n⟩,fun n => ⟨k n,rfl⟩⟩

instance : Complete (Point G) where
  sup _ d := by
    obtain ⟨x,h,_⟩ := direct d
    exact ⟨x,h⟩

theorem attained {s : I → Point G} {x} (d : Dir s) (l : Lim s x) (n : Nat) :
    ∃ i, x.get n = (s i).get n := by
  obtain ⟨y,u,e⟩ := direct d
  have eq : x = y := Pos.anti (l.least y u.up) (u.least x l.up)
  exact eq.symm ▸ e n

theorem compact (n) (x : El G n) : Compact (embed n x) := by
  intro I s y d l h
  obtain ⟨i,e⟩ := attained d l n
  exact ⟨i,adj.mpr (e ▸ adj.mp h)⟩

theorem approxDir (x : Point G) : Dir (fun n => approx n x) :=
  chainDir (fun n => increases n x)

theorem algebraic (x : Point G) :
    Dir (fun k : Approx x => k.val) ∧ Lim (fun k : Approx x => k.val) x := by
  let v := fun n => approx n x
  have dv : Dir v := approxDir x
  have lv : Lim v x := recovers x
  let part (n) : Approx x := ⟨v n,compact _ _,lv.up n⟩
  refine ⟨⟨⟨part 0⟩,?_⟩,fun k => k.property.2,fun y u => lv.least _ fun i => u (part i)⟩
  intro i j
  obtain ⟨a,h⟩ := i.property.1 _ dv lv i.property.2
  obtain ⟨b,k⟩ := j.property.1 _ dv lv j.property.2
  obtain ⟨r,s,t⟩ := dv.2 a b
  exact ⟨part r,tr h s,tr k t⟩

theorem coordinateJoin (a : I → Point G)
    (h : ∀ n, Bounded (fun i => (a i).get n)) : ∃ x, Lim a x := by
  have one n := boundedJoin (stage G n).bc (fun i => (a i).get n) (h n)
  let b n := (one n).choose
  have L n : Lim (fun i => (a i).get n) (b n) := (one n).choose_spec
  let s := fun n => embed n (b n)
  have inc : ∀ n, s n ≤ s (n+1) := by
    intro n
    apply adj.mpr
    apply (L n).least
    intro i
    change (a i).get n ≤ (embed (n+1) _).get n
    rw [← (a i).ok n,← (embed (n+1) _).ok n,split]
    exact (link G n).p.mono ((L _).up i)
  obtain ⟨x,u⟩ := sup (chainDir inc)
  exact ⟨x,fun i n => tr ((L n).up i) (adj.mp (u.up n)),
    fun _ t => u.least _ fun n => adj.mpr ((L n).least _ (fun i => t i n))⟩

def bottom (G : Stage) : Point G := embed 0 G.zero

theorem least (x : Point G) : bottom G ≤ x := adj.mpr (G.least _)

def scott (G : Stage) : Scott (Point G) where
  bot := bottom G
  least := least
  bc := by
    rintro P ⟨w,u⟩
    obtain ⟨x,v⟩ := coordinateJoin (fun i : Subtype P => i.val)
      (fun n => ⟨w.get n,fun i => u _ i.property n⟩)
    exact ⟨x,fun i h => v.up ⟨i,h⟩,fun _ q => v.least _ (fun i => q _ i.property)⟩
  alg := algebraic

theorem coherent (G : Stage) : Coherent 3 (Point G) := by
  intro J a unbounded
  apply Classical.byContradiction
  intro no
  have loc : Local a := by
    intro i j k
    have b : ListBound a [i,j,k] := Classical.byContradiction (fun h =>
      no ⟨[i,j,k],Nat.le_refl _,h⟩)
    obtain ⟨p,h⟩ := b
    exact ⟨p,h i (by simp),h j (by simp),h k (by simp)⟩
  have each (n) : Bounded (fun i => (a i).get n) := by
    apply localBound (stage G n)
    intro i j k
    obtain ⟨p,h,u,v⟩ := loc i j k
    exact ⟨p.get n,h n,u n,v n⟩
  obtain ⟨x,u⟩ := coordinateJoin a each
  exact unbounded ⟨x,u.up⟩

end Independent.Seven
