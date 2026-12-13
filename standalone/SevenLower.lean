import Glue

/-! A monotone map that breaks one of these ternary relations has at
least seven outputs. No joins of the three input pairs are required. -/

namespace Independent.Seven

open FiniteRange
universe u
variable {D : Type u} [Pos D]

def Pair (x y : D) := ∃ p, x ≤ p ∧ y ≤ p
def Triple (x y z : D) := ∃ p, x ≤ p ∧ y ≤ p ∧ z ≤ p

structure Tests (D : Type u) [Pos D] where
  rel : Fin 3 → D → D → D → Prop
  bounded : ∀ j {x y z}, Triple x y z → rel j x y z
  pairs : ∀ {j x y z}, rel j x y z → Pair x y ∧ Pair x z ∧ Pair y z
  lower : ∀ {j x y z a b c}, rel j x y z → a ≤ x → b ≤ y → c ≤ z → rel j a b c

def Keeps (R : Tests D) (f : D → D) :=
  ∀ ⦃j x y z⦄, R.rel j x y z → R.rel j (f x) (f y) (f z)

/-- Any choices of pair bounds work. A missing common upper bound forces
the seven values to be distinct by three order tests. -/
theorem distinct {o x y z xy xz yz : D}
    (ox : o ≤ x) (oy : o ≤ y) (oz : o ≤ z)
    (ax : x ≤ xy) (ay : y ≤ xy) (bx : x ≤ xz) (bz : z ≤ xz)
    (cy : y ≤ yz) (cz : z ≤ yz) (no : ¬ Triple x y z) :
    [o,x,y,z,xy,xz,yz].Nodup := by
  have mx : ¬ x ≤ yz := fun h => no ⟨yz,h,cy,cz⟩
  have my : ¬ y ≤ xz := fun h => no ⟨xz,bx,h,bz⟩
  have mz : ¬ z ≤ xy := fun h => no ⟨xy,ax,ay,h⟩
  have sep : ∀ {a b i j : D}, i ≤ a → b ≤ j → ¬ i ≤ j → a ≠ b :=
    fun ia bj miss e => miss (tr ia (e.symm ▸ bj))
  have lo : o ≤ yz := tr oy cy
  have lo' : o ≤ xz := tr oz bz
  have lo'' : o ≤ xy := tr ox ax
  simp [ (sep rr lo mx).symm, (sep rr lo' my).symm, (sep rr lo'' mz).symm,
    (sep ax lo mx).symm, (sep bx lo mx).symm, (sep cy lo' my).symm,
    sep rr cy mx, sep rr cz mx, (sep ay bx my).symm, (sep bz ax mz).symm,
    sep rr rr mx, sep rr bz my, (sep ax cy mx).symm, sep rr rr my,
    (sep cz ay mz).symm, sep rr rr mz, (sep bx cz mx).symm, (sep cy bz my).symm,
    sep ay rr my, sep ax rr mx, sep bx rr mx ]

theorem seven {f : D → D} (m : Mono f) (bot : D) (least : ∀ x, bot ≤ x)
    {x y z : D} (pair : Pair x y ∧ Pair x z ∧ Pair y z)
    (no : ¬ Triple (f x) (f y) (f z)) : ¬ AtMost 6 f := by
  obtain ⟨⟨a,ax,ay⟩,⟨b,bx,bz⟩,⟨c,cy,cz⟩⟩ := pair
  have h := distinct (m (least x)) (m (least y)) (m (least z))
    (m ax) (m ay) (m bx) (m bz) (m cy) (m cz) no
  rintro ⟨xs,sz,hx⟩
  have big : 7 ≤ xs.length := by
    apply count h
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> apply hx
  omega

theorem keepsSix {f : D → D} (m : Mono f) (bot : D) (least : ∀ x, bot ≤ x)
    (R : Tests D) (sz : AtMost 6 f) : Keeps R f := by
  intro j x y z h
  apply R.bounded
  exact Classical.byContradiction fun n => seven m bot least (R.pairs h) n sz

variable [Action D]

def Criterion (R : Tests D) := ∀ f : D → D, Code f ↔ Cont f ∧ Keeps R f

theorem throughSix (bot : D) (least : ∀ x, bot ≤ x) (R : Tests D) (h : Criterion R) :
    BoundedMaps D ∧ SmallMaps 6 D := by
  constructor
  · rintro f c ⟨p,u⟩
    exact (h f).mpr ⟨c,fun j x y z _ => R.bounded j ⟨p,u x,u y,u z⟩⟩
  exact fun f c sz => (h f).mpr ⟨c,keepsSix c.mono bot least R sz⟩

end Independent.Seven
