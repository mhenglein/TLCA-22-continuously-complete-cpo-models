import SevenStage

/-! The eleven-point ground stage for A016.

The carrier is the truncated powerset of four labels: the empty set, the four
singletons, and the six pairs.  The three tests all contain bounded triples;
test `j` additionally accepts the permutations of one of the first three
three-label sets.  The omitted fourth triple is the seven-point obstruction.
-/

namespace Independent.Seven

open FiniteRange WitnessCube

inductive Label where
  | A | B | C | D
  deriving DecidableEq

namespace Ground

inductive E where
  | zero | a | b | c | d | ab | ac | ad | bc | bd | cd
  deriving DecidableEq

def order : E → E → Prop := fun x y =>
  match x, y with
  | .zero, _ => True
  | .a, .a | .a, .ab | .a, .ac | .a, .ad => True
  | .b, .b | .b, .ab | .b, .bc | .b, .bd => True
  | .c, .c | .c, .ac | .c, .bc | .c, .cd => True
  | .d, .d | .d, .ad | .d, .bd | .d, .cd => True
  | .ab, .ab | .ac, .ac | .ad, .ad | .bc, .bc | .bd, .bd | .cd, .cd => True
  | _, _ => False

theorem order_refl : ∀ x : E, order x x := by
  intro x
  cases x <;> trivial

theorem order_trans : ∀ x y z : E, order x y → order y z → order x z := by
  intro x y z h k
  cases x <;> cases y <;> cases z <;> simp_all [order]

theorem order_anti : ∀ x y : E, order x y → order y x → x = y := by
  intro x y h k
  cases x <;> cases y <;> simp_all [order]

instance : Pos E where
  le := order
  refl := order_refl
  trans := fun h k => order_trans _ _ _ h k
  anti := fun h k => order_anti _ _ h k

theorem le_order (x y : E) : x ≤ y ↔ order x y := Iff.rfl

def zero : E := .zero

theorem least (x : E) : zero ≤ x := by
  change order zero x
  cases x <;> trivial

def atom : Label → E
  | .A => .a
  | .B => .b
  | .C => .c
  | .D => .d

def pair : Label → Label → E
  | .A, .B | .B, .A => .ab
  | .A, .C | .C, .A => .ac
  | .A, .D | .D, .A => .ad
  | .B, .C | .C, .B => .bc
  | .B, .D | .D, .B => .bd
  | .C, .D | .D, .C => .cd
  | l, _ => atom l

def labels : List Label := [.A,.B,.C,.D]
def all : List E := [.zero,.a,.b,.c,.d,.ab,.ac,.ad,.bc,.bd,.cd]

theorem mem_all (x : E) : x ∈ all := by cases x <;> simp [all]

theorem atom_le_pair (l k : Label) : atom l ≤ pair l k := by
  change order (atom l) (pair l k)
  cases l <;> cases k <;> simp [atom, pair, order]

theorem atom_le_pair_right (l k : Label) : atom k ≤ pair l k := by
  change order (atom k) (pair l k)
  cases l <;> cases k <;> simp [atom, pair, order]

theorem pair_bound (l k : Label) : ∃ x, atom l ≤ x ∧ atom k ≤ x := by
  exact ⟨pair l k, atom_le_pair l k, atom_le_pair_right l k⟩

theorem atom_ne_zero (l : Label) : atom l ≠ zero := by cases l <;> simp [atom, zero]

theorem atom_inj {l k : Label} (h : atom l = atom k) : l = k := by
  cases l <;> cases k <;> simp [atom] at h ⊢

theorem atom_le_iff {l : Label} {x : E} : atom l ≤ x ↔
    x = atom l ∨ x = pair l .A ∨ x = pair l .B ∨ x = pair l .C ∨ x = pair l .D := by
  change order (atom l) x ↔ _
  cases l <;> cases x <;> simp [atom, pair, order]

theorem below_atom {l : Label} {x : E} (h : x ≤ atom l) :
    x = zero ∨ x = atom l := by
  change order x (atom l) at h
  cases l <;> cases x <;> simp [zero, atom, order] at h ⊢

theorem pair_below_atoms {a b : Label} {x y : E}
    (hx : x ≤ atom a) (hy : y ≤ atom b) : Pair x y := by
  rcases below_atom hx with rfl | rfl <;> rcases below_atom hy with rfl | rfl
  · exact ⟨zero, least _, least _⟩
  · exact ⟨atom b, least _, rr⟩
  · exact ⟨atom a, rr, least _⟩
  · exact pair_bound a b

theorem triple_zero_left {a b : Label} {x y : E}
    (hx : x ≤ atom a) (hy : y ≤ atom b) : Triple zero x y := by
  obtain ⟨p, hp, hq⟩ := pair_below_atoms hx hy
  exact ⟨p, least _, hp, hq⟩

theorem triple_zero_middle {a b : Label} {x y : E}
    (hx : x ≤ atom a) (hy : y ≤ atom b) : Triple x zero y := by
  obtain ⟨p, hp, hq⟩ := pair_below_atoms hx hy
  exact ⟨p, hp, least _, hq⟩

theorem triple_zero_right {a b : Label} {x y : E}
    (hx : x ≤ atom a) (hy : y ≤ atom b) : Triple x y zero := by
  obtain ⟨p, hp, hq⟩ := pair_below_atoms hx hy
  exact ⟨p, hp, hq, least _⟩

end Ground

def Perm (a b c : Label) (x y z : Ground.E) : Prop :=
  (x = Ground.atom a ∧ y = Ground.atom b ∧ z = Ground.atom c) ∨
  (x = Ground.atom a ∧ y = Ground.atom c ∧ z = Ground.atom b) ∨
  (x = Ground.atom b ∧ y = Ground.atom a ∧ z = Ground.atom c) ∨
  (x = Ground.atom b ∧ y = Ground.atom c ∧ z = Ground.atom a) ∨
  (x = Ground.atom c ∧ y = Ground.atom a ∧ z = Ground.atom b) ∨
  (x = Ground.atom c ∧ y = Ground.atom b ∧ z = Ground.atom a)

def triple : Fin 3 → Label × Label × Label
  | ⟨0, _⟩ => (.A, .B, .C)
  | ⟨1, _⟩ => (.A, .B, .D)
  | ⟨2, _⟩ => (.A, .C, .D)

def Special (j : Fin 3) (x y z : Ground.E) : Prop :=
  ∃ i : Fin 3, i ≤ j ∧
    let t := triple i
    Perm t.1 t.2.1 t.2.2 x y z

def groundRel (j : Fin 3) (x y z : Ground.E) : Prop :=
  Triple x y z ∨ Special j x y z

namespace Ground

theorem perm_pairs {a b c : Label} {x y z : E} (h : Perm a b c x y z) :
    Pair x y ∧ Pair x z ∧ Pair y z := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals
    exact ⟨pair_bound _ _, pair_bound _ _, pair_bound _ _⟩

theorem lower_fixed {a b c : Label} {p q r : E}
    (hp : p ≤ atom a) (hq : q ≤ atom b) (hr : r ≤ atom c) :
    Triple p q r ∨ (p = atom a ∧ q = atom b ∧ r = atom c) := by
  by_cases ep : p = atom a
  · by_cases eq : q = atom b
    · by_cases er : r = atom c
      · exact .inr ⟨ep, eq, er⟩
      · have er0 : r = zero := (below_atom hr).resolve_right er
        subst r
        exact .inl (triple_zero_right hp hq)
    · have eq0 : q = zero := (below_atom hq).resolve_right eq
      subst q
      exact .inl (triple_zero_middle hp hr)
  · have ep0 : p = zero := (below_atom hp).resolve_right ep
    subst p
    exact .inl (triple_zero_left hq hr)

theorem perm_lower {a b c : Label} {x y z p q r : E} (h : Perm a b c x y z)
    (hp : p ≤ x) (hq : q ≤ y) (hr : r ≤ z) :
    Triple p q r ∨ Perm a b c p q r := by
  rcases h with h | h | h | h | h | h
  · rcases h with ⟨hx, hy, hz⟩
    subst x; subst y; subst z
    rcases lower_fixed hp hq hr with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rcases h with ⟨hx, hy, hz⟩
    subst x; subst y; subst z
    rcases @lower_fixed a c b p q r hp hq hr with h | h
    · exact .inl h
    · exact .inr (.inr (.inl h))
  · rcases h with ⟨hx, hy, hz⟩
    subst x; subst y; subst z
    rcases @lower_fixed b a c p q r hp hq hr with h | h
    · exact .inl h
    · exact .inr (.inr (.inr (.inl h)))
  · rcases h with ⟨hx, hy, hz⟩
    subst x; subst y; subst z
    rcases @lower_fixed b c a p q r hp hq hr with h | h
    · exact .inl h
    · exact .inr (.inr (.inr (.inr (.inl h))))
  · rcases h with ⟨hx, hy, hz⟩
    subst x; subst y; subst z
    rcases @lower_fixed c a b p q r hp hq hr with h | h
    · exact .inl h
    · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
  · rcases h with ⟨hx, hy, hz⟩
    subst x; subst y; subst z
    rcases @lower_fixed c b a p q r hp hq hr with h | h
    · exact .inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

end Ground

def groundTests : Tests Ground.E where
  rel := groundRel
  bounded := by
    intro _ _ _ _ h
    exact .inl h
  pairs := by
    intro _ _ _ _ h
    rcases h with h | h
    · obtain ⟨p, hp, hq, hr⟩ := h
      exact ⟨⟨p, hp, hq⟩, ⟨p, hp, hr⟩, ⟨p, hq, hr⟩⟩
    · obtain ⟨i, hi, h⟩ := h
      exact Ground.perm_pairs h
  lower := by
    intro _ _ _ _ _ _ _ h hp hq hr
    rcases h with h | h
    · obtain ⟨u, hx, hy, hz⟩ := h
      exact .inl ⟨u, tr hp hx, tr hq hy, tr hr hz⟩
    · obtain ⟨i, hi, hperm⟩ := h
      rcases Ground.perm_lower hperm hp hq hr with h | h
      · exact .inl h
      · exact .inr ⟨i, hi, h⟩

end Independent.Seven
