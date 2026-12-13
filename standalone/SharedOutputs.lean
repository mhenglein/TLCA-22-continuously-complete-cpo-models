import Std

/-! Two conditional steps in the count of shared outputs.
The classes and omission relation are explicit inputs. -/
namespace SharedOutputs

variable {I : Type} {A : I → Type}

/-- At class i, delete its representative. The remaining choices permit x
as a missing label. There can be several such labels. -/
structure Omissions (A : I → Type) where
  miss : (i : I) → ((j : I) → A j) → A i → Prop
  total : ∀ i f, ∃ x, miss i f x
  stable : ∀ i f g, (∀ j, j ≠ i → f j = g j) → ∀ x, miss i f x → miss i g x

namespace Omissions

variable (o : Omissions A)

/-- Simultaneously omitted representatives would give a free transversal. -/
def Simultaneous := ∃ f, ∀ i, o.miss i f (f i)

/-- The two omissions may come from different choices. -/
def Varies (i : I) :=
  ∃ f g x y, o.miss i f x ∧ o.miss i g y ∧ x ≠ y

/-- Fix representatives outside i. If no class other than i varies, one
choice at i solves all the conditions, including the one at i. -/
theorem last (f : ∀ j, A j) (i : I) (fixed : ∀ j, j ≠ i → ¬o.Varies j) :
    o.Simultaneous := by
  classical
  let a := fun j => Classical.choose (o.total j f)
  have ha (j : I) : o.miss j f (a j) := Classical.choose_spec (o.total j f)
  obtain ⟨x,hx⟩ := o.total i a
  let b : ∀ j, A j := fun j => if h : i = j then h ▸ x else a j
  have same (j : I) (h : j ≠ i) : a j = b j := by simp [b, Ne.symm h]
  refine ⟨b,fun j => ?_⟩
  by_cases h : j = i
  · subst j
    have eq : b i = x := by simp [b]
    rw [eq]
    exact o.stable i a b same x hx
  obtain ⟨y,hy⟩ := o.total j b
  have eq : a j = y := by
    apply Classical.byContradiction
    intro ne
    exact fixed j h ⟨f,b,a j,y,ha j,hy,ne⟩
  rw [← same j h, eq]
  exact hy

theorem two (f : ∀ j, A j) (no : ¬o.Simultaneous) :
    ∃ i j, i ≠ j ∧ o.Varies i ∧ o.Varies j := by
  classical
  have other (i : I) : ∃ j, j ≠ i ∧ o.Varies j := by
    apply Classical.byContradiction
    intro bad
    exact no (o.last f i fun j ne v => bad ⟨j,ne,v⟩)
  have someClass : Nonempty I := by
    apply Classical.byContradiction
    intro h
    exact no ⟨f,fun i => (h ⟨i⟩).elim⟩
  obtain ⟨i,_,hi⟩ := other (Classical.choice someClass)
  obtain ⟨j,ne,hj⟩ := other i
  exact ⟨j,i,ne,hj,hi⟩

/-- Two classes. With flip=true, matching on one side and disagreeing
on the other gives no simultaneous choice. -/
def binary (flip : Bool) : Omissions (fun _ : Bool => Bool) where
  miss i f x := x = if i && flip then !(f (!i)) else f (!i)
  total _ _ := ⟨_, rfl⟩
  stable i f g h x hx := by
    have eq := h (!i) (by cases i <;> decide)
    rw [eq] at hx
    exact hx

theorem controls : (binary false).Simultaneous ∧ ¬(binary true).Simultaneous := by
  constructor
  · exact ⟨fun _ => false, by intro i; cases i <;> rfl⟩
  rintro ⟨f,h⟩
  have h₀ : f false = f true := h false
  have h₁ : f true = !(f false) := h true
  rw [h₀] at h₁
  revert h₁
  cases f true <;> decide

end Omissions

/-- In the two narrow cases, at most one unit can be spent on short
blocks, extra endpoints and unused positions together. Counting positions
modulo the block size then forces the exact regular case. -/
theorem regular (m q loss extra unused : Nat)
    (sizes : m = 10 ∨ m = 11)
    (small : loss + extra + unused ≤ 1)
    (count : (m - 5) * q = 6 * m + loss + extra + unused) :
    loss = 0 ∧ extra = 0 ∧ unused = 0 ∧
      ((m = 10 ∧ q = 12) ∨ (m = 11 ∧ q = 11)) := by
  rcases sizes with rfl | rfl <;> omega

/-- A fixed block meets at least ten others. The two bounds on the
sum of those intersections cannot hold in the regular case. -/
theorem clash (m s : Nat) (sizes : m = 10 ∨ m = 11)
    (overlap : 10 * (m - 7) ≤ s) (degree : s = 5 * (m - 5)) : False := by
  omega

end SharedOutputs
