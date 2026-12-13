import Rigid

/-! Application homomorphisms out of a pointed carrier with binary cuts.

The source need not be the C009 carrier and the target need not have a
bottom.  A collision at two distinct source points lets a binary cut turn
any chosen target value into the same value as the source bottom. -/
namespace Independent

universe u v

theorem constant_of_collision
    {D : Type u} [Pos D] [Action D]
    (bot : D) (least : ∀ x, bot ≤ x) (binary : Binary D)
    {X : Type v} [Pos X] [Action X] {f : D → X}
    (app : ∀ p x, f (p ⬝ x) = f p ⬝ f x)
    {x y : D} (collision : f x = f y) (ne : x ≠ y) :
    ∀ z, f z = f bot := by
  by_cases hxy : x ≤ y
  · by_cases hyx : y ≤ x
    · exact (ne (Pos.anti hxy hyx)).elim
    · intro z
      obtain ⟨p, hp⟩ := binary (fun t : D => t ≤ x) (below x) bot z (least z)
      have px : p ⬝ x = bot := by
        simpa only [ite_eq_left rr] using hp x
      have py : p ⬝ y = z := by
        simpa only [ite_eq_right hyx] using hp y
      calc
        f z = f (p ⬝ y) := by rw [py]
        _ = f p ⬝ f y := app p y
        _ = f p ⬝ f x := by rw [collision]
        _ = f (p ⬝ x) := (app p x).symm
        _ = f bot := by rw [px]
  · intro z
    obtain ⟨p, hp⟩ := binary (fun t : D => t ≤ y) (below y) bot z (least z)
    have px : p ⬝ x = z := by
      simpa only [ite_eq_right hxy] using hp x
    have py : p ⬝ y = bot := by
      simpa only [ite_eq_left rr] using hp y
    calc
      f z = f (p ⬝ x) := by rw [px]
      _ = f p ⬝ f x := app p x
      _ = f p ⬝ f y := by rw [collision]
      _ = f (p ⬝ y) := (app p y).symm
      _ = f bot := by rw [py]

theorem injective_of_nonconstant
    {D : Type u} [Pos D] [Action D]
    (bot : D) (least : ∀ x, bot ≤ x) (binary : Binary D)
    {X : Type v} [Pos X] [Action X] {f : D → X}
    (app : ∀ p x, f (p ⬝ x) = f p ⬝ f x)
    (nonconstant : ∃ a b, f a ≠ f b) :
    Function.Injective f := by
  intro x y collision
  by_cases e : x = y
  · exact e
  · obtain ⟨a, b, hab⟩ := nonconstant
    exact (hab ((constant_of_collision bot least binary app collision e a).trans
      (constant_of_collision bot least binary app collision e b).symm)).elim

/- A constant map is an application homomorphism when its chosen value is
  idempotent.  This is the negative control for any unconditional injectivity
  claim. -/
theorem constant_application_hom
    {D : Type u} [Pos D] [Action D]
    {X : Type v} [Pos X] [Action X]
    (c : X) (idem : c ⬝ c = c) :
    ∀ p x : D, (fun _ : D => c) (p ⬝ x) =
      (fun _ : D => c) p ⬝ (fun _ : D => c) x := by
  intro p x
  simpa only using idem.symm

theorem constant_not_injective
    {D : Type u} {X : Type v} (c : X)
    (ne : ∃ x y : D, x ≠ y) :
    ¬ Function.Injective (fun _ : D => c) := by
  rintro h
  obtain ⟨x, y, hxy⟩ := ne
  exact hxy (h rfl)

end Independent

namespace Independent.Eta.Rigid

open Web (Label Token)
open Web.Label Web.Token

/-! In C009, surjectivity rules out the constant-map branch, then the
application-only rigidity theorem supplies the identity conclusion. -/
theorem surjective_application_endomorphism
    (f : D → D)
    (onto : ∀ y, ∃ x, f x = y)
    (app : ∀ p x, f (p ⬝ x) = f p ⬝ f x) :
    f = id := by
  have nonconstant : ∃ a b, f a ≠ f b := by
    apply Classical.byContradiction
    intro h
    have allEq : ∀ a b, f a = f b := by
      intro a b
      apply Classical.byContradiction
      intro hab
      exact h ⟨a, b, hab⟩
    obtain ⟨u, hu⟩ := onto (bottom : D)
    obtain ⟨v, hv⟩ := onto (mark A)
    have collapse : (bottom : D) = mark A :=
      hu.symm.trans ((allEq u v).trans hv)
    exact (fun h => by
      have ha : (bottom : D).has (atom A) := by
        rw [collapse]
        exact hit A
      exact ha.elim) collapse
  have inj : Function.Injective f :=
    Independent.injective_of_nonconstant
      (bot := (bottom : D))
      (least := Independent.Eta.least (w := .chain))
      (binary := Independent.Eta.binary (w := .chain)) app nonconstant
  exact rigid f inj onto app

theorem bottom_idempotent : (bottom : D) ⬝ bottom = bottom :=
  (zeros bottom).mpr (.inl rfl) bottom

theorem bottom_constant_hom :
    ∀ p x : D, (fun _ : D => (bottom : D)) (p ⬝ x) =
      (fun _ : D => (bottom : D)) p ⬝ (fun _ : D => (bottom : D)) x :=
  Independent.constant_application_hom (bottom : D) bottom_idempotent

theorem bottom_constant_not_injective :
    ¬ Function.Injective (fun _ : D => (bottom : D)) :=
  Independent.constant_not_injective (bottom : D)
    ⟨bottom, mark A, by
      intro h
      have ha : (bottom : D).has (atom A) := by
        rw [h]
        exact hit A
      exact ha.elim⟩

end Independent.Eta.Rigid
