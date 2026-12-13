import RigidClosed

/-! Application homomorphisms out of a pointed carrier with binary cuts.

No order is required on the target. If two different source points have
the same image, a binary cut forces every point to have the image of bottom. -/
namespace Independent

universe u v

theorem constant_of_collision
    {D : Type u} [Pos D] [Action D]
    (bot : D) (least : ∀ x, bot ≤ x) (binary : Binary D)
    {X : Type v} (op : X → X → X) {f : D → X}
    (app : ∀ p x, f (p ⬝ x) = op (f p) (f x))
    {x y : D} (collision : f x = f y) (ne : x ≠ y) :
    ∀ z, f z = f bot := by
  have sep : ∀ a b, ¬ a ≤ b → f a = f b → ∀ z, f z = f bot := by
    intro a b n eq z
    obtain ⟨p,h⟩ := binary (fun t => t ≤ b) (below b) bot z (least z)
    have pa : p ⬝ a = z := by simpa only [ite_eq_right n] using h a
    have pb : p ⬝ b = bot := by simpa only [ite_eq_left rr] using h b
    exact (congrArg f pa.symm).trans (by rw [app,eq,← app,pb])
  by_cases h : x ≤ y
  · exact sep y x (fun k => ne (Pos.anti h k)) collision.symm
  · exact sep x y h collision

theorem injective_of_nonconstant
    {D : Type u} [Pos D] [Action D]
    (bot : D) (least : ∀ x, bot ≤ x) (binary : Binary D)
    {X : Type v} (op : X → X → X) {f : D → X}
    (app : ∀ p x, f (p ⬝ x) = op (f p) (f x))
    (nonconstant : ∃ a b, f a ≠ f b) :
    Function.Injective f := by
  intro x y collision
  by_cases e : x = y
  · exact e
  · obtain ⟨a, b, hab⟩ := nonconstant
    exact (hab ((constant_of_collision bot least binary op app collision e a).trans
      (constant_of_collision bot least binary op app collision e b).symm)).elim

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
  obtain ⟨a,ha⟩ := onto (mark A)
  obtain ⟨b,hb⟩ := onto (mark B)
  have ne : f a ≠ f b := by
    rw [ha,hb]
    exact separation.2.2.1
  exact rigid f (injective_of_nonconstant bottom least binary Action.ap app ⟨a,b,ne⟩) onto app

theorem bottom_idempotent : (bottom : D) ⬝ bottom = bottom :=
  (zeros bottom).mpr (.inl rfl) bottom

theorem bottom_constant_hom :
    ∀ p x : D, (fun _ : D => (bottom : D)) (p ⬝ x) =
      (fun _ : D => (bottom : D)) p ⬝ (fun _ : D => (bottom : D)) x :=
  Independent.constant_application_hom (bottom : D) bottom_idempotent

theorem bottom_constant_not_injective :
    ¬ Function.Injective (fun _ : D => (bottom : D)) :=
  Independent.constant_not_injective (bottom : D)
    ⟨mark A,mark B,separation.2.2.1⟩

end Independent.Eta.Rigid
