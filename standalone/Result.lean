import Context

/-! Honsell's two questions, specialization to extensional models,
and checks of the interpretation and conversion conventions. -/
namespace Independent
open Tm

universe u
variable {D : Type u} [Pos D] [Action D] (m : Model D)

def Exact (R : Tm → Tm → Prop) :=
  ∀ s t, Closed s → Closed t → ((∀ ρ, m.val s ρ = m.val t ρ) ↔ R s t)

def Extensional (D : Type u) [Pos D] [Action D] :=
  ∀ x y : D, (∀ z, x ⬝ z = y ⬝ z) → x = y

theorem Model.equation [Complete D] (ρ : Nat → D) :
    m.val (.app T K) ρ = m.val (.app T I) ρ := by
  have h := (contextCollapse m ρ 0).2.1
  exact (h _ K_closed).2.trans (h _ I_closed).2.symm

theorem distinct : ¬ BetaEta (.app T K) (.app T I) :=
  fun h => normalPair ((keepsSyntax 0).mp h)

theorem distinctBeta : ¬ BetaConv (.app T K) (.app T I) :=
  fun h => distinct h.weaken

theorem noBeta [Complete D] : ¬ Exact m BetaConv :=
  fun e => distinctBeta ((e (.app T K) (.app T I) (And.intro T_closed K_closed)
    (And.intro T_closed I_closed)).mp (fun ρ => m.equation ρ))

theorem noBetaEta [Complete D] : ¬ Exact m BetaEta :=
  fun e => distinct ((e (.app T K) (.app T I) (And.intro T_closed K_closed)
    (And.intro T_closed I_closed)).mp (fun ρ => m.equation ρ))

theorem noExtensional [Complete D] (_ : Extensional D) : ¬ Exact m BetaEta :=
  noBetaEta m

include m in
theorem pointed [Complete D] : ∃ z : D, ∀ y, z ≤ y := by
  obtain ⟨v,_⟩ := m.full _ cid
  obtain ⟨b,_,l⟩ := (m.kit (fun _ => v)).bottom
  exact ⟨b,l⟩

section Controls

local instance : Pos Unit where
  le _ _ := True
  refl _ := trivial
  trans _ _ := trivial
  anti _ _ := Subsingleton.elim _ _

local instance : Action Unit where
  ap _ _ := ()
  row _ := constC ()
  col _ := constC ()

theorem singleton : Complete Unit ∧ Nonempty (Model Unit) ∧ Extensional Unit := by
  refine ⟨⟨fun _ _ => ⟨(),fun _ => trivial,fun _ _ => trivial⟩⟩,?_,fun _ _ _ => Subsingleton.elim _ _⟩
  exact ⟨{
    val := fun _ _ => ()
    var := fun _ _ => Subsingleton.elim _ _
    app := fun _ _ _ => rfl
    beta := fun _ _ _ => rfl
    xi := fun _ _ _ _ _ => rfl
    full := fun _ _ => ⟨(),fun _ => Subsingleton.elim _ _⟩ }⟩

theorem free : ¬ Closed (.var 0) := Nat.lt_irrefl 0

theorem underBinder : BetaConv (.lam (.app I (.var 0))) I :=
  .lam (.beta (.red (.var 0) (.var 0)))

theorem etaFree : BetaEta (.lam (.app (.var 1) (.var 0))) (.var 0) :=
  .eta (.red (.var 0))

end Controls
end Independent
