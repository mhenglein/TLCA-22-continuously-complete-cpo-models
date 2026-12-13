import Evaluate
import Head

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

theorem distinct : ¬ BetaEta (.app T K) (.app T I) := separation infinite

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
theorem pointed : ∃ z : D, ∀ y, z ≤ y := by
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

theorem normalPair : ¬ BetaEta K I := by
  have fixed {a b} (n : Normal a) (k : Many a b) : b = a := by
    induction k with
    | refl => rfl
    | step p _ ih => cases n p; exact ih n
  intro e
  obtain ⟨_,h,k⟩ := common e
  have eq := (fixed normK h).symm.trans (fixed normI k)
  cases eq

end Controls
end Independent
