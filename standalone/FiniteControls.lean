import Glue
import RigidClosed

/-! Strengthening bounded representation to two outputs adds no power.
C009 satisfies both assumptions and fails already at three. -/
namespace Independent.FiniteRange

universe u
variable {D : Type u} [Pos D] [Action D]

theorem two (bot : D) (least : ∀ x, bot ≤ x) (b : BoundedMaps D) : SmallMaps 2 D := by
  rintro f c ⟨xs,sz,h⟩
  apply b f c
  by_cases flat : ∀ x, f x = f bot
  · exact ⟨f bot,fun x => by rw [flat x]; exact rr⟩
  obtain ⟨i,hi⟩ := Classical.not_forall.mp flat
  refine ⟨f i,fun x => ?_⟩
  by_cases e : f x = f i
  · rw [e]
    exact rr
  by_cases v : f x = f bot
  · rw [v]
    exact c.mono (least i)
  have d : [f x,f i,f bot].Nodup := by simp [hi,e,v]
  have sz' : 3 ≤ xs.length := by
    apply count d
    intro y hy
    simp at hy
    rcases hy with rfl | rfl | rfl
    · exact h x
    · exact h i
    · exact h bot
  omega

open Eta Eta.Rigid Web.Label in
theorem twoInsufficient :
    BoundedMaps Eta.Rigid.D ∧ SmallMaps 2 Eta.Rigid.D ∧
    ¬ SmallMaps 3 Eta.Rigid.D ∧ ¬ SmallMaps 6 Eta.Rigid.D := by
  have b : BoundedMaps Eta.Rigid.D := by
    rintro f c ⟨z,h⟩
    exact Eta.bounded c h
  have no : ∀ n, 3 ≤ n → ¬ SmallMaps n Eta.Rigid.D := by
    intro n hn h
    apply (Eta.missing (w := .chain)).2
    apply h _ threeCont
    refine ⟨[bottom,mark A,mark C],hn,fun x => ?_⟩
    simpa only [List.mem_cons,List.not_mem_nil,or_false,mark] using threeRange x
  exact ⟨b,two bottom least b,no 3 (by decide),no 6 (by decide)⟩

end Independent.FiniteRange
