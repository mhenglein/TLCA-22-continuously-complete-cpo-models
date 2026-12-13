import UniformArrow

/-! Elementary finiteness arguments. The limit proof needs attainment of
a directed supremum in each coordinate. It never enumerates a higher stage. -/
namespace Independent.Uniform
variable {r : Nat}
open Classical
variable {S : Stage r} {I D : Type} [Pos D]

private theorem tables (S : Stage r) (xs : List S.E) :
    ∃ l : List (S.E → S.E), ∀ f : S.E → S.E, ∃ g, g ∈ l ∧ ∀ x, x ∈ xs → f x = g x := by
  induction xs with
  | nil => exact ⟨[fun _ => S.zero],fun _ => ⟨_,List.mem_cons_self,by simp⟩⟩
  | cons a xs ih =>
    obtain ⟨l,hl⟩ := ih
    obtain ⟨ys,hy⟩ := S.finite
    let set := fun (g : S.E → S.E) (v x : S.E) => if x = a then v else g x
    refine ⟨l.flatMap (fun g => ys.map (set g)),fun f => ?_⟩
    obtain ⟨g,hg,c⟩ := hl f
    refine ⟨set g (f a),List.mem_flatMap.mpr ⟨g,hg,List.mem_map_of_mem (hy _)⟩,?_⟩
    intro x m
    unfold set
    split
    · rename_i e; rw [e]
    · exact c x ((List.mem_cons.mp m).resolve_left (by assumption))

theorem Arrow.finite (S : Stage r) : ∃ l : List (Arrow S), ∀ a, a ∈ l := by
  obtain ⟨xs,hx⟩ := S.finite
  obtain ⟨l,h⟩ := tables S xs
  let mk := fun f : S.E → S.E =>
    if r : Mono f ∧ Keeps S.tests f then Arrow.mk f r.1 r.2 else Arrow.const S.zero
  refine ⟨l.map mk,fun a => ?_⟩
  obtain ⟨g,m,e⟩ := h a.run
  have eq : a.run = g := funext fun x => e x (hx x)
  subst g
  refine List.mem_map.mpr ⟨_,m,?_⟩
  unfold mk
  rw [dite_eq_left (And.intro a.mono a.keeps)]

def Stage.next (S : Stage r) : Stage r where
  two := S.two
  E := Arrow S
  zero := Arrow.const S.zero
  least _ _ := S.least _
  tests := Arrow.tests S
  finite := Arrow.finite S
  bc := Arrow.bc S
  strong := Arrow.strong S

private theorem finiteMax {v : I → D} (d : Dir v) (xs : List D) :
    ∃ i, ∀ k, v k ∈ xs → v k ≤ v i := by
  induction xs with
  | nil => obtain ⟨i⟩ := d.1; exact ⟨i,by simp⟩
  | cons a xs ih =>
    obtain ⟨i,u⟩ := ih
    by_cases h : ∃ k, v k = a
    · obtain ⟨k,rfl⟩ := h
      obtain ⟨m,b,c⟩ := d.2 i k
      refine ⟨m,fun j hj => ?_⟩
      rcases List.mem_cons.mp hj with e | e
      · rw [e]; exact c
      · exact tr (u _ e) b
    exact ⟨i,fun j hj => u j ((List.mem_cons.mp hj).resolve_left (fun e => h ⟨j,e⟩))⟩

theorem maximum (S : Stage r) {v : I → S.E} (d : Dir v) : ∃ i, ∀ k, v k ≤ v i := by
  obtain ⟨xs,hx⟩ := S.finite
  obtain ⟨i,u⟩ := finiteMax d xs
  exact ⟨i,fun k => u k (hx _)⟩

end Independent.Uniform
