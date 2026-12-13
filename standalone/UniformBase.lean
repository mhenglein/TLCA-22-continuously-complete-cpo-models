import UniformFace

/-! The upper bound after removing a column omits its label and
the missing face label. Bounded joins use ordinary union. -/
namespace Independent.Uniform.Ground
open FiniteRange WitnessCube
variable {r : Nat} (h : 2 ≤ r)

theorem proper_ground {j : Fin r} {x : Fin r → E r} (hx : Rel h j x) : Proper x := by
  intro i
  rcases hx with ⟨z,hz⟩ | ⟨a,v,_,hv,hx⟩
  · exact ⟨z,fun k _ => hz k⟩
  let u : E r := ⟨fun b => b ≠ a ∧ b ≠ v i,
    ⟨a,v i,(hv.avoid i).symm,by simp,by simp⟩⟩
  refine ⟨u,fun k n => ?_⟩
  rw [hx k,atom_le]
  exact ⟨hv.avoid k,fun e => n (hv.inj e)⟩

theorem lower_ground {j : Fin r} {x y : Fin r → E r}
    (hx : Rel h j x) (hy : ∀ i, y i ≤ x i) : Rel h j y := by
  by_cases e : ∀ i, y i = x i
  · rwa [funext e]
  obtain ⟨i,ne⟩ := Classical.not_forall.mp e
  obtain ⟨z,p⟩ := proper_ground h hx i
  rcases hx with ⟨t,q⟩ | ⟨a,v,_,_,u⟩
  · exact .inl ⟨t,fun k => tr (hy k) (q k)⟩
  refine .inl ⟨z,fun k => ?_⟩
  by_cases ki : k = i
  · subst k
    intro b hb
    have l := hy i
    rw [u] at l ne
    have eq : b = v i := l _ hb
    exact (ne (Pos.anti l ((atom_le _ _ _).mpr (eq ▸ hb)))).elim
  exact tr (hy k) (p k ki)

theorem finite_ground : ∃ xs : List (E r), ∀ x, x ∈ xs := by
  obtain ⟨xs,_,_,all⟩ := enumerate (List.nodup_finRange r)
  refine ⟨(List.finRange (r+1)).flatMap (fun a => xs.map (fill a)), fun x => ?_⟩
  obtain ⟨a,_,_,ha,_⟩ := x.miss
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_finRange _,List.mem_map.mpr ⟨read a x,all _,?_⟩⟩
  apply Pos.anti (changeBelow a x)
  intro b hb
  obtain ⟨i,e⟩ := (frame a).onto b (fun e => ha (e ▸ hb))
  exact ⟨i,by change x.has (layout a i); rwa [e],e⟩

theorem bc_ground : BC (E r) := by
  intro P hp
  obtain ⟨z,hz⟩ := hp
  let w : E r := ⟨fun b => ∃ x, P x ∧ x.has b, by
    obtain ⟨a,b,ab,ha,hb⟩ := z.miss
    refine ⟨a,b,ab,?_,?_⟩
    · intro ⟨x,hx,ha'⟩
      exact ha (hz x hx a ha')
    · intro ⟨x,hx,hb'⟩
      exact hb (hz x hx b hb')⟩
  refine ⟨w,?_⟩
  constructor
  · intro x hx b hb
    exact ⟨x,hx,hb⟩
  · intro y hy b hb
    obtain ⟨x,hx,hxb⟩ := hb
    exact hy x hx b hxb

def tests : Tests r (E r) where
  rel := Rel h
  bounded := by
    intro j x hx
    exact .inl hx
  proper := proper_ground h
  lower := lower_ground h

end Independent.Uniform.Ground
