import UniformGround

/-! A support that does not fit in a ground point covers all but at most
one label. Any related upper of its witnesses must assign one singleton to
each column. Replacing a single witness detects every extra label. -/
namespace Independent.Uniform.Ground
open FiniteRange
variable {r : Nat} {I : Type}

def Support (x : I → Fin r → E r) (b : Label r) := ∃ k i, (x k i).has b

private theorem covers {x : I → Fin r → E r}
    (no : ¬ ∃ z, ∀ k i, x k i ≤ z) : ∃ a, ∀ b, b ≠ a → Support x b := by
  by_cases h : ∃ a, ¬ Support x a
  · obtain ⟨a,p⟩ := h
    refine ⟨a,fun b ne => Classical.byContradiction fun q => ?_⟩
    exact no ⟨⟨Support x,a,b,Ne.symm ne,p,q⟩,fun k i c e => ⟨k,i,e⟩⟩
  exact ⟨0,fun b _ => Classical.byContradiction fun q => h ⟨b,q⟩⟩

private theorem notOneMiss (z : E r) (a : Label r)
    (p : ∀ b, b ≠ a → z.has b) : False := by
  obtain ⟨b,c,ne,h,k⟩ := z.miss
  by_cases e : b = a
  · subst b; exact k (p c (Ne.symm ne))
  exact h (p b e)

private theorem initial {h : 2 ≤ r} {j : Fin r} {x : I → Fin r → E r} {a : Label r}
    (all : ∀ b, b ≠ a → Support x b)
    (hyp : ∀ f : Fin r → I, ∃ u, Rel h j u ∧ ∀ k i, x (f k) i ≤ u i) :
    ∃ v, a.val ≤ j.val ∧ Frame a v ∧ ∀ i, ∃ w, (x w i).has (v i) := by
  have occ (i) := all (layout a i) ((frame a).avoid i)
  let f := fun i => (occ i).choose
  obtain ⟨u,rel,upper⟩ := hyp f
  have present (b) (ne : b ≠ a) : ∃ i, (u i).has b ∧ ∃ k, (x k i).has b := by
    obtain ⟨l,rfl⟩ := (frame a).onto b ne
    obtain ⟨i,t⟩ := (occ l).choose_spec
    exact ⟨i,upper l i _ t,_,t⟩
  rcases rel with ⟨z,p⟩|⟨c,v,l,g,e⟩
  · exact (notOneMiss z a (fun b ne => by
      obtain ⟨i,t,_⟩ := present b ne
      exact p i _ t)).elim
  have eq : c = a := Classical.byContradiction fun n => by
    obtain ⟨i,t,_⟩ := present c n
    rw [e] at t
    exact g.avoid i (Eq.symm t)
  subst c
  refine ⟨v,l,g,fun i => ?_⟩
  obtain ⟨k,t,p⟩ := present _ (g.avoid i)
  rw [e] at t
  exact (g.inj t).symm ▸ p

theorem supportStrong (h : 2 ≤ r) (j : Fin r) (x : I → Fin r → E r)
    (hyp : ∀ f : Fin r → I, ∃ u, Rel h j u ∧ ∀ k i, x (f k) i ≤ u i) :
    ∃ u, Rel h j u ∧ ∀ k i, x k i ≤ u i := by
  by_cases small : ∃ z, ∀ k i, x k i ≤ z
  · obtain ⟨z,p⟩ := small
    exact ⟨fun _ => z,.inl ⟨z,fun _ => rr⟩,p⟩
  obtain ⟨a,all⟩ := covers small
  obtain ⟨v,l,g,w⟩ := initial all hyp
  refine ⟨fun i => atom h (v i),.inr ⟨a,v,l,g,fun _ => rfl⟩,?_⟩
  intro k i b hb
  change b = v i
  apply Classical.byContradiction
  intro ne
  have other : ∃ m, m ≠ i ∧ (b = a ∨ v m = b) := by
    by_cases e : b = a
    · by_cases iz : i.val = 0
      · exact ⟨⟨1,by omega⟩,by intro p; have := congrArg Fin.val p; simp [iz] at this,.inl e⟩
      exact ⟨⟨0,by omega⟩,fun p => iz (congrArg Fin.val p.symm),.inl e⟩
    obtain ⟨m,u⟩ := g.onto b e
    exact ⟨m,fun p => ne (p ▸ u.symm),.inr u⟩
  obtain ⟨m,mi,caseB⟩ := other
  let f := fun s => if s = m then k else (w s).choose
  obtain ⟨u,rel,p⟩ := hyp f
  have atB : (u i).has b := p m i _ (by simpa only [f,ite_true] using hb)
  have old (s) (n : s ≠ m) : (u s).has (v s) :=
    p s s _ (by simpa only [f,ite_eq_right n] using (w s).choose_spec)
  rcases rel with ⟨z,bound⟩|⟨_,_,_,_,e⟩
  · have orig (t) (ta : t ≠ a) (tm : t ≠ v m) : z.has t := by
      obtain ⟨s,rfl⟩ := g.onto t ta
      exact bound s _ (old s fun eq => tm (congrArg v eq))
    rcases caseB with eq|eq
    · apply notOneMiss z (v m)
      intro t tm
      by_cases q : t = a
      · exact (eq.trans q.symm) ▸ bound i _ atB
      exact orig t q tm
    · apply notOneMiss z a
      intro t ta
      by_cases tm : t = v m
      · exact (eq.symm.trans tm.symm) ▸ bound i _ atB
      exact orig t ta tm
  · have atI := old i (Ne.symm mi)
    rw [e] at atB atI
    exact ne (Eq.trans atB (Eq.symm atI))

end Independent.Uniform.Ground
