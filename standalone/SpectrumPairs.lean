import SpectrumEdges

/-! Four different pair values suffice once at least five labels remain.
The proof allows a pair value to dominate additional atoms. -/
namespace Independent.Spectrum
open FiniteRange WitnessCube
universe u
variable {A D : Type u} [Pos D] {xs : List D} {ys : List A}

namespace Reduced
variable (t : Reduced 4 xs ys)

def Middle (v : D) := v ∈ xs ∧ v ∉ t.outside

theorem pair (i) (hi : i ∈ ys) (j) (hj : j ∈ ys) (ne : i ≠ j) :
    t.Middle (t.val [i,j]) ∧ t.atom i ≤ t.val [i,j] ∧ t.atom j ≤ t.val [i,j] := by
  have b : [i,j] ⊆ ys := by simp [hi,hj]
  have a := t.up _ b (by simp) i (by simp)
  have c := t.up _ b (by simp) j (by simp)
  refine ⟨⟨t.row _ b (by simp),?_⟩,a,c⟩
  intro h
  rcases List.mem_cons.mp h with e | e
  · rw [e] at a
    exact t.fresh (by simp) _ hi a
  rcases List.mem_append.mp e with h | h
  · obtain ⟨k,hk,e⟩ := List.mem_map.mp h
    rw [← e] at a c
    exact ne ((t.anti i hi k hk a).trans (t.anti j hj k hk c).symm)
  obtain ⟨k,hk,e⟩ := List.mem_map.mp h
  exact t.away _ b (by simp) k hk e.symm

/-- Return a pair containing i and a label beyond every pair formed
within the short list u. -/
theorem extra (u : List A) (a : u ⊆ ys) (b : u.length < 4) (i) (hi : i ∈ u) :
    ∃ j, j ∈ ys ∧ t.Middle (t.val [i,j]) ∧ t.atom i ≤ t.val [i,j] ∧
      ∀ v, v ⊆ u → v.length < 4 → t.val [i,j] ≠ t.val v := by
  obtain ⟨j,hj,n⟩ := t.miss _ (t.row _ a b)
  have ne : i ≠ j := fun e => n (e ▸ t.up _ a b i hi)
  obtain ⟨m,l,h⟩ := t.pair i (a hi) j hj ne
  refine ⟨j,hj,m,l,fun v e len eq => n ?_⟩
  rw [eq] at h
  exact tr h (t.inc _ _ e a b len)

theorem fourPairs : ∃ ps : List D, ps.Nodup ∧ ps.length = 4 ∧ ∀ p, p ∈ ps → t.Middle p := by
  obtain ⟨a,ha⟩ := List.length_pos_iff_exists_mem.mp
    (Nat.lt_of_lt_of_le (by decide : 0 < 4) t.large)
  obtain ⟨b,hb,p,_,_⟩ := t.extra [a] (by simp [ha]) (by simp) a (by simp)
  obtain ⟨i,hi,ni⟩ := t.miss _ p.1
  obtain ⟨j,hj,q,iq,_⟩ := t.extra [i] (by simp [hi]) (by simp) i (by simp)
  obtain ⟨k,hk,r,ir,dr⟩ := t.extra [i,j] (by simp [hi,hj]) (by simp) i (by simp)
  obtain ⟨l,_,s,is,ds⟩ := t.extra [i,j,k] (by simp [hi,hj,hk]) (by simp) i (by simp)
  have diff : ∀ v, t.atom i ≤ v → v ≠ t.val [a,b] := fun _ hv e => ni (e ▸ hv)
  refine ⟨[t.val [i,l], t.val [i,k], t.val [i,j], t.val [a,b]],?_,rfl,?_⟩
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil]
    exact ⟨⟨ds _ (by simp) (by simp),ds _ (by simp) (by simp),diff _ is⟩,
      ⟨dr _ (List.Subset.refl _) (by simp),diff _ ir⟩,diff _ iq,by simp⟩
  intro v m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · exact s
  · exact r
  · exact q
  exact p

include t in
theorem fifteen : 15 ≤ xs.length := by
  by_cases e : ys.length = 4
  · exact t.tight e
  obtain ⟨d,m,l⟩ := t.edges (by simp)
  obtain ⟨ps,nd,len,h⟩ := t.fourPairs
  have dist : (ps ++ t.outside).Nodup := List.nodup_append.mpr
    ⟨nd,d,fun p hp _ hz eq => (h p hp).2 (eq.symm ▸ hz)⟩
  have b := count (ys := xs) dist (by
    intro v hv
    exact (List.mem_append.mp hv).elim (fun hp => (h v hp).1) (fun he => m he))
  rw [List.length_append,len,l] at b
  have := t.large
  omega

end Reduced
end Independent.Spectrum
