import FamilyApply

/-! Stabilization transfers the face bounds and the tuple test to the limit and through application. -/
namespace Independent.Family
variable {r : Nat} {K : Complex r}
open WitnessCube
variable {G : Stage K}

def tests (G : Stage K) : Tests K (Point G) where
  rel a := ∀ n, (stage G n).tests.rel (fun i => (a i).get n)
  bounded := by
    rintro x ⟨p,h⟩ n
    exact (stage G n).tests.bounded ⟨p.get n,fun i => h i n⟩
  faces := by
    intro x h i
    let a := fun k : {k : Fin r // i.val.has k} => x k.val
    obtain ⟨p,l⟩ := coordinateJoin a (fun n => by
      obtain ⟨u,b⟩ := (stage G n).tests.faces (h n) i
      exact ⟨u,fun k => b k.val k.property⟩)
    exact ⟨p,fun k ne => l.up ⟨k,ne⟩⟩
  lower h u n := (stage G n).tests.lower (h n) (fun i => u i n)

theorem embedRel {n} {x : Fin r → El G n} (h : (stage G n).tests.rel x) :
    (tests G).rel (fun i => embed n (x i)) := by
  apply Uniform.across (P := fun k => (stage G k).tests.rel
    (fun i => (embed n (x i)).get k)) (n := n)
  · simpa only [split] using h
  · intro k e
    have q := (link G k).p.rel e
    change (stage G k).tests.rel (fun i => dn G k ((embed n (x i)).get (k+1))) at q
    simpa only [Point.ok] using q
  intro k le e
  simp only [tail _ _ le]
  exact (link G k).e.rel e

private theorem common (v : Fin r → Nat) (xs : List (Fin r)) :
    ∃ m, ∀ i, i ∈ xs → v i ≤ m := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons a xs ih =>
    obtain ⟨m,u⟩ := ih
    refine ⟨max (v a) m,fun i h => ?_⟩
    rcases List.mem_cons.mp h with rfl|p
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (u i p) (Nat.le_max_right _ _)

theorem appRel {a x : Fin r → Point G} (h : (tests G).rel a)
    (u : (tests G).rel x) : (tests G).rel (fun i => a i ⬝ x i) := by
  intro n
  have q (i) := attained (evalDir (a i) (x i)) (evalLim (a i) (x i)) n
  obtain ⟨m,b⟩ := common (fun i => (q i).choose) (List.finRange r)
  have e : (tests G).rel (fun i => eval (a i) (x i) m) :=
    embedRel (n := m) ((h (m+1)).2 (u m))
  apply (stage G n).tests.lower (e n)
  intro i
  change (applyAt (a i) (x i)).get n ≤ _
  rw [(q i).choose_spec]
  exact Uniform.chain (evalStep (a i) (x i)) (b i (by simp)) n

theorem rowRel {a : Fin r → Point G} (p : K.Admissible a)
    (h : ∀ ⦃x⦄, (tests G).rel x → (tests G).rel (fun i => a i ⬝ x i)) :
    (tests G).rel a := by
  intro n
  have nx : (stage G (n+1)).tests.rel (fun i => (a i).get (n+1)) := by
    refine ⟨p.map (fun t => t.get (n+1)) (fun _ _ e => e _),?_⟩
    intro x e
    have f := h (embedRel (G := G) (n := n) e) n
    simp only [onInput] at f
    exact f
  have q := (link G n).p.rel nx
  change (stage G n).tests.rel (fun i => dn G n ((a i).get (n+1))) at q
  simpa only [Point.ok] using q

end Independent.Family
