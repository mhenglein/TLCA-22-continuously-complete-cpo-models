import UniformApply

/-! Stabilization transfers the logical relations and the closed-input
predicate to the limit and through application. -/
namespace Independent.Uniform
variable {r : Nat}
open WitnessCube
variable {G : Stage r}

def tests (G : Stage r) : Tests r (Point G) where
  rel j a := ∀ n, (stage G n).tests.rel j (fun i => (a i).get n)
  bounded := by
    rintro j x ⟨p,h⟩ n
    exact (stage G n).tests.bounded _ ⟨p.get n,fun i => h i n⟩
  proper := by
    intro j x h i
    let a := fun k : {k : Fin r // k ≠ i} => x k.val
    obtain ⟨p,l⟩ := coordinateJoin a (fun n => by
      obtain ⟨u,b⟩ := (stage G n).tests.proper (h n) i
      exact ⟨u,fun k => b k.val k.property⟩)
    exact ⟨p,fun k ne => l.up ⟨k,ne⟩⟩
  lower h u n := (stage G n).tests.lower (h n) (fun i => u i n)

theorem embedRel {n j} {x : Fin r → El G n} (h : (stage G n).tests.rel j x) :
    (tests G).rel j (fun i => embed n (x i)) := by
  apply across (P := fun k => (stage G k).tests.rel j
    (fun i => (embed n (x i)).get k)) (n := n)
  · simpa only [split] using h
  · intro k e
    have q := (link G k).p.rel e
    change (stage G k).tests.rel j (fun i => dn G k ((embed n (x i)).get (k+1))) at q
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

theorem appRel {j} {a x : Fin r → Point G} (h : (tests G).rel j a)
    (u : (tests G).rel j x) : (tests G).rel j (fun i => a i ⬝ x i) := by
  intro n
  have q (i) := attained (evalDir (a i) (x i)) (evalLim (a i) (x i)) n
  obtain ⟨m,b⟩ := common (fun i => (q i).choose) (List.finRange r)
  have e : (tests G).rel j (fun i => eval (a i) (x i) m) :=
    embedRel (n := m) ((h (m+1)).2 (u m))
  apply (stage G n).tests.lower (e n)
  intro i
  change (applyAt (a i) (x i)).get n ≤ _
  rw [(q i).choose_spec]
  exact chain (evalStep (a i) (x i)) (b i (by simp)) n

theorem rowRel {j} {a : Fin r → Point G} (p : Proper a)
    (h : ∀ ⦃x⦄, (tests G).rel j x → (tests G).rel j (fun i => a i ⬝ x i)) :
    (tests G).rel j a := by
  intro n
  have nx : (stage G (n+1)).tests.rel j (fun i => (a i).get (n+1)) := by
    refine ⟨p.map (fun t => t.get (n+1)) (fun _ _ e => e _),?_⟩
    intro x e
    have f := h (embedRel (G := G) (n := n) e) n
    simp only [onInput] at f
    exact f
  have q := (link G n).p.rel nx
  change (stage G n).tests.rel j (fun i => dn G n ((a i).get (n+1))) at q
  simpa only [Point.ok] using q

def Safe (a : Point G) := ∀ n, Z G n (a.get n)

theorem embedZ {n} {x : El G n} (h : Z G n x) : Safe (embed n x) := by
  apply across (P := fun i => Z G i ((embed n x).get i)) (n := n)
  · rwa [split]
  · intro k e
    rw [← (embed n x).ok k]
    exact (moveZ G k).2 _ e
  intro k le e
  rw [tail _ _ le]
  exact (moveZ G k).1 _ e

theorem safeApp {a x : Point G} (u : Safe a) (v : Safe x) : Safe (a ⬝ x) := by
  intro n
  obtain ⟨i,r⟩ := attained (evalDir a x) (evalLim a x) n
  change Z G n ((applyAt a x).get n)
  rw [r]
  exact embedZ (n := i) (u (i+1) _ (v i)) n

theorem safeLam {a : Point G} (h : ∀ ⦃x⦄, Safe x → Safe (a ⬝ x)) : Safe a := by
  intro n
  rw [← a.ok n]
  apply (moveZ G n).2
  intro x p
  have q := h (embedZ (G := G) (n := n) p) n
  rw [onInput] at q
  exact q

end Independent.Uniform
