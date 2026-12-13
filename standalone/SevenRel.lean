import SevenApply

/-! Stabilization transfers the logical relations and the closed-input
predicate to the limit and through application. -/
namespace Independent.Seven
open WitnessCube
variable {G : Stage}

theorem pairOfCoordinates {a b : Point G}
    (h : ∀ n, Pair (a.get n) (b.get n)) : Pair a b := by
  let v (i : Bool) := if i then a else b
  obtain ⟨p,l⟩ := coordinateJoin v (fun n => by
    obtain ⟨u,x,y⟩ := h n
    exact ⟨u,fun i => by cases i; exact y; exact x⟩)
  exact ⟨p,l.up true,l.up false⟩

def tests (G : Stage) : Tests (Point G) where
  rel j a b c := ∀ n, (stage G n).tests.rel j (a.get n) (b.get n) (c.get n)
  bounded := by
    rintro j x y z ⟨p,h,k,l⟩ n
    exact (stage G n).tests.bounded _ ⟨p.get n,h n,k n,l n⟩
  pairs h :=
    ⟨pairOfCoordinates fun n => ((stage G n).tests.pairs (h n)).1,
     pairOfCoordinates fun n => ((stage G n).tests.pairs (h n)).2.1,
     pairOfCoordinates fun n => ((stage G n).tests.pairs (h n)).2.2⟩
  lower h u v w n := (stage G n).tests.lower (h n) (u n) (v n) (w n)

theorem embedRel {n j} {x y z : El G n} (h : (stage G n).tests.rel j x y z) :
    (tests G).rel j (embed n x) (embed n y) (embed n z) := by
  apply across (P := fun k => (stage G k).tests.rel j
    ((embed n x).get k) ((embed n y).get k) ((embed n z).get k)) (n := n)
  · rwa [split,split,split]
  · intro k e
    rw [← (embed n x).ok k,← (embed n y).ok k,← (embed n z).ok k]
    exact (link G k).p.rel e
  intro k le e
  rw [tail _ _ le,tail _ _ le,tail _ _ le]
  exact (link G k).e.rel e

theorem appRel {j} {a b c x y z : Point G} (h : (tests G).rel j a b c)
    (u : (tests G).rel j x y z) : (tests G).rel j (a ⬝ x) (b ⬝ y) (c ⬝ z) := by
  intro n
  obtain ⟨i,r⟩ := attained (evalDir a x) (evalLim a x) n
  obtain ⟨k,s⟩ := attained (evalDir b y) (evalLim b y) n
  obtain ⟨l,t⟩ := attained (evalDir c z) (evalLim c z) n
  let m := max (max i k) l
  have e : (tests G).rel j (eval a x m) (eval b y m) (eval c z m) :=
    embedRel (n := m) ((h (m+1)).2 (u m))
  change (stage G n).tests.rel j ((applyAt a x).get n) ((applyAt b y).get n)
    ((applyAt c z).get n)
  rw [r,s,t]
  exact (stage G n).tests.lower (e n)
    (chain (evalStep a x) (show i ≤ m by unfold m; omega) n)
    (chain (evalStep b y) (show k ≤ m by unfold m; omega) n)
    (chain (evalStep c z) (show l ≤ m by unfold m; omega) n)

theorem pairAt {a b : Point G} (h : Pair a b) (n : Nat) : Pair (a.get n) (b.get n) := by
  obtain ⟨p,r,s⟩ := h
  exact ⟨p.get n,r n,s n⟩

theorem rowRel {j} {a b c : Point G} (p : Pair a b) (q : Pair a c) (r : Pair b c)
    (h : ∀ ⦃x y z⦄, (tests G).rel j x y z → (tests G).rel j (a ⬝ x) (b ⬝ y) (c ⬝ z)) :
    (tests G).rel j a b c := by
  have nx (n) : (stage G (n+1)).tests.rel j (a.get (n+1)) (b.get (n+1)) (c.get (n+1)) := by
    refine ⟨⟨pairAt p _,pairAt q _,pairAt r _⟩,?_⟩
    intro x y z e
    have f := h (embedRel (G := G) (n := n) e) n
    rw [onInput,onInput,onInput] at f
    exact f
  intro n
  rw [← a.ok n,← b.ok n,← c.ok n]
  exact (link G n).p.rel (nx n)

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

end Independent.Seven
