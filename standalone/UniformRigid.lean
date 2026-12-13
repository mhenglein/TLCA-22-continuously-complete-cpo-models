import UniformZero

/-! A ground rigidity test forces every application automorphism to be
the identity. Neither order nor continuity is required of the automorphism. -/
namespace Independent.Uniform
variable {r : Nat}
open FiniteRange
variable {G : Stage r}

namespace Auto
variable {f : Point G → Point G} (a : Auto f)
include a

theorem fixesRoot (e : Example G) (x : G.E) : f (root G x) = root G x := by
  let u (t : G.E) : G.E := (f (root G t)).get 0
  have h (t : G.E) : root G (u t) = f (root G t) :=
    ofZero ((a.zero _).mpr (rootZero t))
  have onto (t) : ∃ s, u s = t := by
    obtain ⟨z,k⟩ := a.onto (root G t)
    have eq := ofZero ((a.zero z).mp (by rw [k]; exact rootZero _))
    refine ⟨z.get 0,rootInj ?_⟩
    exact (h (z.get 0)).trans ((congrArg f eq).trans k)
  have order (s t : G.E) : u s ≤ u t ↔ s ≤ t := by
    rw [← rootOrd,← rootOrd s t,h,h,a.order e]
  have move (g : G.E → G.E) (m : Mono g) (p : Keeps G.tests g) :
      ∃ v, Mono v ∧ Keeps G.tests v ∧ ∀ t, v (u t) = u (g t) := by
    obtain ⟨q,r⟩ := (groundCode m).mpr p
    let v (t : G.E) : G.E := (f q ⬝ root G t).get 0
    have vm : Mono v := fun _ _ j => am rr ((rootOrd _ _).mpr j) 0
    have vp : Keeps G.tests v := by
      intro j x s
      have c : (tests G).rel j (fun i => root G (x i)) := embedRel (n := 0) s
      exact appRel ((tests G).bounded j (x := fun _ => f q) ⟨f q,fun _ => rr⟩) c 0
    refine ⟨v,vm,vp,fun t => ?_⟩
    unfold v
    rw [h,← a.app,r,groundAt]
  rw [← h x,e.rigid u onto order move x]

theorem groundProjection (e : Example G) (x : Point G) : approx 0 (f x) = approx 0 x := by
  have left : ∀ y : Point G, f (approx 0 y) = approx 0 y :=
    fun y => a.fixesRoot e (y.get 0)
  apply Pos.anti
  · apply subOf
    apply (a.order e _ _).mp
    rw [left]
    exact sub 0 _
  · apply subOf
    have k := (a.order e _ _).mpr (sub 0 x)
    rwa [left] at k
where
  subOf {y z : Point G} (h : approx 0 y ≤ z) : approx 0 y ≤ approx 0 z :=
    embMono (adj.mp h)

theorem fixesApprox (e : Example G) (n : Nat) :
    (∀ x, approx n (f x) = approx n x) ∧ (∀ x, f (approx n x) = approx n x) := by
  induction n with
  | zero => exact ⟨a.groundProjection e,fun x => a.fixesRoot e (x.get 0)⟩
  | succ n ih =>
    constructor
    · intro x
      apply extensional
      intro y
      rw [approxApp,approxApp]
      have m := a.app x (approx n y)
      rw [ih.2] at m
      rw [← m,ih.1]
    intro x
    apply extensional
    intro z
    obtain ⟨y,rfl⟩ := a.onto z
    rw [← a.app,approxApp,ih.2,approxApp,ih.1]

theorem rigid (e : Example G) : f = id := by
  funext x
  apply Point.ext
  intro n
  have k := congrArg (fun z : Point G => z.get n) ((a.fixesApprox e n).1 x)
  unfold approx at k
  rw [split,split] at k
  exact k

end Auto
end Independent.Uniform
