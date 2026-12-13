import Core

/-! A full choice of normalized representatives, derived in Model.lean. -/
namespace Independent
open Action
universe u v
variable {D : Type u} [Pos D] [Action D]

structure Kit (D : Type u) [Pos D] [Action D] extends Core D where
  G : (D → D) → D
  beta {f} : Cont f → ∀ x, G f ⬝ x = f x
  norm (x : D) : G (ap x) = S ⬝ (K ⬝ (S ⬝ K ⬝ K)) ⬝ x
  gm {f g} : Cont f → Cont g → (∀ x, f x ≤ g x) → G f ≤ G g

namespace Kit
variable (M : Kit D)

theorem ordered : M.Ordered := by
  intro x y h
  have j := M.gm (row x) (row y) h
  rw [M.norm,M.norm] at j
  exact j

theorem normal : Cont (fun x => M.G (ap x)) := by
  simp only [M.norm]
  exact row _

/-- Directed approximation of a representative, stated without a function space. -/
theorem approx [Complete D] {ι : Type v} (f : ι → D → D) (cf : ∀ i, Cont (f i))
    (ne : Nonempty ι) (inc : ∀ i j, ∃ k, (∀ x, f i x ≤ f k x) ∧ (∀ x, f j x ≤ f k x))
    {g : D → D} (cg : Cont g) (h : ∀ x, Lim (fun i => f i x) (g x)) :
    Dir (fun i => M.G (f i)) ∧ Lim (fun i => M.G (f i)) (M.G g) := by
  have d : Dir (fun i => M.G (f i)) := by
    refine ⟨ne, fun i j => ?_⟩
    obtain ⟨k,a,b⟩ := inc i j
    exact ⟨k,M.gm (cf _) (cf _) a, M.gm (cf _) (cf _) b⟩
  obtain ⟨z,lz⟩ := sup d
  have e : ap z = g := by
    funext x
    have e1 := (col x).lim d lz
    simp only [M.beta (cf _)] at e1
    exact Pos.anti (e1.least _ (h x).up) ((h x).least _ e1.up)
  refine ⟨d,fun i => M.gm (cf _) cg (fun x => (h x).up i), fun y hy => ?_⟩
  rw [← e]
  apply (M.normal.lim d lz).least y
  intro i
  have e2 : ap (M.G (f i)) = f i := funext (M.beta (cf i))
  change M.G (ap (M.G (f i))) ≤ y
  rw [e2]
  exact hy i

end Kit

theorem Core.Small.code {M : Kit D} {a : D} (ha : M.Small a) {f : D → D} (hf : Cont f)
    (h : ∀ x, a ⬝ x ≤ f x) : a ≤ M.G f := by
  refine tr ?_ (M.gm (row a) hf h)
  rw [M.norm]
  exact ha.normal

end Independent
