import Order

/-! The operations used in the argument. A λ-model supplies them in Model.lean. -/

namespace Independent

universe u v

class Action (D : Type u) [Pos D] where
  ap : D → D → D
  row (a : D) : Cont (ap a)
  col (b : D) : Cont (fun a => ap a b)

infixl:72 " ⬝ " => Action.ap
open Action
variable {D : Type u} [Pos D] [Action D]

theorem am {a b c d : D} (p : a ≤ b) (q : c ≤ d) : a ⬝ c ≤ b ⬝ d :=
  tr ((col c).mono p) ((row b).mono q)

theorem Cont.ap {f g : D → D} (hf : Cont f) (hg : Cont g) :
    Cont (fun x => f x ⬝ g x) := by
  refine ⟨fun _ _ h => am (hf.mono h) (hg.mono h), ?_⟩
  intro ι s x d l y h
  apply ((col (g x)).lim (hf.map d) (hf.lim d l)).least y
  intro i
  apply ((row (f (s i))).lim (hg.map d) (hg.lim d l)).least y
  intro j
  obtain ⟨k,a,b⟩ := d.2 i j
  exact tr (am (hf.mono a) (hg.mono b)) (h k)

theorem diag : Cont (fun x : D => x ⬝ x) := cid.ap cid

structure Kit (D : Type u) [Pos D] [Action D] where
  K : D
  S : D
  L : D
  k (x y : D) : K ⬝ x ⬝ y = x
  s (x y z : D) : S ⬝ x ⬝ y ⬝ z = x ⬝ z ⬝ (y ⬝ z)
  l (x y : D) : L ⬝ x ⬝ y = y
  G : (D → D) → D
  beta {f} : Cont f → ∀ x, G f ⬝ x = f x
  norm (x : D) : G (ap x) = S ⬝ (K ⬝ (S ⬝ K ⬝ K)) ⬝ x
  gm {f g} : Cont f → Cont g → (∀ x, f x ≤ g x) → G f ≤ G g

namespace Kit
variable (M : Kit D)

def ident := M.S ⬝ M.K ⬝ M.K
theorem ident_app (x : D) : M.ident ⬝ x = x := by rw [ident, M.s, M.k]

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

structure Small (a : D) : Prop where
  k : a ≤ M.K
  s : a ≤ M.S
  idem : a ⬝ a = a

variable {M} {a b x y : D}

theorem Small.below (ha : M.Small a) (h : a ≤ x) (j : a ≤ y) : a ≤ x ⬝ y :=
  tr (show a ≤ a ⬝ a by rw [ha.idem]; exact rr) (am h j)

theorem Small.left (ha : M.Small a) (x : D) : a ⬝ x ≤ a := by
  have h := am (ha.below ha.k (rr : a ≤ a)) (rr : x ≤ x)
  rwa [M.k] at h

theorem Small.right (ha : M.Small a) (x : D) : a ⬝ x ≤ x := by
  have h := am (ha.below (ha.below ha.s ha.k) ha.k) (rr : x ≤ x)
  rwa [M.s, M.k] at h

theorem Small.act (ha : M.Small a) (x : D) : M.Small (a ⬝ x) := by
  have h := ha.left x
  refine ⟨tr h ha.k,tr h ha.s,Pos.anti (tr (am h rr) (ha.right _)) ?_⟩
  have j := am (ha.below (ha.below ha.s (rr : a ≤ a)) rr) (rr : x ≤ x)
  rwa [M.s] at j

theorem Small.code (ha : M.Small a) {f : D → D} (hf : Cont f)
    (h : ∀ x, a ⬝ x ≤ f x) : a ≤ M.G f := by
  refine tr ?_ (M.gm (row a) hf h)
  rw [M.norm]
  exact ha.below (ha.below ha.s (ha.below ha.k (ha.below (ha.below ha.s ha.k) ha.k))) rr

theorem Small.fix (ha : M.Small a) (h : a ≤ x) : a ⬝ x = a :=
  Pos.anti (ha.left _) (ha.below rr h)

theorem Small.square (ha : M.Small a) (x : D) : a ⬝ x ≤ x ⬝ x :=
  (ha.act x).below (ha.right _) (ha.right _)

end Kit
end Independent
