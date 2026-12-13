import Order

/-! Application and the combinators. Neither completeness nor fullness is built in. -/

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

structure Core (D : Type u) [Pos D] [Action D] where
  K : D
  S : D
  L : D
  k (x y : D) : K ⬝ x ⬝ y = x
  s (x y z : D) : S ⬝ x ⬝ y ⬝ z = x ⬝ z ⬝ (y ⬝ z)
  l (x y : D) : L ⬝ x ⬝ y = y

namespace Core
variable (M : Core D)

def ident := M.S ⬝ M.K ⬝ M.K
theorem ident_app (x : D) : M.ident ⬝ x = x := by rw [ident, M.s, M.k]

def comp (x y : D) := M.S ⬝ (M.K ⬝ x) ⬝ y
theorem comp_app (x y z) : M.comp x y ⬝ z = x ⬝ (y ⬝ z) := by
  rw [comp,M.s,M.k]

/-- η expansion, with no assumption that it fixes arbitrary points. -/
def N (x : D) := M.comp M.ident x
theorem n_app (x y) : M.N x ⬝ y = x ⬝ y := by rw [N,M.comp_app,M.ident_app]

def Ordered := ∀ ⦃x y : D⦄, (∀ t, x ⬝ t ≤ y ⬝ t) → M.N x ≤ M.N y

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

theorem Small.normal (ha : M.Small a) : a ≤ M.N a :=
  ha.below (ha.below ha.s (ha.below ha.k (ha.below (ha.below ha.s ha.k) ha.k))) rr

theorem Small.fix (ha : M.Small a) (h : a ≤ x) : a ⬝ x = a :=
  Pos.anti (ha.left _) (ha.below rr h)

theorem Small.square (ha : M.Small a) (x : D) : a ⬝ x ≤ x ⬝ x :=
  (ha.act x).below (ha.right _) (ha.right _)

theorem Small.ofLower {r : D} (k : r ≤ M.K) (s : r ≤ M.S)
    (i : r ≤ r ⬝ r) : M.Small r := by
  have j : r ⬝ r ≤ r := by
    have e := am (tr i (am k (rr : r ≤ r))) (rr : r ≤ r)
    rwa [M.k] at e
  exact ⟨k,s,Pos.anti j i⟩

end Core
end Independent
