import Std

/-! A purely algebraic tagged family.  Only the K and S equations are used. -/

namespace Independent.Tagged

universe u

variable {D : Type u}

structure Laws (op : D → D → D) (K S : D) : Prop where
  k (x y : D) : op (op K x) y = x
  s (x y z : D) : op (op (op S x) y) z = op (op x z) (op y z)

inductive Term where
  | k
  | s
  | var (i : Nat)
  | app (p q : Term)

def eval (op : D → D → D) (K S : D) (ρ : Nat → D) : Term → D
  | .k => K
  | .s => S
  | .var i => ρ i
  | .app p q => op (eval op K S ρ p) (eval op K S ρ q)

def update (ρ : Nat → D) (i : Nat) (x : D) : Nat → D :=
  fun j => if i = j then x else ρ j

def abs (i : Nat) : Term → Term
  | .k => .app .k .k
  | .s => .app .k .s
  | .var j => if i = j then .app (.app .s .k) .k else .app .k (.var j)
  | .app p q => .app (.app .s (abs i p)) (abs i q)

theorem abs_spec (L : Laws op K S) (i : Nat) (p : Term) (ρ : Nat → D) (x : D) :
    op (eval op K S ρ (abs i p)) x = eval op K S (update ρ i x) p := by
  induction p generalizing ρ with
  | k =>
      simp only [abs, eval]
      exact L.k K x
  | s =>
      simp only [abs, eval]
      exact L.k S x
  | var j =>
      by_cases h : i = j
      · subst j
        simp [abs, eval, update]
        simp only [L.s, L.k]
      · simp [abs, eval, update, h]
        exact L.k _ _
  | app p q ihp ihq =>
      simp only [abs, eval]
      rw [L.s, ihp, ihq]

local infixl:70 " ◇ " => Term.app

def v (i : Nat) : Term := .var i

def bBody : Term := v 3 ◇ v 0 ◇ v 1 ◇ v 2
def bTerm : Term := abs 0 (abs 1 (abs 2 (abs 3 bBody)))

def aBody : Term := v 5 ◇ v 0 ◇ v 3 ◇ (v 4 ◇ v 2)
def aTerm : Term := abs 0 (abs 1 (abs 2 (abs 3 (abs 4 aBody))))

def B (op : D → D → D) (K S : D) : D :=
  eval op K S (fun _ => K) bTerm

def A (op : D → D → D) (K S : D) : D :=
  eval op K S (fun i => if i = 5 then B op K S else K) aTerm

theorem B_law (L : Laws op K S) (a t x u : D) :
    op (op (op (op (B op K S) a) t) x) u =
      op (op (op u a) t) x := by
  unfold B bTerm
  rw [abs_spec L, abs_spec L, abs_spec L, abs_spec L]
  simp [bBody, v, eval, update]

theorem A_law (L : Laws op K S) (a t y s x : D) :
    op (op (op (op (op (A op K S) a) t) y) s) x =
      op (op (op (B op K S) a) s) (op x y) := by
  unfold A aTerm
  rw [abs_spec L, abs_spec L, abs_spec L, abs_spec L, abs_spec L]
  simp [aBody, v, eval, update]

def I (op : D → D → D) (K S : D) : D := op (op S K) K

theorem I_law (L : Laws op K S) (x : D) : op (I op K S) x = x := by
  unfold I
  simp only [L.s, L.k]

def e (op : D → D → D) (K S : D) (s x : D) : D :=
  op (op (op (B op K S) (A op K S)) s) x

theorem e_app (L : Laws op K S) (s x t y : D) :
    op (e op K S s x) (e op K S t y) = e op K S s (op x y) := by
  unfold e
  rw [B_law L (A op K S) s x _,
    B_law L (A op K S) t y (A op K S),
    A_law L (A op K S) t y s x]

theorem e_tag (L : Laws op K S) (s x : D) :
    op (e op K S s x) (op K K) = s := by
  unfold e
  rw [B_law L]
  simp only [L.k]

theorem e_payload (L : Laws op K S) (s x : D) :
    op (e op K S s x) (op K (op K (I op K S))) = x := by
  unfold e
  rw [B_law L]
  simp only [L.k]
  exact I_law L x

theorem e_row_surjective (L : Laws op K S) (s x d : D) :
    ∃ z, op (e op K S s x) z = d := by
  refine ⟨op K (op K (op K d)), ?_⟩
  unfold e
  rw [B_law L]
  simp only [L.k]

theorem e_surjective (L : Laws op K S) (s x : D) :
    Function.Surjective (op (e op K S s x)) :=
  fun d => e_row_surjective L s x d

theorem e_inj (L : Laws op K S) {s x t y : D}
    (h : e op K S s x = e op K S t y) : s = t ∧ x = y := by
  constructor
  · calc
      s = op (e op K S s x) (op K K) := (e_tag L s x).symm
      _ = op (e op K S t y) (op K K) := congrArg (fun z => op z (op K K)) h
      _ = t := e_tag L t y
  · calc
      x = op (e op K S s x) (op K (op K (I op K S))) := (e_payload L s x).symm
      _ = op (e op K S t y) (op K (op K (I op K S))) :=
        congrArg (fun z => op z (op K (op K (I op K S)))) h
      _ = y := e_payload L t y

theorem e_injective (L : Laws op K S) :
    Function.Injective (fun p : D × D => e op K S p.1 p.2) := by
  rintro ⟨s,x⟩ ⟨t,y⟩ h
  exact Prod.ext (e_inj L h).1 (e_inj L h).2

theorem e_at_injective (L : Laws op K S) (s : D) :
    Function.Injective (e op K S s) := by
  intro x y h
  exact (e_inj L h).2

theorem e_disjoint (L : Laws op K S) {s t x y : D} (h : s ≠ t) :
    e op K S s x ≠ e op K S t y := by
  intro e
  exact h (e_inj L e).1

theorem e_avoids_constant (L : Laws op K S) (nontrivial : ∃ p q : D, p ≠ q)
    (s x d : D) : ¬ ∀ z, op (e op K S s x) z = d := by
  intro h
  obtain ⟨p, q, hpq⟩ := nontrivial
  obtain ⟨zp, ep⟩ := e_row_surjective L s x p
  obtain ⟨zq, eq⟩ := e_row_surjective L s x q
  apply hpq
  exact (ep.symm.trans (h zp)).trans (eq.symm.trans (h zq)).symm

/-- No member of the family is a K-combinator for the whole carrier. -/
theorem notK (L : Laws op K S) (nontrivial : ∃ p q : D, p ≠ q)
    (s x : D) : ¬ ∀ a b, op (op (e op K S s x) a) b = a := by
  intro h
  obtain ⟨a,ha⟩ := e_row_surjective L s x (e op K S s x)
  exact e_avoids_constant L nontrivial s x a (fun b => by
    have k := h a b
    rwa [ha] at k)

theorem proper (L : Laws op K S) (nontrivial : ∃ p q : D, p ≠ q) (s : D) :
    ¬ Function.Surjective (e op K S s) := by
  intro onto
  obtain ⟨x,hx⟩ := onto K
  apply notK L nontrivial s x
  rw [hx]
  exact L.k

end Independent.Tagged
