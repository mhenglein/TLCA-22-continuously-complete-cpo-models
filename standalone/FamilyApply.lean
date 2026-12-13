import FamilyLimit

/-! Application is the limit of finite evaluations. On an embedded
argument the projection of the answer is exact. With an embedded function
the whole answer is exact. -/
namespace Independent.Family
variable {r : Nat} {K : Complex r}
open WitnessCube
variable {G : Stage K}

def eval (a x : Point G) (n : Nat) : Point G :=
  embed n (act G n (a.get (n+1)) (x.get n))

theorem evalMono {a b x y : Point G} (p : a ≤ b) (q : x ≤ y) (n) :
    eval a x n ≤ eval b y n :=
  embMono (tr (p (n+1) (x.get n)) (Arrow.mono (b.get (n+1)) (q n)))

theorem evalStep (a x : Point G) (n : Nat) : eval a x n ≤ eval a x (n+1) := by
  unfold eval
  apply adj.mpr
  rw [← a.ok (n+1),down_app,← (embed (n+1) _).ok n,split]
  exact (link G n).p.mono (Arrow.mono (a.get (n+2)) (x.step n))

theorem evalDir (a x : Point G) : Dir (eval a x) := Uniform.chainDir (evalStep a x)

noncomputable def applyAt (a x : Point G) := (sup (evalDir a x)).choose

theorem evalLim (a x : Point G) : Lim (eval a x) (applyAt a x) :=
  (sup (evalDir a x)).choose_spec

theorem applyMono {a b x y : Point G} (p : a ≤ b) (q : x ≤ y) :
    applyAt a x ≤ applyAt b y :=
  (evalLim a x).least _ fun n => tr (evalMono p q n) ((evalLim b y).up n)

noncomputable instance : Action (Point G) where
  ap := applyAt
  row a := by
    refine ⟨fun _ _ h => applyMono rr h,?_⟩
    intro I s x d l y h
    apply (evalLim _ _).least
    intro n
    obtain ⟨i,e⟩ := attained d l n
    unfold eval; rw [e]
    exact tr ((evalLim a (s i)).up n) (h i)
  col x := by
    refine ⟨fun _ _ h => applyMono h rr,?_⟩
    intro I s a d l y h
    apply (evalLim _ _).least
    intro n
    obtain ⟨i,e⟩ := attained d l (n+1)
    unfold eval; rw [e]
    exact tr ((evalLim (s i) x).up n) (h i)

theorem prefixEq {a b : Point G} {n k} (h : a.get k = b.get k) (le : n ≤ k) :
    a.get n = b.get n := by
  induction le with
  | refl => exact h
  | step _ ih =>
    apply ih
    rw [← a.ok,← b.ok,h]

theorem onInput (a : Point G) (n : Nat) (x : El G n) :
    (a ⬝ embed n x).get n = act G n (a.get (n+1)) x := by
  let y := embed n x
  have f (k) (h : n ≤ k) :
      (eval a y k).get n = act G n (a.get (n+1)) x := by
    induction h with
    | refl =>
      unfold eval y
      rw [split,split]
    | @step k h ih =>
      refine Eq.trans (prefixEq (k := k) ?_ h) ih
      unfold eval
      rw [← (embed (k+1) _).ok k,split,split,← a.ok (k+1),down_app]
      rw [show y.get (k+1) = _ from tail n x h]
  obtain ⟨i,e⟩ := attained (evalDir a y) (evalLim a y) n
  have b := Uniform.chain (evalStep a y) (Nat.le_max_left i n)
  have t := (evalLim a y).up (max i n)
  have eq : (applyAt a y).get n = (eval a y (max i n)).get n := by
    apply Pos.anti _ (t n)
    rw [e]; exact b n
  exact eq.trans (f _ (Nat.le_max_right i n))

theorem onFunction (n : Nat) (a : El G (n+1)) (x : Point G) :
    embed (n+1) a ⬝ x = embed n (act G n a (x.get n)) := by
  let p := embed (n+1) a
  have t (k) (h : n ≤ k) : eval p x k = embed n (act G n a (x.get n)) := by
    induction h with
    | refl => unfold eval p; rw [split]
    | @step k h ih =>
      rw [← ih]
      unfold eval p
      rw [tail _ _ (Nat.succ_le_succ h),up_app,x.ok,sameEmb]
  apply Pos.anti
  · apply (evalLim p x).least
    intro i
    rw [← t _ (Nat.le_max_right i n)]
    exact Uniform.chain (evalStep p x) (Nat.le_max_left _ _)
  rw [← t n (Nat.le_refl _)]
  exact (evalLim p x).up _

theorem reflects (G : Stage K) : Reflects (Point G) := by
  intro p q h n
  have next (k : Nat) : p.get (k+1) ≤ q.get (k+1) := by
    intro x
    have b := h (embed k x) k
    rw [onInput,onInput] at b
    exact b
  rw [← p.ok n,← q.ok n]
  exact (link G n).p.mono (next n)

theorem extensional {p q : Point G} (h : ∀ x, p ⬝ x = q ⬝ x) : p = q :=
  Pos.anti (reflects G fun x => by rw [h]; exact rr)
    (reflects G fun x => by rw [h]; exact rr)

theorem approxApp (n) (a x : Point G) :
    approx (n+1) a ⬝ x = approx n (a ⬝ approx n x) := by
  unfold approx
  rw [onFunction,onInput]

end Independent.Family
