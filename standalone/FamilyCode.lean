import FamilyRel

/-! Every continuous preserving function is represented. Its code is
constructed from its finite restrictions. -/
namespace Independent.Family
variable {r : Nat} {K : Complex r}
open WitnessCube FiniteRange
variable {G : Stage K} {f : Point G → Point G}

def restrict (m : Mono f) (p : Keeps (tests G) f) (n : Nat) : El G (n+1) :=
  Arrow.mk (S := stage G n) (fun x => (f (embed n x)).get n)
    (fun _ _ e => m (embMono e) n) (fun _ h => p (embedRel (n := n) h) n)

theorem commute (m : Mono f) (p : Keeps (tests G) f) (n : Nat) :
    dn G (n+1) (restrict m p (n+1)) = restrict m p n := by
  apply Arrow.ext
  intro x
  change act G n (dn G (n+1) _) x = _
  rw [down_app]
  change dn G n ((f (embed (n+1) (up G n x))).get (n+1)) = (f (embed n x)).get n
  rw [sameEmb,Point.ok]

def code (m : Mono f) (p : Keeps (tests G) f) : Point G where
  get n := dn G n (restrict m p n)
  ok n := by rw [commute]

theorem finiteEval (m : Mono f) (p : Keeps (tests G) f) (x : Point G) (n : Nat) :
    eval (code m p) x n = approx n (f (approx n x)) := by
  unfold eval
  rw [show (code m p).get (n+1) = restrict m p n from commute m p n]
  rfl

theorem beta (c : Cont f) (p : Keeps (tests G) f) (x : Point G) :
    code c.mono p ⬝ x = f x := by
  apply Pos.anti
  · apply (evalLim _ _).least
    intro n
    rw [finiteEval]
    exact tr (sub _ _) (c.mono (sub _ _))
  apply (c.lim (approxDir x) (recovers x)).least
  intro n
  apply (recovers (f (approx n x))).least
  intro k
  let j := max n k
  have u : approx n x ≤ approx j x := Uniform.chain (fun i => increases i x) (Nat.le_max_left n k)
  have v : approx k (f (approx n x)) ≤ approx j (f (approx n x)) :=
    Uniform.chain (fun i => increases i _) (Nat.le_max_right n k)
  have w := (evalLim (code c.mono p) x).up j
  rw [finiteEval] at w
  exact tr v (tr (embMono (c.mono u j)) w)

theorem criterion (G : Stage K) : Criterion (tests G) := by
  intro f
  constructor
  · rintro ⟨a,h⟩
    have e : f = Action.ap a := (funext h).symm
    rw [e]
    exact ⟨Action.row a,fun _ t =>
      appRel ((tests G).bounded (x := fun _ => a) ⟨a,fun _ => rr⟩) t⟩
  rintro ⟨c,h⟩
  exact ⟨_,beta c h⟩

def rules (G : Stage K) : Rules K (Point G) where
  R := tests G
  char := criterion G
  reflects := reflects G
  eval := @appRel r K G
  lift := @rowRel r K G

end Independent.Family
