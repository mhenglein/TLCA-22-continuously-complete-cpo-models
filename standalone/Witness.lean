import Syntax

/-!
  A closed weak-head divergence witness, independent of the semantic files.

  The states are `J J W (scott n)`, where `scott 0 = Z` and
  `scott (n+1) = U (scott n)`.  The proof below exposes a positive finite
  weak-head block from each state to the next one.
-/

namespace Independent
namespace Tm

def L : Tm := .lam (.lam (.var 0))

def S : Tm :=
  .lam (.lam (.lam
    (.app (.app (.var 2) (.var 0))
      (.app (.var 1) (.var 0)))))

def Z : Tm := .lam (.lam (.var 0))

def U : Tm := .lam (.lam (.lam (.app (.var 1) (.var 2))))

def E : Tm :=
  .lam (.lam (.lam
    (.app (.app (.var 1)
      (.lam (.app (.app (.var 1)
        (.app (.app (.var 3) (.var 3)) (.var 0)))
        L)))
      K)))

def A : Tm :=
  .lam (.lam (.lam
    (.app (.app (.var 1) (.var 0))
      (.app (.app (.var 1) K)
        (.app (.app (.var 1) S)
          (.app
            (.app (.app (.app (.var 2) (.var 2)) (.var 1)) (.var 0))
            (.app (.app (.app (.var 2) (.var 2)) (.var 1)) (.var 0))))))))

def W : Tm :=
  .lam (.app (.app A A)
    (.app (.app (.app E E) (.var 0)) (.var 0)))

def J : Tm :=
  .lam (.lam (.lam
    (.app (.app (.var 1) (.var 0))
      (.app (.app (.app (.var 2) (.var 2)) (.var 1))
        (.app U (.var 0))))))

def T : Tm := .app (.app (.app J J) W) Z

def scott : Nat → Tm
  | 0 => Z
  | n + 1 => .app U (scott n)

def H : Tm := .app (.app J J) W

theorem L_closed : Closed L := by simp [L, Closed, Scoped]
theorem S_closed : Closed S := by simp [S, Closed, Scoped]
theorem Z_closed : Closed Z := by simp [Z, Closed, Scoped]
theorem U_closed : Closed U := by simp [U, Closed, Scoped]
theorem E_closed : Closed E := by simp [E, L, K, Closed, Scoped]
theorem A_closed : Closed A := by simp [A, S, K, Closed, Scoped]
theorem W_closed : Closed W := by simp [W, A, S, E, L, K, Closed, Scoped]
theorem J_closed : Closed J := by simp [J, U, Closed, Scoped]
theorem T_closed : Closed T := by simp [T, J, W, Z, A, S, E, L, U, K, Closed, Scoped]

theorem scott_closed : ∀ n, Closed (scott n)
  | 0 => Z_closed
  | n + 1 => by
      change Scoped 0 U ∧ Scoped 0 (scott n)
      exact ⟨by simp [U, Scoped], scott_closed n⟩

theorem H_closed : Closed H := by simp [H, J, W, A, S, E, L, U, K, Closed, Scoped]

theorem T_eq_H_scott_zero : T = .app H (scott 0) := by rfl

theorem closedShift {t} (h : Closed t) : shift 0 t = t := by
  suffices ∀ n t, Scoped n t → shift n t = t from this _ _ h
  intro n t k
  induction t generalizing n with
  | var i =>
    change i < n at k
    rw [shift,ite_eq_right (Nat.not_le_of_lt k)]
  | app a b ih jh =>
    change Scoped n a ∧ Scoped n b at k
    rw [shift,ih _ k.1,jh _ k.2]
  | lam b ih => rw [shift,ih (n+1) k]

theorem closedSub {t} (h : Closed t) (σ) : subst σ t = t := by
  suffices ∀ n t σ, Scoped n t → (∀ i, i < n → σ i = var i) → subst σ t = t from
    this _ _ _ h (fun _ k => (Nat.not_lt_zero _ k).elim)
  intro n t ρ k e
  induction t generalizing n ρ with
  | var i => exact e _ k
  | app a b ih jh =>
    change Scoped n a ∧ Scoped n b at k
    rw [subst_app,ih _ _ k.1 e,jh _ _ k.2 e]
  | lam b ih =>
    rw [subst_lam]
    apply congrArg lam
    apply ih (n+1) _ k
    intro i hi
    cases i with
    | zero => rfl
    | succ i => rw [liftSubst,e i (Nat.lt_of_succ_lt_succ hi)]; rfl

variable {a b c : Tm}

theorem WHStar.join (p : WHStar a b) (q : WHStar b c) : WHStar a c := by
  induction p with
  | refl => exact q
  | tail k _ ih => exact .tail k (ih q)

theorem WHStar.spine (p : WHStar a b) (x : Tm) : WHStar (.app a x) (.app b x) := by
  induction p with
  | refl => exact .refl _
  | tail k _ ih => exact .tail (.app k) ih

theorem chooseLeft (p q) (h : Closed p) : WHStar (.app (.app K p) q) p := by
  refine .tail (.app (.red _ _)) (.tail (.red _ _) ?_)
  simp only [substTop,subst, liftSubst,closedShift h,closedSub h]
  exact .refl _

def nextTest (m) := lam (app (app m (app (app E E) (var 0))) L)

theorem shiftVar (i) : shift 0 (var i) = var (i+1) := by simp [shift]

theorem unfoldTest (a b) (ha : Closed a) (hb : Closed b) :
    WHStar (.app (.app (.app E E) a) b) (.app (.app a (nextTest b)) K) := by
  refine .tail (.app (.app (.red _ _))) (.tail (.app (.red _ _)) (.tail (.red _ _) ?_))
  simp only [substTop,subst,liftSubst,shiftVar,closedShift ha,closedShift hb,closedSub ha,
    closedShift E_closed,closedSub E_closed,closedSub K_closed,closedSub L_closed]
  exact .refl _

theorem successor (a f z) (ha : Closed a) (hf : Closed f) :
    WHStar (.app (.app (.app U a) f) z) (.app f a) := by
  refine .tail (.app (.app (.red _ _))) (.tail (.app (.red _ _)) (.tail (.red _ _) ?_))
  simp only [substTop,subst,liftSubst,shiftVar,closedShift ha,closedShift hf,closedSub ha,closedSub hf]
  exact .refl _

theorem diagTest (n : Nat) :
    WHStar (app (app (app E E) (scott n)) (scott n)) K := by
  induction n with
  | zero =>
    apply (unfoldTest _ _ Z_closed Z_closed).join
    exact .tail (.app (.red _ _)) (.tail (.red _ _) (.refl _))
  | succ n ih =>
    have cn := scott_closed n
    have cs := scott_closed (n+1)
    have cp : Closed (nextTest (scott (n+1))) := by
      have weak (t) (i j) (l : i ≤ j) (h : Scoped i t) : Scoped j t := by
        induction t generalizing i j with
        | var k => exact Nat.lt_of_lt_of_le h l
        | app a b ih jh =>
          change Scoped i a ∧ Scoped i b at h
          exact And.intro (ih _ _ l h.1) (jh _ _ l h.2)
        | lam _ ih => exact ih _ _ (Nat.succ_le_succ l) h
      refine And.intro (And.intro (weak _ 0 1 (by decide) cs) ?_)
        (weak _ 0 1 (by decide) L_closed)
      exact And.intro (weak _ 0 1 (by decide) (And.intro E_closed E_closed : Closed (app E E)))
        (show 0 < 1 by decide)
    apply (unfoldTest _ _ cs cs).join
    apply (successor _ _ _ cn cp).join
    refine .tail (.red _ _) ?_
    simp only [substTop,subst,closedSub cs,closedSub E_closed,closedSub L_closed]
    apply (successor _ _ _ cn (show Closed (app (app E E) (scott n)) from
      ⟨⟨E_closed,E_closed⟩,cn⟩)).join
    exact ih

theorem trueBranch (b x) (hb : Closed b) (hx : Closed x) (p : WHStar b K) :
    WHStar (app (app (app A A) b) x) x := by
  refine .tail (.app (.app (.red _ _))) (.tail (.app (.red _ _)) (.tail (.red _ _) ?_))
  simp only [substTop,subst,liftSubst,shiftVar,closedShift hb,closedSub hb,
    closedShift A_closed,closedSub A_closed]
  apply ((p.spine x).spine _).join
  exact chooseLeft _ _ hx

theorem watchStep (n x) (hx : Closed x) : WHStar (app (app W (scott n)) x) x := by
  refine .tail (.app (.red _ _)) ?_
  exact trueBranch _ _ (And.intro (And.intro (And.intro E_closed E_closed)
    (scott_closed n)) (scott_closed n)) hx (diagTest n)

theorem lengthWH (h : WHStar a b) : ∃ k, WHSteps k a b := by
  induction h with
  | refl => exact ⟨0,rfl⟩
  | tail j _ ih =>
    obtain ⟨k,l⟩ := ih
    exact ⟨k+1,_,j,l⟩

theorem infinite : InfiniteWH T := by
  refine ⟨fun n => app H (scott n),rfl,fun n => ?_⟩
  obtain ⟨k,e⟩ := lengthWH (watchStep n (app H (scott (n+1)))
    (And.intro H_closed (scott_closed _)))
  exact ⟨k+3,by omega,_,.app (.app (.red _ _)),_,.app (.red _ _),_,.red _ _,e⟩

end Tm
end Independent
