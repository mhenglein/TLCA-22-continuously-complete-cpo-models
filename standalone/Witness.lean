import Syntax

/-!
  A closed weak-head divergence witness, independent of the semantic files.

  The states are `J J W (scott n)`, where `scott 0 = Z` and
  `scott (n+1) = U (scott n)`.  The proof below will expose a positive finite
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
theorem S_closed : Closed S := by simp [S, Closed, Closed, Scoped]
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

theorem whsteps_one {t u : Tm} (h : WHBeta t u) : WHSteps 1 t u :=
  ⟨u, h, rfl⟩

theorem whsteps_cons {t u v : Tm} {n : Nat}
    (h : WHBeta t u) (hs : WHSteps n u v) : WHSteps (n + 1) t v :=
  ⟨u, h, hs⟩

theorem whblock_of_steps {t u : Tm} {n : Nat}
    (hn : 0 < n) (h : WHSteps n t u) : WHBlock t u :=
  ⟨n, hn, h⟩

end Tm
end Independent
