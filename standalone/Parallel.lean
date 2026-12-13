import Substitution

/-! Parallel βη reduction. An index counts contracted redexes,
multiplying the cost of a β argument by its surviving uses. -/

namespace Independent.Tm
inductive Par : Nat → Tm → Tm → Prop where
  | var (i) : Par 0 (.var i) (.var i)
  | lam {n b b'} : Par n b b' → Par n (.lam b) (.lam b')
  | app {n m f f' a a'} : Par n f f' → Par m a a' → Par (n+m) (.app f a) (.app f' a')
  | beta {n m b b' a a'} : Par n b b' → Par m a a' →
      Par (n + uses b' * m + 1) (.app (.lam b) a) (substTop a' b')
  | eta {n f f'} : Par n f f' →
      Par (n+1) (.lam (.app (shift 0 f) (.var 0))) f'

variable {n m : Nat} {s t u v : Tm}

theorem Par.id (t : Tm) : Par 0 t t := by
  induction t with
  | var i => exact .var _
  | lam _ ih => exact .lam ih
  | app _ _ ih jh => exact Par.app ih jh

theorem Par.ren (h : Par n t u) (r) : Par n (rename r t) (rename r u) := by
  induction h generalizing r with
  | var i => exact .var _
  | lam _ ih => exact .lam (ih _)
  | app _ _ ih jh => exact .app (ih _) (jh _)
  | beta _ _ ih jh =>
    rw [ren_top]
    simpa only [uses_lift,rename_lam,rename_app] using Par.beta (ih (liftRen r)) (jh r)
  | eta _ ih =>
    simp only [rename_lam,rename_app,ren_shift,rename_var,liftRen]
    exact .eta (ih _)

theorem Par.shifts (h : Par n t u) : Par n (shift 0 t) (shift 0 u) := by
  rw [sh,sh]
  exact h.ren _

theorem Par.sub (h : Par n t u) {w σ τ} (e : ∀ i, Par (w i) (σ i) (τ i)) :
    Par (n + cost w u) (subst σ t) (subst τ u) := by
  have lift {w σ τ} (l : ∀ i, Par (w i) (σ i) (τ i)) :
      ∀ i, Par (cons 0 w i) (liftSubst σ i) (liftSubst τ i) := by
    intro i
    cases i with
    | zero => exact .var _
    | succ i => exact (l i).shifts
  induction h generalizing w σ τ with
  | var i => simpa only [cost,Nat.zero_add,subst_var] using e i
  | lam _ ih => exact .lam (ih (lift e))
  | @app n m f f' a a' _ _ ih jh =>
    rw [cost,show n+m+(cost w f'+cost w a') = n+cost w f'+(m+cost w a') by omega]
    exact .app (ih e) (jh e)
  | @beta n m b b' a a' _ _ ih jh =>
    rw [sub_top,cost_top,show n + uses b' * m + 1 + (cost (cons 0 w) b' +
      uses b' * cost w a') = n + cost (cons 0 w) b' +
        uses b' * (m + cost w a') + 1 by rw [Nat.mul_add]; omega]
    simpa only [uses_sub,subst_lam,subst_app] using Par.beta (ih (lift e)) (jh e)
  | @eta n f f' _ ih =>
    simp only [subst_lam,subst_app,sub_shift,subst_var,liftSubst]
    rw [show n+1+cost w f' = n+cost w f'+1 by omega]
    exact .eta (ih e)

theorem Par.instantiate (h : Par n t u) (k : Par m s v) :
    Par (n + uses u * m) (substTop s t) (substTop v u) := by
  have e (i) : Par (cons m (fun _ => 0) i) (cons s Tm.var i) (cons v Tm.var i) := by
    cases i
    · exact k
    · exact .var _
  have p := h.sub e
  have eq : cost (cons m (fun _ => 0)) u = uses u * m := by
    have g : (fun i => 0 + one i * m) = cons m (fun _ => 0) := by
      funext i; cases i <;> simp [one,cons]
    rw [← g,cost_lin,cost_zero,Nat.zero_add]
    rfl
  rw [eq] at p
  exact p

theorem Par.fresh (h : Par n t u) (w) (e : cost w t = 0) : cost w u = 0 := by
  induction h generalizing w with
  | var => exact e
  | lam _ ih => exact ih _ e
  | @app _ _ a _ b _ _ _ ih jh =>
    rw [cost] at e
    rw [cost,ih w (by omega),jh w (by omega)]
  | @beta _ _ b _ a _ _ _ ih jh =>
    rw [cost,cost] at e
    rw [cost_top,ih (cons 0 w) (by omega),jh w (by omega),Nat.mul_zero]
  | eta _ ih =>
    rw [cost,cost,cost_shift] at e
    exact ih w (by omega)

def Red (s t : Tm) := ∃ n, Par n s t

theorem Red.refl (s) : Red s s := ⟨0,.id _⟩
theorem Red.lam (h : Red s t) : Red (.lam s) (.lam t) := by
  obtain ⟨_,p⟩ := h
  exact ⟨_,.lam p⟩
theorem Red.app (h : Red s t) (k : Red u v) : Red (.app s u) (.app t v) := by
  obtain ⟨_,p⟩ := h
  obtain ⟨_,q⟩ := k
  exact ⟨_,.app p q⟩
theorem Red.beta (h : Red s t) (k : Red u v) :
    Red (.app (.lam s) u) (substTop v t) := by
  obtain ⟨_,p⟩ := h
  obtain ⟨_,q⟩ := k
  exact ⟨_,.beta p q⟩
theorem Red.eta (h : Red s t) : Red (.lam (.app (shift 0 s) (.var 0))) t := by
  obtain ⟨_,p⟩ := h
  exact ⟨_,.eta p⟩
theorem Red.inst (h : Red s t) (k : Red u v) :
    Red (substTop u s) (substTop v t) := by
  obtain ⟨_,p⟩ := h
  obtain ⟨_,q⟩ := k
  exact ⟨_,p.instantiate q⟩

theorem Red.back (h : Red (shift 0 s) t) :
    ∃ v, t = shift 0 v ∧ Red s v := by
  obtain ⟨_,p⟩ := h
  have e : uses t = 0 := p.fresh one (by rw [one,cost_shift,cost_zero])
  refine ⟨substTop I t,(reshift e _).symm,?_⟩
  have k := p.instantiate (Par.id I)
  rw [unshift] at k
  exact ⟨_,k⟩

end Independent.Tm
