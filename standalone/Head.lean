import Diamond

/-! From the diamond to a common reduct, and from an infinite head path
to cancellation of any final argument. -/

namespace Independent.Tm

inductive Many : Tm → Tm → Prop where
  | refl (t) : Many t t
  | step {t u v} : Red t u → Many u v → Many t v

variable {s t u v : Tm}

theorem Red.many (r : Red s t) : Many s t := .step r (.refl _)

theorem Many.trans (h : Many s t) (k : Many t u) : Many s u := by
  induction h with
  | refl => exact k
  | step a _ ih => exact .step a (ih k)

theorem Many.map {f : Tm → Tm} (h : Many s t) (r : ∀ {a b}, Red a b → Red (f a) (f b)) :
    Many (f s) (f t) := by
  induction h with
  | refl => exact .refl _
  | step a _ ih => exact .step (r a) ih

theorem Many.app (h : Many s t) (k : Many u v) : Many (.app s u) (.app t v) :=
  (h.map (f := fun x => .app x u) (fun e => e.app (.refl _))).trans
    (k.map (f := fun x => .app t x) (fun e => (.refl _ : Red t t).app e))

theorem strip (h : Many s t) (j : Red s u) : ∃ z, Red t z ∧ Many u z := by
  induction h generalizing u with
  | refl => exact ⟨_,j,.refl _⟩
  | step k _ ih =>
    obtain ⟨w,a,b⟩ := diamond _ k j
    obtain ⟨z,i,l⟩ := ih a
    exact ⟨z,i,.step b l⟩

theorem joinMany (h : Many s t) (j : Many s u) : ∃ z, Many t z ∧ Many u z := by
  induction j generalizing t with
  | refl => exact ⟨_,.refl _,h⟩
  | step k _ ih =>
    obtain ⟨w,a,b⟩ := strip h k
    obtain ⟨z,i,l⟩ := ih b
    exact ⟨z,.step a i,l⟩

theorem Beta.redPar (h : Beta s t) : Red s t := by
  induction h with
  | red => exact Red.beta (.refl _) (.refl _)
  | appLeft _ ih => exact ih.app (.refl _)
  | appRight _ ih => exact Red.app (.refl _) ih
  | lam _ ih => exact ih.lam

theorem common (h : BetaEta s t) : ∃ z, Many s z ∧ Many t z := by
  induction h with
  | refl => exact ⟨_,.refl _,.refl _⟩
  | symm _ ih =>
    obtain ⟨z,i,j⟩ := ih
    exact ⟨z,j,i⟩
  | trans _ _ ih jh =>
    obtain ⟨_,i,j⟩ := ih
    obtain ⟨_,k,l⟩ := jh
    obtain ⟨z,a,b⟩ := joinMany j k
    exact ⟨z,i.trans a,l.trans b⟩
  | app _ _ ih jh =>
    obtain ⟨_,i,j⟩ := ih
    obtain ⟨_,k,l⟩ := jh
    exact ⟨_,i.app k,j.app l⟩
  | lam _ ih =>
    obtain ⟨z,i,j⟩ := ih
    exact ⟨.lam z,i.map Red.lam,j.map Red.lam⟩
  | beta k => exact ⟨_,k.redPar.many,.refl _⟩
  | eta k =>
    cases k
    exact ⟨_,(Red.eta (.refl _)).many,.refl _⟩

theorem WHBeta.unique (h : WHBeta s t) (k : WHBeta s u) : t = u := by
  induction h generalizing u with
  | red =>
    cases k with
    | red => rfl
    | app e => cases e
  | app j ih =>
    cases k with
    | red => cases j
    | app e => rw [ih e]

def Ready (t : Tm) := (∃ b, t = lam b) ∨ ∃ s, WHBeta t s

theorem Ready.app (h : Ready s) (t) : Ready (.app s t) := by
  rcases h with ⟨b,rfl⟩ | ⟨r,k⟩
  · exact .inr ⟨_,.red _ _⟩
  · exact .inr ⟨_,.app k⟩

theorem Par.ready {n} (p : Par n s t) (h : Ready t) : Ready s := by
  induction p with
  | var => exact h
  | lam | eta => exact .inl ⟨_,rfl⟩
  | beta => exact .inr ⟨_,.red _ _⟩
  | app _ _ ih _ =>
    apply Ready.app
    apply ih
    rcases h with ⟨_,e⟩ | ⟨_,e⟩
    · contradiction
    · cases e with
      | red => exact .inl ⟨_,rfl⟩
      | app j => exact .inr ⟨_,j⟩

/-- A head step either survives the parallel step or consumes some of
its cost. Instantiation needs the full multiplicity of the bound variable. -/
theorem simulate {n} (h : WHBeta s t) (p : Par n s u) :
    (∃ v, WHBeta u v ∧ Red t v) ∨ (∃ m, m < n ∧ Par m t u) := by
  induction h generalizing u n with
  | red b a =>
    cases p with
    | beta j k => exact .inr ⟨_,Nat.lt_succ_self _,j.instantiate k⟩
    | @app j k _ _ _ _ l r =>
      cases l with
      | lam z => exact .inl ⟨_,.red _ _,_,z.instantiate r⟩
      | @eta n f f' z =>
        have e : substTop a (app (shift 0 f) (var 0)) = app f a :=
          congrArg (fun t => app t a) (unshift a f)
        rw [e]
        exact .inr ⟨n+k,by omega,.app z r⟩
  | app j ih =>
    cases p with
    | beta => cases j
    | @app n k _ _ _ _ l r =>
      rcases ih l with ⟨w,a,b⟩ | ⟨m,e,t⟩
      · exact .inl ⟨_,.app a,b.app ⟨_,r⟩⟩
      · exact .inr ⟨m+k,by omega,.app t r⟩

theorem reflects {s t : Tm} {n k b} (p : Par n s t) (h : WHSteps k t (.lam b)) :
    ReachesLambda s := by
  have ready : Ready t := by
    cases k with
    | zero => exact .inl ⟨_,h⟩
    | succ =>
      obtain ⟨v,j,_⟩ := WHSteps.succ h
      exact .inr ⟨_,j⟩
  rcases p.ready ready with ⟨v,rfl⟩ | ⟨v,j⟩
  · exact ⟨_,.refl _⟩
  suffices ReachesLambda v by
    obtain ⟨a,e⟩ := this
    exact ⟨a,.tail j e⟩
  rcases simulate j p with ⟨w,a,m,r⟩ | ⟨m,l,r⟩
  · cases k with
    | zero =>
      have e := WHSteps.zero _ _ h
      subst t
      cases a
    | succ =>
      obtain ⟨y,g,d⟩ := WHSteps.succ h
      cases a.unique g
      exact reflects r d
  · exact reflects r h
termination_by (k,n)
decreasing_by all_goals subst_vars; decreasing_tactic

theorem Red.noHead (r : Red s t) (h : NoHeadLambda s) : NoHeadLambda t := by
  rintro ⟨b,k⟩
  obtain ⟨n,l⟩ := WHStar.len k
  obtain ⟨_,p⟩ := r
  exact h (reflects p l)

theorem InfiniteWH.diverges (h : InfiniteWH t) : NoHeadLambda t := by
  obtain ⟨s,rfl,step⟩ := h
  have consume {u v b n k} (p : WHSteps n u v) (q : WHSteps k u (.lam b)) :
      ∃ j, k = n + j ∧ WHSteps j v (.lam b) := by
    induction n generalizing u k with
    | zero =>
      cases WHSteps.zero _ _ p
      exact ⟨_,(Nat.zero_add _).symm,q⟩
    | succ n ih =>
      obtain ⟨r,i,l⟩ := WHSteps.succ p
      cases k with
      | zero =>
        cases WHSteps.zero _ _ q
        cases i
      | succ k =>
        obtain ⟨_,f,g⟩ := WHSteps.succ q
        cases i.unique f
        obtain ⟨j,a,e⟩ := ih l g
        exact ⟨j,by omega,e⟩
  rintro ⟨b,k⟩
  obtain ⟨n,l⟩ := WHStar.len k
  suffices ∀ n i, ¬ WHSteps n (s i) (.lam b) from this n 0 l
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i j
    obtain ⟨m,hm,e⟩ := step i
    obtain ⟨r,a,y⟩ := consume e j
    exact ih r (by omega) (i+1) y

def Normal (a) := ∀ ⦃t⦄, Red a t → t = a

variable {a b : Tm}

theorem stepConv {n} (p : Par n a b) : BetaEta a b := by
  induction p with
  | var => exact .refl _
  | lam _ h => exact .lam h
  | app _ _ h j => exact .app h j
  | beta _ _ h j => exact .trans (.app (.lam h) j) (.beta (.red _ _))
  | eta _ h => exact .trans (.eta (.red _)) h

theorem manyConv (p : Many a b) : BetaEta a b := by
  induction p with
  | refl => exact .refl _
  | step q _ ih =>
    obtain ⟨_,r⟩ := q
    exact .trans (stepConv r) ih

/-- The last argument of a divergent prefix can reduce, but cannot disappear. -/
theorem track (h : NoHeadLambda a) (e : Many (.app a b) v) :
    ∃ r s, v = .app r s ∧ Many b s := by
  generalize eq : app a b = w at e
  induction e generalizing a b with
  | refl => exact ⟨_,_,eq.symm,.refl _⟩
  | step r _ ih =>
    subst_vars
    rcases r.atApp with ⟨x,y,rfl,i,j⟩ | ⟨c,_,_,rfl,_,_⟩
    · obtain ⟨l,s,u,t⟩ := ih (i.noHead h) (b := y) rfl
      exact ⟨l,s,u,.step j t⟩
    · exact (h ⟨c,.refl _⟩).elim

/-- A prefix that cannot expose a lambda can be cancelled from βη conversion. -/
theorem cancelHead (h : NoHeadLambda a) :
    BetaEta (.app a u) (.app a v) ↔ BetaEta u v := by
  refine ⟨fun e => ?_,fun p => .app (.refl _) p⟩
  obtain ⟨w,i,j⟩ := common e
  obtain ⟨_,_,rfl,r⟩ := track h i
  obtain ⟨_,_,k,s⟩ := track h j
  cases k
  exact .trans (manyConv r) (.symm (manyConv s))

theorem normK : Normal K := by
  intro t k
  rcases Red.atLam k with ⟨_,rfl,j⟩ | ⟨_,e,_⟩
  · rcases j.atLam with ⟨_,rfl,j'⟩ | ⟨_,e,_⟩
    · rw [j'.atVar]
      rfl
    · contradiction
  · contradiction

theorem normI : Normal I := by
  intro t k
  rcases Red.atLam k with ⟨_,rfl,j⟩ | ⟨_,e,_⟩
  · rw [j.atVar]
    rfl
  · contradiction

theorem normalPair : ¬ BetaEta K I := by
  have fixed {a b} (n : Normal a) (k : Many a b) : b = a := by
    induction k with
    | refl => rfl
    | step p _ ih => cases n p; exact ih n
  intro e
  obtain ⟨_,h,k⟩ := common e
  have eq := (fixed normK h).symm.trans (fixed normI k)
  cases eq

theorem separation (h : InfiniteWH t) : ¬ BetaEta (.app t K) (.app t I) :=
  fun e => normalPair ((cancelHead h.diverges).mp e)

theorem BetaConv.weaken (h : BetaConv s t) : BetaEta s t := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh
  | app _ _ ih jh => exact .app ih jh
  | lam _ ih => exact .lam ih
  | beta k => exact .beta k

end Independent.Tm
