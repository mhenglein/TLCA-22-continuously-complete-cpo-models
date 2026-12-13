import Cliques
import Context

/-! A λ-interpretation on all environments. A term respects related
environments and varies continuously under a continuous parameter. -/
namespace Independent.Web

theorem graphCont {F : Point → Map} (c : ∀ z, Cont (fun x => (F x).run z)) :
    Cont (fun x => graph (F x)) := by
  refine ⟨fun _ _ h => graphMono fun z => (c z).mono h,?_⟩
  intro ι s x d l y hy t h
  cases t with
  | atom => cases h
  | rule u a =>
    obtain ⟨z,hz,k⟩ := h
    obtain ⟨i,m⟩ := occurs ((c z).map d) ((c z).lim d l) k
    exact hy i (t := .rule u a) ⟨z,hz,m⟩

abbrev Env := Nat → Point
structure Meaning where
  val : Env → Point
  vary (σ : Point → Env) : (∀ i, Cont (fun x => σ x i)) → Cont (fun x => val (σ x))
  resp {ρ σ : Env} : (∀ i, Rel (ρ i) (σ i)) → Rel (val ρ) (val σ)

def bind (b : Meaning) (ρ : Env) : Map where
  run x := b.val (push x ρ)
  cont := b.vary (fun x => push x ρ) fun
    | 0 => cid
    | _+1 => constC _
  rel := fun _ _ h => b.resp fun
    | 0 => h
    | _+1 => same _

def abstraction (b : Meaning) : Meaning where
  val ρ := graph (bind b ρ)
  vary σ h := graphCont (F := fun x => bind b (σ x)) fun z =>
    b.vary (fun x => push z (σ x)) fun
      | 0 => constC _
      | i+1 => h i
  resp := by
    intro ρ σ h i j p q
    apply rowsRel (f := (bind b ρ).run) (g := (bind b σ).run) _ p q
    intro x y r
    apply b.resp (ρ := push x ρ) (σ := push y σ)
    intro k
    cases k with
    | zero => exact r
    | succ k => exact h k

def meaning : Tm → Meaning
  | .var i => ⟨fun ρ => ρ i,fun _ h => h i,fun h => h i⟩
  | .app t s =>
    let p := meaning t
    let q := meaning s
    ⟨fun ρ => p.val ρ ⬝ q.val ρ,
      fun σ h => (p.vary σ h).ap (q.vary σ h),
      fun h => applyRel (p.resp h) (q.resp h)⟩
  | .lam b => abstraction (meaning b)

def interp : Interpretation Point where
  val t := (meaning t).val
  var _ _ := rfl
  app _ _ _ := rfl
  beta t ρ d := graphApp (bind (meaning t) ρ) d
  xi t r ρ σ h := by
    change graph (bind (meaning t) ρ) = graph (bind (meaning r) σ)
    apply Pos.anti
    · apply graphMono
      intro x
      change (meaning t).val (push x ρ) ≤ (meaning r).val (push x σ)
      rw [h x]
      exact rr
    · apply graphMono
      intro x
      change (meaning r).val (push x σ) ≤ (meaning t).val (push x ρ)
      rw [h x]
      exact rr

theorem orderedAbs {x y} (p : interp.Abs x) (q : interp.Abs y)
    (h : ∀ t, x ⬝ t ≤ y ⬝ t) : x ≤ y := by
  obtain ⟨u,ρ,rfl⟩ := p
  obtain ⟨v,σ,rfl⟩ := q
  change graph (bind (meaning u) ρ) ≤ graph (bind (meaning v) σ)
  apply graphMono
  intro t
  have l := h t
  rw [interp.beta,interp.beta] at l
  exact l

theorem ordered (ρ : Env) : (interp.core ρ).Ordered := by
  intro x y h
  apply orderedAbs (interp.absS ρ _ _) (interp.absS ρ _ _)
  intro t
  change (interp.core ρ).N x ⬝ t ≤ (interp.core ρ).N y ⬝ t
  rw [Core.n_app,Core.n_app]
  exact h t

theorem selectorMeet (ρ : Env) : interp.SelectorMeet ρ :=
  ⟨meet (interp.val Tm.K ρ) (interp.val Tm.L ρ),
   fun _ h => h.1,fun _ h => h.2,fun _ p q _ h => ⟨p h,q h⟩⟩

/-- Even an infinite range suffices when it has a common upper bound. -/
theorem bounded {f : Point → Point} (c : Cont f) {u : Point} (h : ∀ x, f x ≤ u) :
    Realized f :=
  (criterion f).mpr ⟨c,fun _ _ _ => related (h _) (h _)⟩

theorem binary : Binary Point := by
  classical
  intro p hp a b ab
  refine bounded (hp.branch (constC a) (constC b) (fun _ _ => ab)) (u := b) ?_
  intro t
  split
  · exact ab
  · exact rr

theorem collapse (ρ : Env) (n) : Tm.Collapse interp ρ n :=
  Tm.collapseOfMeet interp ρ (ordered ρ) (interp.core ρ).limitsOfComplete
    (selectorMeet ρ) binary n

theorem both : ¬ Exact interp Tm.BetaConv ∧ ¬ Exact interp Tm.BetaEta :=
  exclude interp (fun _ => bottom) (collapse _ 0)

end Independent.Web
