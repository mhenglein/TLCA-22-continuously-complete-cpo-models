import EtaGraph
import Context

/-! A λ-interpretation on all environments. A term respects related
environments and varies continuously under a continuous parameter. -/
namespace Independent.Eta

theorem graphCont {F : Point → Map} (c : ∀ z, Cont (fun x => (F x).run z)) :
    Cont (fun x => graph (F x)) := by
  refine ⟨fun _ _ h => graphMono fun z => (c z).mono h,?_⟩
  intro ι s x d l y hy t h
  obtain ⟨k,r⟩ := h
  obtain ⟨i,m⟩ := occurs ((c (base k)).map d) ((c (base k)).lim d l) r
  exact hy i (t := t) ⟨k,m⟩

abbrev Env := Nat → Point
structure Meaning where
  val : Env → Point
  vary (σ : Point → Env) : (∀ i, Cont (fun x => σ x i)) → Cont (fun x => val (σ x))
  resp {c : Bool} {ρ σ : Env} : (∀ i, Rel c (ρ i) (σ i)) → Rel c (val ρ) (val σ)

def bind (b : Meaning) (ρ : Env) : Map where
  run x := b.val (push x ρ)
  cont := b.vary (fun x => push x ρ) fun
    | 0 => cid
    | _+1 => constC _
  rel := fun _ _ _ h => b.resp fun
    | 0 => h
    | _+1 => same _

def abstraction (b : Meaning) : Meaning where
  val ρ := graph (bind b ρ)
  vary σ h := graphCont (F := fun x => bind b (σ x)) fun z =>
    b.vary (fun x => push z (σ x)) fun
      | 0 => constC _
      | i+1 => h i
  resp := by
    intro c ρ σ h i j p q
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
    apply extensional
    intro x
    exact (graphApp (bind (meaning t) ρ) x).trans
      ((h x).trans (graphApp (bind (meaning r) σ) x).symm)

theorem eta (ρ : Env) (p : Point) : (interp.core ρ).N p = p :=
  extensional ((interp.core ρ).n_app p)

theorem ordered (ρ : Env) : (interp.core ρ).Ordered := by
  intro x y h
  rw [eta,eta]
  exact reflect h

theorem selectorMeet (ρ : Env) : interp.SelectorMeet ρ :=
  ⟨meet (interp.val Tm.K ρ) (interp.val Tm.L ρ),
   fun _ h => h.1,fun _ h => h.2,fun _ p q _ h => ⟨p h,q h⟩⟩

/-- Even an infinite range suffices when it has a common upper bound. -/
theorem bounded {f : Point → Point} (c : Cont f) {u : Point} (h : ∀ x, f x ≤ u) :
    Realized f :=
  (criterion f).mpr ⟨c,fun _ _ _ _ => related (h _) (h _)⟩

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

/-! Check the syntactic consequences with the actual de Bruijn substitution
and η rule. Extensionality of arbitrary elements is used in the η case. -/

open Tm in
theorem renameVal (t : Tm) (r : Nat → Nat) (ρ σ : Env) (h : ∀ i, ρ (r i) = σ i) :
    interp.val (rename r t) ρ = interp.val t σ := by
  induction t generalizing r ρ σ with
  | var => exact h _
  | app a b ih jh => rw [rename_app,interp.app,interp.app,ih r ρ σ h,jh r ρ σ h]
  | lam a ih =>
    rw [rename_lam]
    apply interp.xi
    intro d
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => exact h i

theorem shiftVal (t : Tm) (ρ : Env) (x : Point) :
    interp.val (Tm.shift 0 t) (push x ρ) = interp.val t ρ := by
  rw [Tm.sh]
  exact renameVal _ _ _ _ (fun _ => rfl)

open Tm in
theorem substVal (t : Tm) (s : Nat → Tm) (ρ σ : Env)
    (h : ∀ i, interp.val (s i) ρ = σ i) : interp.val (subst s t) ρ = interp.val t σ := by
  induction t generalizing s ρ σ with
  | var => exact h _
  | app a b ih jh => rw [subst_app,interp.app,interp.app,ih s ρ σ h,jh s ρ σ h]
  | lam a ih =>
    rw [subst_lam]
    apply interp.xi
    intro d
    apply ih
    intro i
    cases i with
    | zero => rfl
    | succ i => exact (shiftVal (s i) ρ d).trans (h i)

theorem betaVal {t u} (h : Tm.Beta t u) (ρ : Env) : interp.val t ρ = interp.val u ρ := by
  induction h generalizing ρ with
  | red b a =>
    rw [interp.app,interp.beta,Tm.substTop]
    symm
    apply substVal
    intro i
    cases i <;> rfl
  | appLeft _ ih | appRight _ ih => rw [interp.app,interp.app,ih]
  | lam _ ih => exact interp.xi _ _ _ _ fun _ => ih _

theorem sound {t u} (h : Tm.BetaEta t u) (ρ : Env) : interp.val t ρ = interp.val u ρ := by
  induction h generalizing ρ with
  | refl => rfl
  | symm _ ih => exact (ih ρ).symm
  | trans _ _ ih jh => exact (ih ρ).trans (jh ρ)
  | app _ _ ih jh => rw [interp.app,interp.app,ih,jh]
  | lam _ ih => exact interp.xi _ _ _ _ fun _ => ih _
  | beta h => exact betaVal h ρ
  | eta h =>
    cases h
    apply extensional
    intro x
    rw [interp.beta,interp.app,shiftVal,interp.var]
    rfl

theorem strict :
    (∀ t u, Tm.BetaEta t u → ∀ ρ, interp.val t ρ = interp.val u ρ) ∧
    ¬ Exact interp Tm.BetaEta := ⟨fun _ _ h => sound h,both.2⟩

end Independent.Eta
