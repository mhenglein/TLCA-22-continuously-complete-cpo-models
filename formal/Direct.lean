import Scott.TermCore
import Scott.Tail
import Scott.WitnessSeparation
import Scott.Lower
import Scott.MaxBounds
import Mathlib.Data.Fintype.Powerset
import Mathlib.Basic.Finite.Prod
import Mathlib.Order.Preorder.Finite

/-! An ambient version of Xuyang Peng's finite tests (Lemma 3.1).
No principal lattice or transferred compactness instance is needed. -/
namespace TLCA22.Direct
open Scott Set
open scoped Classical
universe u
variable {D : Type u} [CompletePartialOrder D] {M : Model D} (C : Core M)

private noncomputable def switch (P : D → Prop)
    (down : ∀ {s t}, s ≤ t → P t → P s)
    (closed : ∀ {s : Set D} {x}, s.Nonempty → DirectedOn (· ≤ ·) s →
      IsLUB s x → (∀ y ∈ s, P y) → P x) {lo hi : D} (h : lo ≤ hi) : SC D D := by
  refine ⟨fun y => if P y then lo else hi, ?_⟩
  intro s hn hd x hx
  constructor
  · rintro _ ⟨y, hy, rfl⟩
    dsimp only
    split <;> split
    · exact le_rfl
    · exact h
    · next n e => exact False.elim (n (down (hx.1 hy) e))
    · exact le_rfl
  · intro b hb
    by_cases e : P x
    · obtain ⟨y, hy⟩ := hn
      simpa only [ite_eq_left e, ite_eq_left (down (hx.1 hy) e)] using hb (mem_image_of_mem _ hy)
    · obtain ⟨y, hy, he⟩ : ∃ y ∈ s, ¬ P y := by
        by_contra! all
        exact e (closed hn hd hx all)
      simpa only [ite_eq_right e, ite_eq_right he] using hb (mem_image_of_mem _ hy)

private def Good (M : Model D) (q : D) (E : Set D) (t : D) :=
  ∀ v ∈ E, t ≤ v ∨ M.app t v ≤ q

private lemma down {s t q : D} {E : Set D} (h : s ≤ t) (ht : Good M q E t) :
    Good M q E s :=
  fun v hv => (ht v hv).imp (h.trans ·) ((M.app_mono h le_rfl).trans ·)

private noncomputable def test {x : D} (hx : x ∈ C.A) (q : D) (E : Set D) : SC D D := by
  refine switch (Good M q E) down ?_ (C.row hx q).1.2.1
  intro s t hn hd ha all v hv
  by_cases e : t ≤ v
  · exact Or.inl e
  obtain ⟨z,hz,nz⟩ : ∃ z ∈ s, ¬ z ≤ v := by
    by_contra! h
    exact e (ha.2 h)
  apply Or.inr
  apply ((M.sc_left v) hn hd ha).2
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨w, hw, yw, zw⟩ := hd _ hy _ hz
  exact (M.app_mono yw le_rfl).trans ((all w hw v hv).resolve_left (fun a => nz (zw.trans a)))

private lemma shrink {q t : D} (E : Finset D) (ht : t ∈ C.A) (nt : ¬ t ≤ q) :
    ∃ k ∈ C.A, k ≤ t ∧ ¬ k ≤ q ∧ Good M q E k := by
  induction E using Finset.induction with
  | empty => exact ⟨t, ht, le_rfl, nt, by simp [Good]⟩
  | @insert v E _ ih =>
    obtain ⟨k,hk,kt,nk,ok⟩ := ih
    by_cases h : M.app k v ≤ q
    · refine ⟨k,hk,kt,nk,fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Or.inr h
      · exact ok w hw
    · obtain ⟨ha,ak,av⟩ := (C.row hk v).1
      refine ⟨_,ha,ak.trans kt,h,fun w hw => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact Or.inl av
      · exact down ak ok w hw

/-- One point survives every test. The threshold q need not be in the core. -/
theorem survivor {x q : D} (hx : x ∈ C.A) (n : ¬ x ≤ q) :
    ∃ k ∈ C.A, k ≤ x ∧ ¬ k ≤ q ∧ ∀ u, k ≤ u ∨ M.app k u ≤ q := by
  let f := fun E : Finset D => test C hx q E
  let g := test C hx q univ
  have mono {E F : Set D} (h : E ⊆ F) : test C hx q E ≤ test C hx q F := by
    intro t
    change (if Good M q E t then M.app x q else x) ≤
      if Good M q F t then M.app x q else x
    by_cases e : Good M q F t
    · rw [ite_eq_left e, ite_eq_left (show Good M q E t from fun v hv => e v (h hv))]
    · rw [ite_eq_right e]
      split
      · exact (C.row hx q).1.2.1
      · exact le_rfl
  have inc : Monotone f := fun _ _ h => mono (Finset.coe_subset.mpr h)
  have sup : IsLUB (range f) g := by
    refine ⟨by rintro _ ⟨E,rfl⟩; exact mono (subset_univ _), ?_⟩
    intro b hb t
    have step (E : Finset D) : (if Good M q E t then M.app x q else x) ≤ b.val t :=
      hb (mem_range_self E) t
    change (if Good M q univ t then M.app x q else x) ≤ b.val t
    by_cases h : Good M q univ t
    · rw [ite_eq_left h]
      simpa [Good] using step ∅
    · obtain ⟨v,hv⟩ : ∃ v, ¬ Good M q (↑({v} : Finset D)) t := by
        by_contra! e
        exact h (fun v _ => e v v (Finset.mem_singleton_self _))
      rw [ite_eq_right h]
      simpa only [ite_eq_right hv] using step {v}
  have bound (E : Finset D) : M.app x (M.G (f E)) ≤ q := by
    by_contra bad
    obtain ⟨k,hk,kt,nk,ok⟩ := shrink C E (C.row hx _).1.1 bad
    have kg := kt.trans (C.row hx _).1.2.2
    have le : k ≤ (f E).val k :=
      (C.idem hk).ge.trans ((M.app_mono kg le_rfl).trans_eq (M.beta _ _))
    change k ≤ if Good M q E k then M.app x q else x at le
    rw [ite_eq_left ok] at le
    exact nk (le.trans (C.row hx q).1.2.2)
  have lim : M.app x (M.G g) ≤ q := by
    apply ((M.contG.comp (M.sc_right x)) (range_nonempty f) inc.directed_le.directedOn_range sup).2
    rintro _ ⟨_,⟨E,rfl⟩,rfl⟩
    exact bound E
  by_contra none
  have le : M.F x ≤ g := by
    intro t
    change M.app x t ≤ if Good M q univ t then M.app x q else x
    obtain ⟨h,ax,at'⟩ := (C.row hx t).1
    split
    · next ok =>
      apply (C.row hx q).2
      refine ⟨h, ax, ?_⟩
      by_contra nq
      exact none ⟨_,h,ax,nq,fun u => down at' ok u (mem_univ _)⟩
    · exact ax
  exact n (((C.row hx _).2 ⟨hx,le_rfl,(C.eta hx).trans (M.contG.monotone le)⟩).trans lim)

/-- Relative to core inputs, but taking the supremum in D. -/
def Prime (k : D) : Prop :=
  ∀ S : Set D, S ⊆ C.A → ∀ z, IsLUB S z → k ≤ z → ∃ s ∈ S, k ≤ s

theorem separate {x q : D} (hx : x ∈ C.A) (n : ¬ x ≤ q) :
    ∃ k ∈ C.A, k ≤ x ∧ ¬ k ≤ q ∧ IsCompactElement k ∧ Prime C k := by
  obtain ⟨k,hk,kx,nk,ok⟩ := survivor C hx n
  refine ⟨k,hk,kx,nk,?_,?_⟩
  · intro s z hn hd hz kz
    by_contra! none
    apply nk
    apply ((C.idem hk).ge.trans (M.app_mono le_rfl kz)).trans
    apply (M.sc_right k hn hd hz).2
    rintro _ ⟨a,ha,rfl⟩
    exact (ok a).resolve_left (none a ha)
  · obtain ⟨b,hb⟩ := C.bounded
    let h := switch (fun t => t ≤ k) (fun e u => e.trans u)
      (fun _ _ ht all => ht.2 all) ((C.row hk q).1.2.1.trans (hb k hk))
    intro S sub z sup kz
    by_contra! none
    have bound : M.G h ∈ upperBounds S := by
      intro s hs
      apply (C.eta (sub hs)).trans
      apply M.contG.monotone
      intro t
      change M.app s t ≤ if t ≤ k then M.app k q else b
      obtain ⟨ha,as',at'⟩ := (C.row (sub hs) t).1
      split
      · next tk =>
        have ak := at'.trans tk
        have aq := ((C.row hk s).2 ⟨ha,ak,as'⟩).trans ((ok s).resolve_left (none s hs))
        exact (C.row hk q).2 ⟨ha,ak,aq⟩
      · exact hb _ ha
    have e : k ≤ h.val k :=
      (C.idem hk).ge.trans ((M.app_mono (kz.trans (sup.2 bound)) le_rfl).trans_eq (M.beta h k))
    change k ≤ if k ≤ k then M.app k q else b at e
    rw [ite_eq_left le_rfl] at e
    exact nk (e.trans (C.row hk q).1.2.2)

/-- A finite set of compact observations below p suffices when p is compact. -/
abbrev Below (p : D) := {t : D // t ∈ C.A ∧ t ≤ p}

theorem finite {p : D} (hp : p ∈ C.A) (kp : IsCompactElement p) :
    Finite (Below C p) := by
  let bits (E : Finset D) (t : D) :=
    {a | a ∈ E ∧ a ∈ C.A ∧ a ≤ p ∧ IsCompactElement a ∧ a ≤ t}
  have ex (E : Finset D) (t : D) : ∃ z, IsLUB (bits E t) z := by
    obtain ⟨z,_,hz⟩ := C.bounded_lub (S := bits E t) (fun _ h => h.2.1) hp
      (fun _ h => h.2.2.1)
    exact ⟨z,hz⟩
  choose cut lub using ex
  have sc (E : Finset D) : ScottContinuous (cut E) := by
    intro s hn hd x hx
    constructor
    · rintro _ ⟨y,hy,rfl⟩
      apply (lub E y).2
      rintro a ⟨m,h,l,k,e⟩
      exact (lub E x).1 ⟨m,h,l,k,e.trans (hx.1 hy)⟩
    · intro b hb
      apply (lub E x).2
      rintro a ⟨m,h,l,k,e⟩
      obtain ⟨y,hy,ay⟩ := k s x hn hd hx e
      exact ((lub E y).1 ⟨m,h,l,k,ay⟩).trans (hb (mem_image_of_mem _ hy))
  let f (E : Finset D) : SC D D := ⟨cut E, sc E⟩
  have inc : Monotone f := by
    intro E F ef t
    apply (lub E t).2
    intro a ha
    exact (lub F t).1 ⟨ef ha.1, ha.2⟩
  have sup : IsLUB (range f) (M.F p) := by
    constructor
    · rintro _ ⟨E,rfl⟩ t
      exact (lub E t).2 (fun _ h => (C.row hp t).2 ⟨h.2.1,h.2.2.1,h.2.2.2.2⟩)
    · intro b hb t
      by_contra bad
      obtain ⟨ht,tp,tt⟩ := (C.row hp t).1
      obtain ⟨k,hk,kt,nk,ck,_⟩ := separate C ht bad
      exact nk (((lub {k} t).1 ⟨Finset.mem_singleton_self _,hk,kt.trans tp,ck,kt.trans tt⟩).trans
        (hb (mem_range_self {k}) t))
  have hn := range_nonempty f
  have hd := inc.directed_le.directedOn_range
  obtain ⟨_,⟨_,⟨E,rfl⟩,rfl⟩,he⟩ :=
    kp _ _ (hn.image M.G) (hd.mono_comp M.contG.monotone) (M.contG hn hd sup) (C.eta hp)
  let code (t : Below C p) := {a : E | a.val ≤ t.val}
  have reflect {t u : Below C p} (eq : code t = code u) : t ≤ u := by
    have step : t.val ≤ cut E t.val := ((C.row hp t.val).2
      ⟨t.property.1,t.property.2,le_rfl⟩).trans ((M.app_mono he le_rfl).trans_eq (M.beta _ _))
    apply step.trans
    apply (lub E t.val).2
    intro a ha
    have mem : (⟨a,ha.1⟩ : E) ∈ code t := ha.2.2.2.2
    rw [eq] at mem
    exact mem
  exact Finite.of_injective code fun _ _ h => le_antisymm (reflect h) (reflect h.symm)

private theorem inherits {p : D} (hp : p ∈ C.A) (kp : IsCompactElement p)
    (r : Below C p) : IsCompactElement r.val := by
  have : Finite (Below C p) := finite C hp kp
  have kr := IsCompactElement.of_wellFoundedGT r
  let project (t : D) : Below C p :=
    ⟨_,(C.row hp t).1.1,(C.row hp t).1.2.1⟩
  have mono : Monotone project := fun _ _ h => M.app_mono le_rfl h
  intro S z hn hd hz rz
  have sup : IsLUB (project '' S) (project z) := by
    apply IsLUB.of_image (f := Subtype.val) (fun {_ _} => Iff.rfl)
    rw [image_image]
    exact M.sc_right p hn hd hz
  obtain ⟨_,⟨y,hy,rfl⟩,ry⟩ := kr _ _ (hn.image _) (hd.mono_comp mono) sup
    ((C.row hp z).2 ⟨r.property.1,r.property.2,rz⟩)
  exact ⟨y,hy,(show r.val ≤ M.app p y from ry).trans (C.row hp y).1.2.2⟩

/-- Peng's minimal-pair argument, using only the ambient finite test above. -/
private theorem join {p q : D} (hp : p ∈ C.A) (hq : q ∈ C.A)
    (kp : IsCompactElement p) (kq : IsCompactElement q) :
    ∃ z ∈ C.A, IsLUB ({p,q} : Set D) z := by
  have : Finite (Below C p) := finite C hp kp
  have : Finite (Below C q) := finite C hq kq
  let bad : Set (Below C p × Below C q) :=
    {r | ¬ ∃ z ∈ C.A, IsLUB ({r.1.val,r.2.val} : Set D) z}
  by_contra no
  have ex : bad.Nonempty := ⟨(⟨p,hp,le_rfl⟩,⟨q,hq,le_rfl⟩),no⟩
  obtain ⟨⟨a,b⟩,fail,minimal⟩ := (Set.toFinite bad).exists_minimal ex
  have ha := a.property.1
  have hb := b.property.1
  have sub : ({a.val,b.val} : Set D) ⊆ C.A := by
    rintro _ (rfl|rfl) <;> assumption
  apply fail
  suffices h : ∃ z ∈ C.A, a.val ≤ z ∧ b.val ≤ z by
    obtain ⟨z,hz,az,bz⟩ := h
    exact C.bounded_lub sub hz (by rintro _ (rfl|rfl) <;> assumption)
  apply C.bounds_pair ha hb (inherits C hp kp a) (inherits C hq kq b)
  intro x out
  obtain ⟨u,ua,ux⟩ := (C.row ha x).1
  obtain ⟨v,vb,vx⟩ := (C.row hb x).1
  by_contra smaller
  let pair : Below C p × Below C q :=
    (⟨_,u,ua.trans a.property.2⟩,⟨_,v,vb.trans b.property.2⟩)
  have e := minimal (show pair ∈ bad from smaller) ⟨ua,vb⟩
  exact out ⟨le_trans e.1 ux,le_trans e.2 vx⟩

theorem maximum : ∃ z, IsGreatest C.A z := by
  let S := {x ∈ C.A | IsCompactElement x}
  have ne : S.Nonempty := by
    obtain ⟨x,hx⟩ := C.ne
    obtain ⟨h,_,b⟩ := (C.row hx ⊥).1
    exact ⟨⊥,le_bot_iff.mp b ▸ h,IsCompactElement.bot⟩
  have dir : DirectedOn (· ≤ ·) S := by
    intro x hx y hy
    obtain ⟨z,hz,lub⟩ := join C hx.1 hy.1 hx.2 hy.2
    have xz := lub.1 (mem_insert _ _)
    have yz := lub.1 (mem_insert_of_mem _ (mem_singleton _))
    refine ⟨z,⟨hz,?_⟩,xz,yz⟩
    intro T t hn hd ht zt
    obtain ⟨a,ha,xa⟩ := hx.2 _ _ hn hd ht (xz.trans zt)
    obtain ⟨b,hb,yb⟩ := hy.2 _ _ hn hd ht (yz.trans zt)
    obtain ⟨c,hc,ac,bc⟩ := hd _ ha _ hb
    refine ⟨c,hc,lub.2 ?_⟩
    rintro _ (rfl|rfl)
    · exact xa.trans ac
    · exact yb.trans bc
  refine ⟨sSup S,C.dirClosed ne dir dir.isLUB_sSup (fun _ h => h.1),?_⟩
  intro x hx
  by_contra n
  obtain ⟨k,hk,_,nk,ck,_⟩ := separate C hx n
  exact nk (dir.le_sSup ⟨hk,ck⟩)

end TLCA22.Direct

namespace TLCA22.Direct
open Scott Scott.Witness
universe u
variable {D : Type u} [CompletePartialOrder D] (M : Model D)

/-- When just the two projections have a meet, the maximum is immediate. -/
theorem ofMeet {m : D} (h : IsGLB ({M.den K, M.den L} : Set D) m) :
    ∃ z, IsGreatest (core M).A z := by
  refine ⟨_,R_small M m (h.1 (Set.mem_insert _ _))
    (h.1 (Set.mem_insert_of_mem _ rfl)),?_⟩
  intro b hb
  have hs : Small M b := hb
  have bm : b ≤ m := h.2 (by
    rintro _ (rfl|rfl)
    · exact hs.closed_le closed_K
    · exact hs.closed_le closed_L)
  exact hs.idem.ge.trans (M.app_mono (hs.closed_le closed_R) bm)

/-- Apply Peng's tail lemma to any maximum supplied by the order argument. -/
theorem fromMaximum {a : D} (top : IsGreatest (core M).A a) :
    M.den U = M.den UI := by
  have small : Small M a := top.1
  let code (n : ℕ) := M.den (NumCode.num n)
  let recursor (z : D) := M.eval (loop (.var 2)) (fun _ => z)
  let run (z : D) (n : ℕ) := M.app (M.app (recursor z) (recursor z)) (code n)
  have cont : ScottContinuous recursor :=
    (sc_env (fun _ => ScottContinuous.id)).comp (M.sc_eval _)
  have step (z : D) (n : ℕ) :
      run z n = M.app (M.app z (code n)) (run z (n+1)) := by
    have next : M.app (M.den NumCode.succ) (code n) = code (n+1) :=
      M.den_red (NumCode.red_succ n)
    have unfoldRun (b : D) : M.app (M.app (recursor z) b) (code n) =
        M.app (M.app z (code n)) (M.app (M.app b b) (code (n+1))) := by
      simp only [recursor,loop,Model.app_lam,Model.eval_app,Model.eval_var,
        push_zero,push_succ,M.eval_closed NumCode.succ_closed,next]
    exact unfoldRun _
  have e : recursor (M.den Witness.guard) = M.den (loop Witness.guard) := by
    unfold recursor loop Model.den
    apply M.lam_eq
    intro b
    apply M.lam_eq
    intro t
    simp only [Model.eval_app,Model.eval_var,push_succ,push_zero,M.eval_closed closed_guard,
      M.eval_closed NumCode.succ_closed]
  have fixed (y : D) (l : M.app y y ≤ M.den K) (r : M.app y y ≤ M.den L) :
      M.app a (M.app (M.den Witness.guard) y) = M.app (M.den Witness.guard) y := by
    have h : Small M (M.app (M.den Witness.guard) y) := by
      rw [Witness.guard, Model.den, Model.app_lam]
      simp only [Model.eval_app, Model.eval_var, push_zero, M.eval_closed closed_R]
      exact R_small M _ l r
    exact le_antisymm (small.below _).1 (h.idem.ge.trans (M.app_mono (top.2 h) le_rfl))
  have cut : run (M.den Witness.guard) 0 ≤ a := by
    refine tail_bound M code (M.den K) (M.den L) (M.den I) (M.den Witness.guard) a
      (fun i => M.den_red (NumCode.red_eq i)) (fun _ _ h => M.den_red (NumCode.red_gt h))
      ?_ (fun i => M.den_red (red_guard i)) fixed small.below (apply_I M) run
      (M.app_cont (M.app_cont cont cont) (ScottContinuous.const _)) step
    simp only [Witness.guard, Model.den, Model.eval_lam, Model.FG]
  unfold run at cut
  rw [e] at cut
  have u : M.den U ≤ a :=
    (M.app_mono (show M.den head ≤ a from cut) le_rfl).trans (small.below _).2
  have ui : M.den UI ≤ a := (M.app_mono u le_rfl).trans (small.below _).2
  exact le_antisymm (u.trans (small.closed_le closed_UI)) (ui.trans (small.closed_le closed_U))

theorem equation : M.den U = M.den UI := by
  obtain ⟨_,h⟩ := maximum (core M)
  exact fromMaximum M h

end TLCA22.Direct
