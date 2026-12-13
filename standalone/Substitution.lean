import Syntax

/-! Renaming and substitution laws. The last section counts occurrences
of free variables with arbitrary weights, including weight zero. -/

namespace Independent.Tm

def cons {α : Type} (a : α) (s : Nat → α) : Nat → α
  | 0 => a
  | i+1 => s i

theorem top (a b : Tm) : substTop a b = subst (cons a var) b := rfl

theorem shifted (k) (t : Tm) :
    shift k t = rename (fun i => if k ≤ i then i+1 else i) t := by
  induction t generalizing k with
  | var i => rfl
  | app p q ih jh => simp only [shift,rename,ih,jh]
  | lam b ih =>
    rw [shift,ih,rename_lam]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => simp [liftRen,Nat.succ_le_succ_iff]; split <;> rfl

theorem sh (t : Tm) : shift 0 t = rename Nat.succ t := by
  rw [shifted]
  simp only [Nat.zero_le,ite_true]

theorem ren_ren (r s) (t : Tm) :
    rename r (rename s t) = rename (fun i => r (s i)) t := by
  induction t generalizing r s with
  | var => rfl
  | app p q ih jh => simp only [rename,ih,jh]
  | lam b ih =>
    simp only [rename_lam,ih]
    congr 2
    funext i
    cases i <;> rfl

theorem ren_shift (r) (t : Tm) :
    rename (liftRen r) (shift 0 t) = shift 0 (rename r t) := by
  simp only [sh,ren_ren]
  rfl

theorem ren_sub (r s) (t : Tm) :
    rename r (subst s t) = subst (fun i => rename r (s i)) t := by
  induction t generalizing r s with
  | var => rfl
  | app p q ih jh => simp only [rename,subst,ih,jh]
  | lam b ih =>
    simp only [subst_lam,rename_lam,ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => exact ren_shift r _

theorem sub_ren (s r) (t : Tm) :
    subst s (rename r t) = subst (fun i => s (r i)) t := by
  induction t generalizing s r with
  | var => rfl
  | app p q ih jh => simp only [rename,subst,ih,jh]
  | lam b ih =>
    simp only [subst_lam,rename_lam,ih]
    congr 2
    funext i
    cases i <;> rfl

theorem sub_shift (s) (t : Tm) :
    subst (liftSubst s) (shift 0 t) = shift 0 (subst s t) := by
  rw [sh,sub_ren,sh,ren_sub]
  simp only [liftSubst,sh]

theorem sub_sub (s r) (t : Tm) :
    subst s (subst r t) = subst (fun i => subst s (r i)) t := by
  induction t generalizing s r with
  | var => rfl
  | app p q ih jh => simp only [subst,ih,jh]
  | lam b ih =>
    simp only [subst_lam,ih]
    congr 2
    funext i
    cases i with
    | zero => rfl
    | succ i => exact sub_shift s _

theorem sub_id (t : Tm) : subst var t = t := by
  induction t with
  | var => rfl
  | app p q ih jh => rw [subst_app,ih,jh]
  | lam b ih =>
    have h : liftSubst var = var := by funext i; cases i <;> rfl
    rw [subst_lam,h,ih]

theorem unshift (a t : Tm) : substTop a (shift 0 t) = t := by
  rw [top,sh,sub_ren]
  exact sub_id t

theorem under (t : Tm) : substTop (.var 0) (shift 1 t) = t := by
  rw [top,shifted,sub_ren]
  have e : (fun i => cons (var 0) var (if 1 ≤ i then i+1 else i)) = var := by
    funext i
    cases i with
    | zero => rfl
    | succ i => rw [ite_eq_left (Nat.succ_le_succ (Nat.zero_le i))]; rfl
  rw [e,sub_id]

theorem ren_top (r) (a b : Tm) :
    rename r (substTop a b) = substTop (rename r a) (rename (liftRen r) b) := by
  rw [top,top,ren_sub,sub_ren]
  congr 1
  funext i
  cases i <;> rfl

theorem sub_top (s) (a b : Tm) :
    subst s (substTop a b) = substTop (subst s a) (subst (liftSubst s) b) := by
  rw [top,top,sub_sub,sub_sub]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => exact (unshift _ _).symm

def cost (w : Nat → Nat) : Tm → Nat
  | .var i => w i
  | .app a b => cost w a + cost w b
  | .lam b => cost (cons 0 w) b

def one : Nat → Nat := cons 1 (fun _ => 0)
def uses (t) := cost one t

theorem cost_zero (t) : cost (fun _ => 0) t = 0 := by
  induction t with
  | var => rfl
  | app _ _ ih jh => rw [cost,ih,jh]
  | lam b ih =>
    have e : cons 0 (fun _ => 0) = fun _ => 0 := by funext i; cases i <;> rfl
    rw [cost,e,ih]

theorem cost_ren (w r) (t : Tm) :
    cost w (rename r t) = cost (fun i => w (r i)) t := by
  induction t generalizing w r with
  | var => rfl
  | app _ _ ih jh => rw [rename_app,cost,ih,jh,cost]
  | lam b ih =>
    rw [rename_lam,cost,cost,ih]
    congr 1
    funext i
    cases i <;> rfl

theorem cost_shift (w : Nat → Nat) (n : Nat) (t : Tm) :
    cost (cons n w) (shift 0 t) = cost w t := by rw [sh,cost_ren]; rfl

theorem cost_sub (w s) (t : Tm) :
    cost w (subst s t) = cost (fun i => cost w (s i)) t := by
  induction t generalizing w s with
  | var => rfl
  | app _ _ ih jh => rw [subst_app,cost,ih,jh,cost]
  | lam b ih =>
    rw [subst_lam,cost,cost,ih]
    congr 1
    funext i
    cases i with
    | zero => rfl
    | succ i => exact cost_shift w 0 _

theorem cost_lin (t : Tm) (w r : Nat → Nat) (n : Nat) :
    cost (fun i => w i + r i * n) t = cost w t + cost r t * n := by
  induction t generalizing w r with
  | var => rfl
  | app a b ih jh =>
    simp only [cost,ih,jh,Nat.add_mul]
    omega
  | lam b ih =>
    rw [cost,cost,cost,← ih]
    congr 1
    funext i
    cases i <;> simp [cons]

theorem cost_top (w) (a b : Tm) : cost w (substTop a b) =
    cost (cons 0 w) b + uses b * cost w a := by
  rw [top,cost_sub,uses,← cost_lin]
  congr 1
  funext i
  cases i <;> simp [one,cons,cost]

theorem uses_lift (r) (b) : uses (rename (liftRen r) b) = uses b := by
  unfold uses
  rw [cost_ren]
  congr 1
  funext i
  cases i <;> rfl

theorem uses_sub (s) (b) : uses (subst (liftSubst s) b) = uses b := by
  unfold uses
  rw [cost_sub]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [liftSubst,one,cost_shift,cost_zero,cons]

theorem sub_congr_zero {w} {t : Tm} (h : cost w t = 0) (s r)
    (k : ∀ i, w i = 0 → s i = r i) : subst s t = subst r t := by
  induction t generalizing w s r with
  | var i => exact k _ h
  | app a b ih jh =>
    rw [cost] at h
    rw [subst_app,subst_app,ih (by omega : cost w a = 0) _ _ k,
      jh (by omega : cost w b = 0) _ _ k]
  | lam b ih =>
    rw [subst_lam,subst_lam]
    apply congrArg lam
    apply ih (w := cons 0 w) h
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact congrArg (shift 0) (k i hi)

theorem reshift {v} (h : uses v = 0) (a) : shift 0 (substTop a v) = v := by
  rw [top,sh,ren_sub]
  refine (sub_congr_zero h _ var ?_).trans (sub_id _)
  intro i hi
  cases i with
  | zero => cases hi
  | succ i => rfl

end Independent.Tm
