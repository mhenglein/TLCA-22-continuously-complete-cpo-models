import TraceBound

/-! A sharp bound when directed edges force survival. A yes answer must be
present at the lower endpoint of the interval. A no answer must be absent
even at the upper endpoint. The proof also requires the selected input to
meet a prescribed set when all independent sets of size d do. -/
namespace OmissionGraph

variable {A X : Type} {g : A → A → Prop} {v : List A} {k d : Nat}
  {P Q : List A → Prop}

def ArcFree (g : A → A → Prop) (s : List A) :=
  ∀ i ∈ s, ∀ j ∈ s, ¬g i j

def Live (g : A → A → Prop) (s : List A) (i : A) :=
  i ∈ s ∧ ∃ j ∈ s, g j i

inductive Forced (g : A → A → Prop) (v : List A) : Nat → (List A → Prop) → Prop
  | leaf {P : List A → Prop} (s : List A) (sub : s ⊆ v) (ok : P s) :
      Forced g v 0 P
  | fork {P : List A → Prop} {k : Nat} (i : A) (hi : i ∈ v)
      (yes : Forced g v k (fun s => P s ∧ Live g s i))
      (no : Forced g v k (fun s => P s ∧ i ∉ s)) :
      Forced g v (k+1) P

/-- A lift may force additional labels but cannot disturb earlier answers. -/
theorem Forced.lift {h : A → A → Prop} {u : List A}
    (t : Forced g v k P) (sub : v ⊆ u)
    (f : ∀ s, s ⊆ v → P s → ∃ z, z ⊆ u ∧ Q z ∧
      ∀ i ∈ v, (Live g s i → Live h z i) ∧ (i ∉ s → i ∉ z)) :
    Forced h u k Q := by
  induction t generalizing Q with
  | leaf s sv ps =>
    obtain ⟨z,zu,q,_⟩ := f s sv ps
    exact .leaf z zu q
  | fork i hi _ _ yes no =>
    apply Forced.fork i (sub hi)
    · apply yes
      intro s sv ps
      obtain ⟨z,zu,q,w⟩ := f s sv ps.1
      exact ⟨z,zu,⟨q,(w i hi).1 ps.2⟩,w⟩
    · apply no
      intro s sv ps
      obtain ⟨z,zu,q,w⟩ := f s sv ps.1
      exact ⟨z,zu,⟨q,(w i hi).2 ps.2⟩,w⟩

def Guard (p : Prop) (B : A → Prop) (s : List A) :=
  p ∨ ∃ x ∈ s, B x

/-- With x fixed present, each of its successors acquires a loop. -/
def fixAt (g : A → A → Prop) (x i j : A) :=
  g i j ∨ (i = j ∧ g x j)

theorem ArcFree.drop {s : List A} {x : A} (f : ArcFree (fixAt g x) s) : ArcFree g s :=
  fun i hi j hj e => f i hi j hj (Or.inl e)

theorem ArcFree.extend {s : List A} {x : A} (f : ArcFree (fixAt g x) s)
    (bad : ¬Guard (g x x) (fun i => g i x) s) : ArcFree g (x :: s) := by
  intro i hi j hj e
  rcases List.mem_cons.mp hi with rfl|ii <;> rcases List.mem_cons.mp hj with rfl|jj
  · exact bad (Or.inl e)
  · exact f j jj j jj (Or.inr ⟨rfl,e⟩)
  · exact bad (Or.inr ⟨_,ii,e⟩)
  · exact f.drop i ii j jj e

section
variable [DecidableEq A] {x : A}

theorem Forced.place (nd : v.Nodup) (hv : x ∈ v)
    (t : Forced (fixAt g x) (v.erase x) k P)
    (step : ∀ s, P s → Q (x :: s)) : Forced g v k Q := by
  apply t.lift List.erase_subset
  intro s sv ps
  refine ⟨x :: s,List.cons_subset.mpr ⟨hv,sv.trans List.erase_subset⟩,step s ps,?_⟩
  intro i hi
  constructor
  · rintro ⟨is, j, js, a|a⟩
    · exact ⟨List.mem_cons_of_mem _ is,j,List.mem_cons_of_mem _ js,a⟩
    · exact ⟨List.mem_cons_of_mem _ is,x,List.mem_cons_self,a.2⟩
  · intro no mem
    rcases List.mem_cons.mp mem with rfl|e
    · exact nd.not_mem_erase hi
    exact no e

/-- The bound d need not be attained. In that case the last premise is
vacuous, but an input satisfying the guard must still exist. -/
theorem guarded (n : Nat) (p : Prop) (B : A → Prop)
    (nd : v.Nodup) (size : v.length ≤ n) (room : k+d ≤ v.length)
    (cap : ∀ s, s ⊆ v → s.Nodup → ArcFree g s → s.length ≤ d)
    (ready : Guard p B v)
    (hit : ∀ s, s ⊆ v → s.Nodup → ArcFree g s → s.length = d → Guard p B s) :
    Forced g v k (Guard p B) := by
  induction n generalizing v g k d p B with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact .leaf v (List.Subset.refl _) ready
  | succ n ih =>
    cases k with
    | zero => exact .leaf v (List.Subset.refl _) ready
    | succ k =>
      obtain ⟨a,ha,chosen⟩ : ∃ a ∈ v, p ∨ B a := by
        rcases ready with h|⟨a,ha,b⟩
        · obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos (show 0 < v.length by omega)
          exact ⟨a,ha,Or.inl h⟩
        exact ⟨a,ha,Or.inr b⟩
      have full (s : List A) : Guard p B (a :: s) :=
        chosen.imp_right (fun h => ⟨a,List.mem_cons_self,h⟩)
      have len := List.length_erase_of_mem ha
      have er := nd.erase a
      have small : (v.erase a).length ≤ n := by omega
      have sub : v.erase a ⊆ v := List.erase_subset
      have ceiling (s : List A) (sv : s ⊆ v.erase a) (ds : s.Nodup)
          (f : ArcFree (fixAt g a) s) : s.length ≤ d := cap s (sv.trans sub) ds f.drop
      by_cases existsMax : ∃ s, s ⊆ v.erase a ∧ s.Nodup ∧ ArcFree (fixAt g a) s ∧ s.length = d
      · obtain ⟨w,hw,dw,fw,lw⟩ := existsMax
        have must (s : List A) (sv : s ⊆ v.erase a) (ds : s.Nodup)
            (f : ArcFree (fixAt g a) s) (ls : s.length = d) :
            Guard (g a a) (fun i => g i a) s := by
          apply Classical.byContradiction
          intro bad
          have nds : (a :: s).Nodup :=
            List.nodup_cons.mpr ⟨fun h => nd.not_mem_erase (sv h),ds⟩
          have t := cap (a :: s) (List.cons_subset.mpr ⟨ha,sv.trans sub⟩)
            nds (f.extend bad)
          rw [List.length_cons] at t
          omega
        have inherited := hit w (hw.trans sub) dw fw.drop lw
        have first := must w hw dw fw lw
        apply Forced.fork a ha
        · have can : Guard (g a a) (fun i => g i a) (v.erase a) := by
            rcases first with e|⟨i,hi,h⟩
            · exact .inl e
            exact .inr ⟨i,hw hi,h⟩
          have pos := ih (k := k) _ _ er small (by omega) ceiling can must
          apply Forced.place nd ha pos
          intro s live
          refine ⟨full s,List.mem_cons_self,?_⟩
          rcases live with loop|⟨i,hi,h⟩
          · exact ⟨a,List.mem_cons_self,loop⟩
          exact ⟨i,List.mem_cons_of_mem _ hi,h⟩
        · have can : Guard p B (v.erase a) := by
            rcases inherited with e|⟨i,hi,h⟩
            · exact .inl e
            exact .inr ⟨i,hw hi,h⟩
          have neg := ih (k := k) (d := d) (g := g) p B er small (by omega)
            (fun s sv => cap s (sv.trans sub)) can (fun s sv => hit s (sv.trans sub))
          apply neg.lift sub
          intro s sv ps
          exact ⟨s,sv.trans sub,⟨ps,fun h => nd.not_mem_erase (sv h)⟩,
            fun _ _ => ⟨id,id⟩⟩
      · have strict (s : List A) (sv : s ⊆ v.erase a) (ds : s.Nodup)
            (f : ArcFree (fixAt g a) s) : s.length < d :=
          Nat.lt_of_le_of_ne (ceiling s sv ds f) (fun e => existsMax ⟨s,sv,ds,f,e⟩)
        have pos := strict [] (by simp) (by simp) (by simp [ArcFree])
        have recu := ih (k := k+1) (d := d-1) (g := fixAt g a) True B er small
          (by omega) (fun s sv ds f => Nat.le_sub_one_of_lt (strict s sv ds f))
          (.inl trivial) (fun _ _ _ _ _ => .inl trivial)
        exact Forced.place nd ha recu (fun s _ => full s)

theorem forced (nd : v.Nodup) (room : k+d ≤ v.length)
    (cap : ∀ s, s ⊆ v → s.Nodup → ArcFree g s → s.length ≤ d) :
    Forced g v k (fun _ => True) := by
  have t := guarded (k := k) v.length True (fun _ => False) nd (Nat.le_refl _)
    room cap (.inl trivial) (fun _ _ _ _ _ => .inl trivial)
  apply t.lift (List.Subset.refl _)
  exact fun s sv _ => ⟨s,sv,trivial,fun _ _ => ⟨id,id⟩⟩

end

/-- Rows are required only for sets N of fewer than k negative answers
and for the final all-negative case. A positive bit records an omission
in the extensive formulation. No consistency between rows is required. -/
def Rows (g : A → A → Prop) (v : List A) (k : Nat) (bit : A → X → Bool)
    (xs : List X) :=
  (∃ z ∈ xs, ∀ i ∈ v, bit i z = false) ∧
  ∀ N : List A, N ⊆ v → N.length < k →
    ∃ z ∈ xs, (∀ i ∈ N, bit i z = false) ∧
      ∀ i ∈ v, i ∉ N → ∀ j ∈ v, j ∉ N → g j i → bit i z = true

/-- At an intermediate node we can still demand up to k negative answers.
Only a path with fewer than k of them can need further positive bits. -/
def Enough (g : A → A → Prop) (v : List A) (k : Nat) (P : List A → Prop)
    (bit : A → X → Bool) (xs : List X) :=
  ∀ s, s ⊆ v → P s → ∀ N : List A, N ⊆ v → (∀ i ∈ s, i ∉ N) → N.length ≤ k →
    ∃ z ∈ xs, (∀ i ∈ N, bit i z = false) ∧
      (N.length < k → ∀ i ∈ v, Live g s i → bit i z = true)

variable {bit : A → X → Bool} {xs : List X}

theorem Rows.enough (h : Rows g v k bit xs) : Enough g v k (fun _ => True) bit xs := by
  intro s sv _ N nv dis _
  by_cases lt : N.length < k
  · obtain ⟨z,hz,off,on'⟩ := h.2 N nv lt
    refine ⟨z,hz,off,?_⟩
    rintro _ i hi ⟨is,j,js,e⟩
    exact on' i hi (dis i is) j (sv js) (dis j js) e
  obtain ⟨z,hz,zero⟩ := h.1
  exact ⟨z,hz,fun i hi => zero i (nv hi),fun e => (lt e).elim⟩

theorem Enough.split {i : A} (h : Enough g v (k+1) P bit xs) (hi : i ∈ v) :
    Enough g v k (fun s => P s ∧ Live g s i) bit (xs.filter (bit i)) ∧
    Enough g v k (fun s => P s ∧ i ∉ s) bit (xs.filter (fun x => !(bit i x))) := by
  constructor
  · intro s sv p N nv dis len
    obtain ⟨z,hz,off,on'⟩ := h s sv p.1 N nv dis (by omega)
    exact ⟨z,List.mem_filter.mpr ⟨hz,on' (by omega) i hi p.2⟩,off,fun _ => on' (by omega)⟩
  · intro s sv p N nv dis len
    have ds : ∀ j ∈ s, j ∉ i :: N := by
      intro j js m
      rcases List.mem_cons.mp m with rfl|e
      · exact p.2 js
      exact dis j js e
    obtain ⟨z,hz,off,on'⟩ := h s sv p.1 (i :: N) (List.cons_subset.mpr ⟨hi,nv⟩)
      ds (by simp [len])
    exact ⟨z,List.mem_filter.mpr ⟨hz,by simp [off i List.mem_cons_self]⟩,
      fun j hj => off j (List.mem_cons_of_mem _ hj),fun e => on' (by simp [e])⟩

theorem Forced.read (t : Forced g v k P) (h : Enough g v k P bit xs) :
    TraceBound.tree bit k xs := by
  induction t generalizing xs with
  | leaf s sv ps =>
    obtain ⟨x,hx,_⟩ := h s sv ps [] (by simp) (by simp) (by simp)
    exact List.ne_nil_of_mem hx
  | fork i hi _ _ yes no =>
    obtain ⟨y,n⟩ := h.split hi
    exact ⟨i,yes y,no n⟩

variable [DecidableEq A]

theorem bound (nd : v.Nodup) (room : k+d ≤ v.length)
    (cap : ∀ s, s ⊆ v → s.Nodup → ArcFree g s → s.length ≤ d)
    (h : Rows g v k bit xs) : 2^k ≤ xs.length :=
  TraceBound.treeCount bit k xs ((forced nd room cap).read h.enough)

/-- Take one row per distinct output. The distinguished label belongs
to the ground set and meets both absolute counts. -/
theorem oneLabel (nd : v.Nodup) (room : k+1+d ≤ v.length)
    (cap : ∀ s, s ⊆ v → s.Nodup → ArcFree g s → s.length ≤ d)
    (h : Rows g v (k+1) bit xs) :
    ∃ i ∈ v, 2^k ≤ (xs.filter (bit i)).length ∧
      2^k ≤ (xs.filter (fun x => !(bit i x))).length := by
  cases forced nd room cap with
  | fork i hi yes no =>
    obtain ⟨y,n⟩ := h.enough.split hi
    exact ⟨i,hi,TraceBound.treeCount bit k _ (yes.read y),
      TraceBound.treeCount bit k _ (no.read n)⟩

end OmissionGraph
