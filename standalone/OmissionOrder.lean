import OmissionTwoTree
import TraceBound

/-! Scan the given order once. At a leaf group every skipped survivor
with an earlier yes for which it is still essential. One deletion
per yes empties the output, bounding the number of skipped labels. -/
namespace Independent.OmissionOrder
open OmissionTwo

variable {A : Type} {v u w q : List A} {H : (A → Prop) → A → Prop}
  {lt : A → A → Prop} {s t P : A → Prop} {x y p : A} {d k : Nat}

/-- At a fixed input s we will only use this relation for survivors x. -/
def Group (H : (A → Prop) → A → Prop) (lt : A → A → Prop)
    (s : A → Prop) (p x : A) :=
  x = p ∨ (lt p x ∧ ¬H (cut x s) p)

structure Test (v : List A) (H : (A → Prop) → A → Prop)
    (lt : A → A → Prop) : Prop where
  sub : ∀ s, incl (H s) s
  inc : ∀ s t, incl s t → incl (H s) (H t)
  common : ∀ s, On v s → ∀ p, H s p → ∃ z, s z ∧
    ∀ x, H s x → Group H lt s p x → ¬H (cut z s) x

def Cap (v : List A) (H : (A → Prop) → A → Prop) (d : Nat) :=
  ∀ D : List A, D ⊆ v → D.Nodup → Zero (H (fun x => x ∈ D)) → D.length ≤ d

theorem Group.shrink (e : Test v H lt) (a : Group H lt s p x)
    (ts : incl t s) : Group H lt t p x := by
  rcases a with h | ⟨b,n⟩
  · exact .inl h
  exact .inr ⟨b,fun z => n (e.inc _ _ (fun _ f => ⟨f.1,ts _ f.2⟩) _ z)⟩

/-- One deletion per earlier yes. The initial list w may contain
only a subset of the available labels. Overlaps are harmless. -/
theorem erase_groups (e : Test v H lt) (sv : On v s) (ws : ∀ i ∈ w, s i)
    (nd : w.Nodup) (ps : ∀ p ∈ q, H s p) :
    ∃ D : List A, D ⊆ w ∧ D.Nodup ∧ w.length ≤ D.length + q.length ∧
      ∀ p ∈ q, ∀ x, H s x → Group H lt s p x → ¬H (fun i => i ∈ D) x := by
  classical
  induction q with
  | nil => exact ⟨w,List.Subset.refl _,nd,by simp,by simp⟩
  | cons p q ih =>
    obtain ⟨D,dw,n,l,kills⟩ := ih (fun i hi => ps i (List.mem_cons_of_mem _ hi))
    obtain ⟨z,_,kill⟩ := e.common s sv p (ps p List.mem_cons_self)
    have len : D.length ≤ (D.erase z).length + 1 := by
      by_cases m : z ∈ D
      · rw [List.length_erase_of_mem m]; omega
      rw [List.erase_of_not_mem m]; omega
    refine ⟨D.erase z,List.erase_subset.trans dw,n.erase z,by rw [List.length_cons]; omega,?_⟩
    intro y hy x hx g h
    have sub : incl (fun i => i ∈ D.erase z) (cut z s) :=
      fun i hi => ⟨(n.mem_erase_iff.mp hi).1,ws i (dw (List.erase_subset hi))⟩
    rcases List.mem_cons.mp hy with rfl|m
    · exact kill x hx g (e.inc _ _ sub x h)
    exact kills y m x hx g (e.inc _ _ (fun _ hi => List.erase_subset hi) x h)

def Covered (H : (A → Prop) → A → Prop) (lt : A → A → Prop)
    (s : A → Prop) (q u : List A) :=
  ∀ x, H s x → x ∈ u ∨ ∃ p ∈ q, Group H lt s p x

theorem terminal (e : Test v H lt) (c : Cap v H d) (sv : On v s)
    (ws : ∀ i ∈ w, s i) (nd : w.Nodup) (ps : ∀ p ∈ q, H s p)
    (cov : Covered H lt s q []) : w.length ≤ d+q.length := by
  obtain ⟨D,dw,n,l,kills⟩ := erase_groups e sv ws nd ps
  have sub : incl (fun i => i ∈ D) s := fun i hi => ws i (dw hi)
  have z : Zero (H (fun i => i ∈ D)) := by
    intro x hx
    have h := e.inc _ _ sub _ hx
    rcases cov x h with m | ⟨p,hp,g⟩
    · exact List.not_mem_nil m
    exact kills p hp x h g hx
  exact Nat.le_trans l (Nat.add_le_add_right (c _ (fun {_} m => sv _ (sub _ m)) n z) _)

/-- Remaining questions form a subsequence of u. The available
input s omits previous no labels. P records the previous yes labels. -/
inductive Plan (v : List A) (H : (A → Prop) → A → Prop) :
    List A → (A → Prop) → (A → Prop) → Nat → Prop
  | stop {u : List A} {s P : A → Prop} (sv : On v s) (ps : incl P (H s)) : Plan v H u s P 0
  | skip {x : A} {u : List A} {s P : A → Prop} {k : Nat}
      (blocked : ¬(H s x ∧ incl P (H (cut x s)))) (t : Plan v H u s P k) :
      Plan v H (x :: u) s P k
  | ask {x : A} {u : List A} {s P : A → Prop} {k : Nat} (hx : x ∈ v)
      (legal : H s x ∧ incl P (H (cut x s))) (no : Plan v H u (cut x s) P k)
      (yes : Plan v H u s (add x P) k) : Plan v H (x :: u) s P (k+1)

theorem Plan.tree (f : Plan v H u s P k) :
    Tree v H (fun t => incl t s ∧ incl P (H t)) k := by
  induction f with
  | stop sv ps => exact .start sv ⟨fun _ => id,ps⟩
  | skip _ _ ih => exact ih
  | @ask x _ _ _ _ hx _ _ _ no yes =>
    apply Tree.ask x hx
    · exact no.weaken fun _ _ g =>
        ⟨⟨fun i hi => (g.1 i hi).2,g.2⟩,fun h => (g.1 x h).1 rfl⟩
    exact yes.weaken fun _ _ g =>
      ⟨⟨g.1,fun i hi => g.2 i (.inr hi)⟩,g.2 x (.inl rfl)⟩

/-- Scan in the given order. The list q records earlier yes labels and
w certifies the number of still available labels. -/
theorem scan (e : Test v H lt) (c : Cap v H d) (sv : On v s)
    (ws : ∀ i ∈ w, s i) (nd : w.Nodup) (ps : ∀ p ∈ q, H s p)
    (pair : u.Pairwise lt) (early : ∀ p ∈ q, ∀ i ∈ u, lt p i)
    (cov : Covered H lt s q u) (room : k+d+q.length ≤ w.length) :
    Plan v H u s (fun i => i ∈ q) k := by
  classical
  induction u generalizing w s q k with
  | nil =>
    have t := terminal e c sv ws nd ps cov
    have z : k = 0 := by omega
    subst k
    exact .stop sv ps
  | cons x u ih =>
    cases k with
    | zero => exact .stop sv ps
    | succ k =>
      obtain ⟨first,pu⟩ := List.pairwise_cons.mp pair
      have later : ∀ p ∈ q, ∀ i ∈ u, lt p i :=
        fun p hp i hi => early p hp i (List.mem_cons_of_mem _ hi)
      by_cases ask : H s x ∧ ∀ p ∈ q, H (cut x s) p
      · apply Plan.ask (sv _ (e.sub _ x ask.1)) ask
        · have sub : incl (cut x s) s := fun _ h => h.2
          have len : w.length ≤ (w.erase x).length+1 := by
            by_cases m : x ∈ w
            · rw [List.length_erase_of_mem m]; omega
            rw [List.erase_of_not_mem m]; omega
          refine ih (fun i h => sv i (sub i h)) (w := w.erase x)
            (fun i hi => ⟨(nd.mem_erase_iff.mp hi).1,ws _ (List.erase_subset hi)⟩)
            (nd.erase x) ask.2 pu later ?_ (by omega)
          intro i hi
          rcases cov i (e.inc _ _ sub i hi) with m | ⟨p,hp,g⟩
          · exact .inl ((List.mem_cons.mp m).resolve_left (e.sub _ _ hi).1)
          exact .inr ⟨p,hp,g.shrink e sub⟩
        have eq : add x (fun i => i ∈ q) = (fun i => i ∈ x :: q) :=
          funext fun _ => propext List.mem_cons.symm
        rw [eq]
        refine ih sv ws nd ?_ pu ?_ ?_ (by rw [List.length_cons]; omega)
        · intro i hi
          rcases List.mem_cons.mp hi with rfl|m
          · exact ask.1
          exact ps i m
        · intro i hi
          rcases List.mem_cons.mp hi with rfl|m
          · exact first
          exact later _ m
        intro i hi
        rcases cov i hi with m | ⟨p,hp,g⟩
        · rcases List.mem_cons.mp m with rfl|m
          · exact .inr ⟨_,List.mem_cons_self,.inl rfl⟩
          exact .inl m
        exact .inr ⟨p,List.mem_cons_of_mem _ hp,g⟩
      apply Plan.skip ask
      refine ih sv ws nd ps pu later ?_ room
      intro i hi
      rcases cov i hi with m | f
      · rcases List.mem_cons.mp m with rfl|m
        · apply Or.inr
          apply Classical.byContradiction
          intro none
          refine ask ⟨hi,fun p hp => ?_⟩
          exact Classical.byContradiction (fun n =>
            none ⟨p,hp,.inr ⟨early p hp _ List.mem_cons_self,n⟩⟩)
        exact .inl m
      exact .inr f

theorem ordered (e : Test v H lt) (c : Cap v H d) (nd : v.Nodup)
    (pair : v.Pairwise lt) (room : k+d ≤ v.length) :
    Plan v H v (fun i => i ∈ v) (fun i => i ∈ ([] : List A)) k :=
  scan e c (fun _ => id) (fun _ => id) nd (by simp) pair (by simp)
    (fun i hi => .inl (e.sub _ i hi)) room

theorem forced (e : Test v H lt) (c : Cap v H d) (nd : v.Nodup)
    (pair : v.Pairwise lt) (room : k+d ≤ v.length) :
    Tree v H (fun _ => True) k :=
  (ordered e c nd pair room).tree.weaken fun _ _ _ => trivial

/-- It suffices that at most one later survivor is essential for p. -/
theorem test_of_unique
    (sub : ∀ s, incl (H s) s) (inc : ∀ s t, incl s t → incl (H s) (H t))
    (unique : ∀ s, On v s → ∀ p, H s p → ∀ x y, H s x → H s y →
      lt p x → lt p y → ¬H (cut x s) p → ¬H (cut y s) p → x = y) :
    Test v H lt := by
  refine ⟨sub,inc,?_⟩
  intro s sv p hp
  by_cases f : ∃ x, H s x ∧ lt p x ∧ ¬H (cut x s) p
  · obtain ⟨x,hx,b,n⟩ := f
    refine ⟨x,sub _ _ hx,?_⟩
    rintro y hy (rfl|⟨l,m⟩)
    · exact n
    exact fun h => (sub _ _ h).1 (unique _ sv p hp y x hy hx l b m n)
  refine ⟨p,sub _ _ hp,?_⟩
  rintro y hy (rfl|⟨l,m⟩)
  · exact fun h => (sub _ _ h).1 rfl
  exact (f ⟨y,hy,l,m⟩).elim

/-- A sufficient condition using individual winning rules. -/
theorem test_of_rules
    (sub : ∀ s, incl (H s) s) (inc : ∀ s t, incl s t → incl (H s) (H t))
    (rules : ∀ s, On v s → ∀ p, H s p →
      ∃ t, incl t s ∧ H t p ∧ ∀ x y, t x → t y → lt p x → lt p y → x = y) :
    Test v H lt := by
  apply test_of_unique sub inc
  intro s sv p hp x y _ _ px py nx ny
  obtain ⟨t,ts,h,one⟩ := rules _ sv p hp
  have must (i : A) (bad : ¬H (cut i s) p) : t i := by
    apply Classical.byContradiction
    intro n
    have e : incl t (cut i s) := fun j tj => ⟨fun eq => n (eq ▸ tj),ts j tj⟩
    exact bad (inc _ _ e p h)
  exact one x y (must x nx) (must y ny) px py

variable {B : Type} {bit : A → B → Bool} {xs : List B} {G : (A → Prop) → Prop}

/-- Rows can omit all small input cases other than the all-no answer. -/
def Rows (v : List A) (H : (A → Prop) → A → Prop)
    (k : Nat) (bit : A → B → Bool) (xs : List B) :=
  (∃ z ∈ xs, ∀ i ∈ v, bit i z = false) ∧
  ∀ N : List A, N ⊆ v → N.length < k →
    ∃ z ∈ xs, (∀ i ∈ N, bit i z = false) ∧
      ∀ i, H (fun j => j ∈ v ∧ j ∉ N) i → bit i z = true

def Ready (v : List A) (H : (A → Prop) → A → Prop)
    (G : (A → Prop) → Prop) (k : Nat) (bit : A → B → Bool) (xs : List B) :=
  ∀ s, On v s → G s → ∀ N : List A, N ⊆ v → (∀ i, s i → i ∉ N) → N.length ≤ k →
    ∃ z ∈ xs, (∀ i ∈ N, bit i z = false) ∧
      (N.length < k → ∀ i, H s i → bit i z = true)

theorem Rows.ready (r : Rows v H k bit xs) (e : Test v H lt) :
    Ready v H (fun _ => True) k bit xs := by
  intro s sv _ N nv dis _
  by_cases l : N.length < k
  · obtain ⟨z,hz,off,on'⟩ := r.2 _ nv l
    have sub : incl s (fun j => j ∈ v ∧ j ∉ N) := fun i hi => ⟨sv i hi,dis i hi⟩
    exact ⟨z,hz,off,fun _ i h => on' i (e.inc _ _ sub i h)⟩
  obtain ⟨z,hz,off⟩ := r.1
  exact ⟨z,hz,fun i hi => off i (nv hi),fun f => (l f).elim⟩

theorem Ready.split (h : Ready v H G (k+1) bit xs) (hx : x ∈ v) :
    Ready v H (fun s => G s ∧ ¬s x) k bit (xs.filter (fun z => !(bit x z))) ∧
    Ready v H (fun s => G s ∧ H s x) k bit (xs.filter (bit x)) := by
  constructor
  · intro s sv g N nv dis len
    have away : ∀ i, s i → i ∉ x :: N := by
      intro i si hi
      rcases List.mem_cons.mp hi with rfl|m
      · exact g.2 si
      exact dis i si m
    obtain ⟨z,hz,off,on'⟩ := h s sv g.1 (x :: N) (List.cons_subset.mpr ⟨hx,nv⟩)
      away (by simp [len])
    exact ⟨z,List.mem_filter.mpr ⟨hz,by simp [off _ List.mem_cons_self]⟩,
      fun i hi => off i (List.mem_cons_of_mem _ hi),fun t => on' (by simp [t])⟩
  intro s sv g N nv dis len
  obtain ⟨z,hz,off,on'⟩ := h s sv g.1 N nv dis (by omega)
  exact ⟨z,List.mem_filter.mpr ⟨hz,on' (by omega) x g.2⟩,off,fun _ => on' (by omega)⟩

theorem read_tree (t : Tree v H G k) (h : Ready v H G k bit xs) :
    TraceBound.tree bit k xs := by
  induction t generalizing xs with
  | start sv g =>
    obtain ⟨_,mem,_⟩ := h _ sv g [] (by simp) (by simp) (by simp)
    exact List.ne_nil_of_mem mem
  | ask x hx _ _ no yes =>
    obtain ⟨l,r⟩ := h.split hx
    exact ⟨x,yes r,no l⟩

theorem bound (e : Test v H lt) (c : Cap v H d) (nd : v.Nodup)
    (pair : v.Pairwise lt) (room : k+d ≤ v.length)
    (r : Rows v H k bit xs) : 2^k ≤ xs.length :=
  TraceBound.treeCount bit k xs (read_tree (forced e c nd pair room) (r.ready e))

/-- At positive depth the first surviving label in the list is asked. -/
theorem Plan.first (t : Plan v H u s P (k+1)) (z : Zero P) :
    ∃ x ∈ v, (∃ a b : List A, u = a ++ x :: b ∧ (∀ i ∈ a, ¬H s i)) ∧ H s x ∧
      Tree v H (fun y => True ∧ ¬y x) k ∧ Tree v H (fun y => True ∧ H y x) k := by
  induction u with
  | nil => cases t
  | cons i u ih =>
    cases t with
    | skip bad next =>
      have off : ¬H s i := fun h => bad ⟨h,fun j hj => (z j hj).elim⟩
      obtain ⟨x,hx,⟨a,b,eq,away⟩,rest⟩ := ih next
      refine ⟨x,hx,⟨i :: a,b,by rw [eq]; rfl,?_⟩,rest⟩
      intro j m
      rcases List.mem_cons.mp m with rfl|h
      · exact off
      exact away _ h
    | ask hx legal no yes =>
      refine ⟨i,hx,⟨[],u,rfl,by simp⟩,legal.1,?_,?_⟩
      · exact no.tree.weaken fun _ _ h => ⟨trivial,fun u => (h.1 _ u).1 rfl⟩
      exact yes.tree.weaken fun _ _ h => ⟨trivial,h.2 _ (.inl rfl)⟩

theorem first_label (e : Test v H lt) (c : Cap v H d) (nd : v.Nodup)
    (pair : v.Pairwise lt) (room : k+1+d ≤ v.length)
    (r : Rows v H (k+1) bit xs) :
    ∃ x ∈ v, (∃ a b : List A, v = a ++ x :: b ∧
      (∀ i ∈ a, ¬H (fun j => j ∈ v) i)) ∧ H (fun i => i ∈ v) x ∧
      2^k ≤ (xs.filter (bit x)).length ∧
      2^k ≤ (xs.filter (fun z => !(bit x z))).length := by
  obtain ⟨x,hx,a,s,no,yes⟩ := (ordered e c nd pair room).first (fun _ => List.not_mem_nil)
  obtain ⟨l,w⟩ := (r.ready e).split hx
  exact ⟨x,hx,a,s,TraceBound.treeCount bit k _ (read_tree yes w),
    TraceBound.treeCount bit k _ (read_tree no l)⟩

end Independent.OmissionOrder
