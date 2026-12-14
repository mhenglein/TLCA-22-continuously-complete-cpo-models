import Std

/-! Bounds for disjoint intervals of the tag construction. No assumptions
about the number of actual outputs, or about weights on intervals. -/
namespace IntervalCode

variable {α β : Type}

noncomputable def pick (P : α → Prop) (xs : List α) : List α := by
  classical
  exact xs.filter fun x => decide (P x)

@[simp] theorem mem_pick {P : α → Prop} {xs : List α} {x : α} :
    x ∈ pick P xs ↔ x ∈ xs ∧ P x := by
  classical
  simp [pick]

theorem cut (P : α → Prop) (xs : List α) :
    (pick P xs).length + (pick (fun x => ¬ P x) xs).length = xs.length := by
  classical
  induction xs with
  | nil => simp [pick]
  | cons x xs ih =>
    unfold pick at *
    simp only [decide_not] at ih
    by_cases h : P x <;> simp [h] <;> omega

theorem tiny {xs : List α} {R : α → α → Prop} (p : xs.Pairwise R)
    (none : ∀ x ∈ xs, ∀ y ∈ xs, ¬ R x y) : xs.length ≤ 1 := by
  match xs with
  | [] | [_] => simp
  | x :: y :: l =>
    exact False.elim (none x (by simp) y (by simp)
      ((List.pairwise_cons.mp p).1 y (by simp)))

section Codes
variable (one zero : α → β → Prop)

def hit (D : List β) (x y : α) : Prop :=
  ∃ j ∈ D, one x j ∧ zero y j

/-- A pair has a witness in exactly one direction. Symbols may
carry both marks in a single row. -/
def apart (D : List β) (x y : α) : Prop :=
  (hit one zero D x y ∧ ¬ hit one zero D y x) ∨
  (hit one zero D y x ∧ ¬ hit one zero D x y)

variable {one zero} {D : List β} {xs : List α}

theorem opposite (p : xs.Pairwise (apart one zero D))
    {x y} (hx : x ∈ xs) (hy : y ∈ xs)
    (a : hit one zero D x y) (b : hit one zero D y x) : x = y := by
  let R := fun u v => u = v ∨ apart one zero D u v
  have h : xs.Pairwise R := p.imp (fun e => Or.inr e)
  have f : xs.Pairwise (flip R) := p.imp (fun e => Or.inr (Or.symm e))
  rcases List.Pairwise.forall_of_forall_of_flip (R := R) (fun u _ => Or.inl rfl) h f hx hy with
    hxy | ⟨_,n⟩ | ⟨_,n⟩
  · exact hxy
  · exact (n b).elim
  · exact (n a).elim

theorem project {P : α → Prop} {Q : β → Prop}
    (p : xs.Pairwise (apart one zero D))
    (keep : ∀ x ∈ pick P xs, ∀ y ∈ pick P xs, ∀ j ∈ D, one x j → zero y j → Q j) :
    (pick P xs).Pairwise (apart one zero (pick Q D)) := by
  have change {x y} (hx : x ∈ pick P xs) (hy : y ∈ pick P xs) :
      hit one zero (pick Q D) x y ↔ hit one zero D x y := by
    constructor
    · rintro ⟨j,hj,h⟩
      exact ⟨j,(mem_pick.mp hj).1,h⟩
    · rintro ⟨j,hj,a,b⟩
      exact ⟨j,mem_pick.mpr ⟨hj,keep x hx y hy j hj a b⟩,a,b⟩
  apply List.Pairwise.imp_of_mem _ (show (pick P xs).Pairwise (apart one zero D)
    from p.filter _)
  intro x y hx hy
  simp only [apart, change hx hy, change hy hx, imp_self]

def limit : Nat → Nat
  | 0 => 1
  | t+1 => 1 + (2^(t+1) - 1) * (limit t + 1)

/-- After removing at most one row marked both ways at c, the
columns useful on the two sides of c are disjoint. -/
theorem balanced (p : xs.Pairwise (apart one zero D))
    {c : β} (hc : c ∈ D) {t : Nat} (hd : D.length < 2^(t+1))
    (ih : ∀ (E : List β) (l : List α), E.length < 2^t →
      l.Pairwise (apart one zero E) → l.length ≤ limit t) :
    (pick (fun x => one x c) xs).length ≤ limit t + 1 ∨
    (pick (fun x => zero x c) xs).length ≤ limit t + 1 := by
  let A x := one x c
  let B x := zero x c ∧ ¬ one x c
  let Q j := ∃ x ∈ xs, one x c ∧ zero x j
  have left : (pick A xs).Pairwise (apart one zero (pick Q D)) := by
    apply project p
    intro _ _ y hy _ _ _ b
    exact ⟨y,(mem_pick.mp hy).1,(mem_pick.mp hy).2,b⟩
  have right : (pick B xs).Pairwise (apart one zero (pick (fun j => ¬ Q j) D)) := by
    apply project p
    intro x hx _ _ j hj a _ q
    obtain ⟨y,hy,u,v⟩ := q
    obtain ⟨mx,b,n⟩ := mem_pick.mp hx
    have e := opposite p hy mx ⟨c,hc,u,b⟩ ⟨j,hj,a,v⟩
    exact n (e ▸ u)
  have sz := cut Q D
  rw [Nat.pow_succ] at hd
  by_cases small : (pick Q D).length < 2^t
  · exact Or.inl (Nat.le_succ_of_le (ih _ _ small left))
  right
  have rb := ih _ _ (by omega) right
  let Z x := zero x c
  have unique : (pick A (pick Z xs)).length ≤ 1 := by
    apply tiny (R := apart one zero D) ((p.filter _).filter _)
    intro x hx y hy h
    obtain ⟨mx,ax⟩ := mem_pick.mp hx
    obtain ⟨my,ay⟩ := mem_pick.mp hy
    rcases h with ⟨_,r⟩ | ⟨_,r⟩
    · exact r ⟨c,hc,ay,(mem_pick.mp mx).2⟩
    · exact r ⟨c,hc,ax,(mem_pick.mp my).2⟩
  have e : pick (fun x => ¬ A x) (pick Z xs) = pick B xs := by
    classical
    simp [pick, List.filter_filter, A, B, Z, Bool.and_comm]
  have total := cut A (pick Z xs)
  rw [e] at total
  show (pick Z xs).length ≤ _
  omega

/-- Delete one small side per column. At most one row can remain. -/
theorem count (p : xs.Pairwise (apart one zero D)) {t : Nat}
    (hd : D.length < 2^t) : xs.length ≤ limit t := by
  induction t generalizing xs D with
  | zero =>
    have e : D = [] := by simpa using hd
    subst D
    exact tiny p (by simp [apart, hit])
  | succ t ih =>
    suffices xs.length ≤ 1 + D.length * (limit t + 1) by
      rw [limit]
      exact Nat.le_trans this (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (show D.length ≤ 2^(t+1)-1 by omega)) _)
    induction D generalizing xs with
    | nil =>
      simpa using (tiny p (by simp [apart, hit]))
    | cons c D step =>
      have recut (P : α → Prop) (few : (pick P xs).length ≤ limit t + 1)
          (remove : ∀ x y, one x c → zero y c → P x ∨ P y) :
          xs.length ≤ 1 + (c::D).length * (limit t + 1) := by
        have proj : (pick (fun x => ¬ P x) xs).Pairwise (apart one zero D) := by
          have same {x y} (a : ¬ P x) (b : ¬ P y) :
              hit one zero (c::D) x y ↔ hit one zero D x y := by
            constructor
            · rintro ⟨j,hj,l,r⟩
              rcases List.mem_cons.mp hj with h | h
              · subst j
                exact ((remove x y l r).elim a b).elim
              · exact ⟨j,h,l,r⟩
            · rintro ⟨j,h,l⟩
              exact ⟨j,List.mem_cons_of_mem _ h,l⟩
          apply List.Pairwise.imp_of_mem _ (show
            (pick (fun x => ¬ P x) xs).Pairwise (apart one zero (c::D)) from p.filter _)
          intro x y hx hy h
          have a := (mem_pick.mp hx).2
          have b := (mem_pick.mp hy).2
          simpa only [apart, same a b, same b a] using h
        have rem := step proj (by simp at hd; omega)
        have total := cut P xs
        rw [List.length_cons, Nat.succ_mul]
        omega
      rcases balanced p (List.mem_cons_self ..) hd (fun _ _ a b => ih b a) with l | r
      · exact recut _ l (fun _ _ a _ => Or.inl a)
      · exact recut _ r (fun _ _ _ b => Or.inr b)

end Codes

/-- A label holds at most r symbols, none equal to its own tag. -/
structure Label (α : Type) (r : Nat) where
  tag : α
  holds : α → Prop
  out : ¬ holds tag
  size : ∃ A : List α, A.length ≤ r ∧ ∀ j, holds j ↔ j ∈ A

variable {r : Nat} {N M : List (Label α r)}

/-- For a missing list N the input is the complement of N. Lists
represent sets by membership. Repetition does not change the output. -/
def keep (N : List (Label α r)) (x : Label α r) : Prop :=
  ∀ p ∈ N, x.holds p.tag ∧ ¬ p.holds x.tag

theorem contraction {x : Label α r} (h : keep N x) : x ∉ N :=
  fun e => x.out (h x e).1

theorem monotone (sub : N ⊆ M) {x : Label α r} (h : keep M x) : keep N x :=
  fun p hp => h p (sub hp)

theorem many {xs : List β} {f : β → List α} {b : Nat}
    (h : ∀ x, (f x).length ≤ b) : (xs.flatMap f).length ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h x
    omega

/-- An outside symbol supplies a survivor for every short input. -/
theorem survivor (D : List α) (nd : D.Nodup) (big : r * (r+1) < D.length)
    (short : N.length ≤ r) : ∃ x, keep N x := by
  classical
  let box (x : Label α r) := x.tag :: x.size.choose
  have b (x : Label α r) : (box x).length ≤ r+1 :=
    Nat.succ_le_succ x.size.choose_spec.1
  have lt := Nat.lt_of_le_of_lt (many (xs := N) b)
    (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right (r+1) short) big)
  have outside : ∃ j ∈ D, j ∉ N.flatMap box := by
    apply Classical.byContradiction
    intro h
    have sub : D ⊆ N.flatMap box := by
      intro j hj
      exact Classical.byContradiction (fun hn => h ⟨j,hj,hn⟩)
    exact Nat.not_le.mpr lt (nd.length_le_of_subset sub)
  obtain ⟨j,_,hj⟩ := outside
  have free (p) (hp : p ∈ N) : j ∉ box p :=
    fun q => hj (List.mem_flatMap.mpr ⟨p,hp,q⟩)
  let A := N.map Label.tag
  have fresh : j ∉ A := by
    intro mem
    obtain ⟨p,hp,e⟩ := List.mem_map.mp mem
    exact free p hp (List.mem_cons.mpr (Or.inl e.symm))
  refine ⟨⟨j,fun a => a ∈ A,fresh,⟨A,by simpa [A] using short, fun _ => Iff.rfl⟩⟩, ?_⟩
  intro p hp
  exact ⟨List.mem_map.mpr ⟨p,hp,rfl⟩, fun e =>
    free p hp (List.mem_cons_of_mem _ ((p.size.choose_spec.2 j).mp e))⟩

def point (N : List (Label α r)) (Y : Label α r → Prop) : Prop :=
  (∀ x, keep N x → Y x) ∧ (∀ x, Y x → x ∉ N)

def disjoint (N M : List (Label α r)) : Prop :=
  ¬ ∃ Y, point N Y ∧ point M Y

def arrow (N M : List (Label α r)) : Prop := ∃ p ∈ N, keep M p

theorem split : disjoint N M ↔ arrow N M ∨ arrow M N := by
  constructor
  · intro e
    apply Classical.byContradiction
    intro no
    apply e
    refine ⟨fun x => keep N x ∨ keep M x, ⟨fun _ u => Or.inl u, ?_⟩,
      fun _ u => Or.inr u, ?_⟩
    · rintro x (u | u) hx
      · exact contraction u hx
      · exact no (Or.inl ⟨x,hx,u⟩)
    · rintro x (u | u) hx
      · exact no (Or.inr ⟨x,hx,u⟩)
      · exact contraction u hx
  · rintro (⟨p,hp,h⟩ | ⟨p,hp,h⟩) ⟨_,u,v⟩
    · exact u.2 p (v.1 p h) hp
    · exact v.2 p (u.1 p h) hp

def marked (N : List (Label α r)) (a : α) := ∃ p ∈ N, p.tag = a
def avoided (N : List (Label α r)) (a : α) := ∀ p ∈ N, ¬ p.holds a

theorem direction {D : List α} (all : ∀ j, j ∈ D) (h : arrow N M) :
    hit marked avoided D N M ∧ ¬ hit marked avoided D M N := by
  obtain ⟨p,hp,keepP⟩ := h
  refine ⟨⟨p.tag, all _, ⟨p,hp,rfl⟩, fun q hq => (keepP q hq).2⟩, ?_⟩
  rintro ⟨_,_,⟨q,hq,rfl⟩,absent⟩
  exact absent p hp (keepP q hq).1

theorem packing (D : List α) (all : ∀ j, j ∈ D) {t : Nat} (hd : D.length < 2^t)
    {rows : List (List (Label α r))} (h : rows.Pairwise disjoint) :
    rows.length ≤ limit t := by
  apply count (one := marked) (zero := avoided) _ hd
  apply h.imp
  intro x y e
  exact (split.mp e).imp (direction all) (direction all)

/-- The bound on omissions is sharp. Use r+1 distinct tags with
empty symbol sets. -/
def bare (r : Nat) (j : α) : Label α r :=
  ⟨j,fun _ => False,id,⟨[],Nat.zero_le _, by simp⟩⟩

theorem noSurvivor (E : List α) (nd : E.Nodup) (big : r < E.length)
    (x : Label α r) : ¬ keep (E.map (bare r)) x := by
  intro h
  obtain ⟨A,sz,rep⟩ := x.size
  have sub : E ⊆ A := fun j hj =>
    (rep j).mp (h (bare r j) (List.mem_map_of_mem hj)).1
  exact (Nat.not_le.mpr big) (Nat.le_trans (nd.length_le_of_subset sub) sz)

/-- A label of tag u holding just v when v differs from u. -/
def letter (r : Nat) (u v : α) : Label α (r+1) where
  tag := u
  holds a := a = v ∧ v ≠ u
  out h := h.2 h.1.symm
  size := by
    by_cases h : v = u
    · exact ⟨[],Nat.zero_le _,by simp [h]⟩
    · exact ⟨[v],Nat.succ_le_succ (Nat.zero_le _),by simp [h]⟩

/-- Every pattern on all symbols except b occurs in the actual outputs. -/
theorem traces (r : Nat) (D : List α) (all : ∀ j, j ∈ D) (b : α) (P : α → Prop) :
    ∃ N, ∀ j, j ≠ b → (keep N (letter r j b) ↔ P j) := by
  let F j := j ≠ b ∧ ¬ P j
  refine ⟨(pick F D).map (letter r b), ?_⟩
  intro j hj
  constructor
  · intro h
    apply Classical.byContradiction
    intro n
    have e : j ∈ pick F D := mem_pick.mpr ⟨all j,hj,n⟩
    exact (h _ (List.mem_map_of_mem e)).2 ⟨rfl,hj⟩
  · intro p x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    refine ⟨⟨rfl,Ne.symm hj⟩, ?_⟩
    rintro ⟨e,_⟩
    exact (mem_pick.mp ha).2.2 (e ▸ p)

/-- 65281 = 255 · 256 + 1. The first conjunct rules out empty
outputs on short omissions. The second bounds all disjoint intervals. -/
theorem example256 :
    (∀ N : List (Label (Fin 65281) 255), N.length ≤ 255 → ∃ x, keep N x) ∧
    (∀ rows : List (List (Label (Fin 65281) 255)), rows.Pairwise disjoint →
      rows.length < 2^256) := by
  constructor
  · intro N h
    exact survivor _ (List.nodup_finRange 65281) (by rw [List.length_finRange]; decide) h
  · intro rows h
    have le := packing (List.finRange 65281) List.mem_finRange
      (t := 16) (by rw [List.length_finRange]; decide) h
    exact Nat.lt_of_le_of_lt le (by decide +kernel)

end IntervalCode
