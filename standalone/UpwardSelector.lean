import Std

/-! Four ordinary labels and eight auxiliary labels, stored as separate masks.
The output keeps all auxiliary labels. The completed groups of sizes 2,3,3
select the row for the four ordinary labels. -/
namespace UpwardSelector

def sub (x y : Nat) : Bool := x &&& y == x
def base := List.range 16
def states := List.range 8
def flags := List.range 256

def state (f : Nat) :=
  (if sub 3 f then 1 else 0) + (if sub 28 f then 2 else 0) +
  (if sub 224 f then 4 else 0)

def extend (f t : Nat) :=
  f ||| (if sub 1 t then 3 else 0) ||| (if sub 2 t then 28 else 0) |||
    (if sub 4 t then 224 else 0)

def row (s x : Nat) : Nat :=
  let h := [0,0,0,0,0,0,0,1,0,0,0,8,0,4,2,15].getD x 0
  let g := [0,0,0,0,0,0,0,5,0,0,0,10,0,5,10,15].getD x 0
  let a := [0,0,0,1,0,0,0,1,0,0,0,9,4,4,6,15].getD x 0
  let b := [0,0,0,0,0,0,2,3,0,8,0,8,0,12,2,15].getD x 0
  h ||| (if sub 1 s then g else 0) ||| (if sub 2 s then a else 0) |||
    (if sub 4 s then b else 0)

def weight (x : Nat) := x%2 + x/2%2 + x/4%2 + x/8%2

set_option maxHeartbeats 4000000 in
theorem rows : states.all (fun s => base.all fun x =>
    sub (row s x) x && (weight x ≤ weight (row s x) + 2 : Bool) &&
    (base.all fun y => !sub x y || sub (row s x) (row s y)) &&
    (states.all fun t => !sub s t || sub (row s x) (row t x))) = true := by
  decide +kernel

/- Every containing state can be reached by adjoining whole groups. -/
set_option maxHeartbeats 4000000 in
theorem lifting : flags.all (fun f => (state f < 8 : Bool) &&
    states.all fun t => !sub (state f) t ||
      (sub f (extend f t) && (extend f t < 256 : Bool) && state (extend f t) == t)) = true := by
  decide +kernel

/-- The same colour on two distinct inputs certifies a collision, possibly
on supersets in a larger state. -/
def colour (s x : Nat) :=
  let z := row s x
  if s == 0 then (if x == 7 || x == 13 then 1 else if x == 15 then 2 else 0)
  else if (s == 2 || s == 3) && z == 4 then 1
  else if (s == 4 || s == 5) && z == 8 then 2
  else z

def clashes : List (Nat × Nat × Nat) :=
  [(1,7,13),(1,11,14),(2,3,7),(2,12,13),(4,6,14),(4,9,11),(3,7,13),(5,11,14)]

def forced (s x y : Nat) (p : Nat × Nat × Nat) : Bool :=
  let (t,u,v) := p
  (t < 8 : Bool) && sub s t && (u < 16 : Bool) && (v < 16 : Bool) &&
    (sub x u || sub y u) && (sub x v || sub y v) && row t u == row t v && u != v

set_option maxHeartbeats 4000000 in
theorem certificate : states.all (fun s => base.all fun x => base.all fun y =>
    colour s x != colour s y || row s x == row s y || clashes.any (forced s x y)) = true := by
  decide +kernel

def colours (s : Nat) := (base.map (colour s)).eraseDups
def limit (f : Nat) := (colours (state f)).length
set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem budget : (flags.map limit).sum = 971 ∧ 971 < 2^(12-2) := by
  decide +kernel

/-- Upward closure and injectivity within each fixed slice. Outputs on
different slices are automatically different because they keep the flags. -/
structure Selector (U : Nat → Nat → Bool) : Prop where
  up : ∀ f ∈ flags, ∀ g ∈ flags, sub f g → ∀ x ∈ base, ∀ y ∈ base, sub x y →
    U f x → U g y
  inj : ∀ f ∈ flags, ∀ x ∈ base, ∀ y ∈ base, U f x → U f y →
    row (state f) x = row (state f) y → x = y

variable {U : Nat → Nat → Bool}

theorem separate (h : Selector U) (f : Nat) (hf : f ∈ flags)
    (x : Nat) (hx : x ∈ base) (y : Nat) (hy : y ∈ base)
    (ux : U f x) (uy : U f y)
    (e : colour (state f) x = colour (state f) y) : x = y := by
  have reach := List.all_eq_true.mp lifting f hf
  rw [Bool.and_eq_true, decide_eq_true_eq] at reach
  have hs : state f ∈ states := List.mem_range.mpr reach.1
  have c := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp certificate _ hs) x hx) y hy
  simp only [e, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at c
  rcases c with eq | clash
  · exact h.inj f hf x hx y hy ux uy eq
  obtain ⟨⟨t,u,v⟩,_,w⟩ := List.any_eq_true.mp clash
  simp only [forced, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne] at w
  obtain ⟨⟨⟨⟨⟨⟨⟨ht,st⟩,hu⟩,hv⟩,su⟩,sv⟩,eq⟩,ne⟩ := w
  have r := List.all_eq_true.mp reach.2 t (List.mem_range.mpr ht)
  simp only [st, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at r
  have hg : extend f t ∈ flags := List.mem_range.mpr r.1.2
  have keep (z : Nat) (hz : z ∈ base) (p : sub x z ∨ sub y z) : U (extend f t) z := by
    rcases p with a | a
    · exact h.up f hf _ hg r.1.1 x hx z hz a ux
    · exact h.up f hf _ hg r.1.1 y hy z hz a uy
  have um : u ∈ base := List.mem_range.mpr hu
  have vm : v ∈ base := List.mem_range.mpr hv
  exact False.elim (ne (h.inj _ hg u um v vm (keep _ um su) (keep _ vm sv)
    (by rw [r.2]; exact eq)))

theorem count (xs ys : List Nat) (c : Nat → Nat) (d : xs.Nodup)
    (inside : ∀ x ∈ xs, c x ∈ ys)
    (sep : ∀ x ∈ xs, ∀ y ∈ xs, c x = c y → x = y) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨na,dx⟩ := List.nodup_cons.mp d
    have here := inside a List.mem_cons_self
    have step := ih (ys.erase (c a)) dx (by
      intro x hx
      have n : c x ≠ c a := by
        intro e
        have eq := sep x (by simp [hx]) a List.mem_cons_self e
        exact na (eq ▸ hx)
      exact (List.mem_erase_of_ne n).mpr (inside x (by simp [hx])))
      (fun x hx y hy => sep x (by simp [hx]) y (by simp [hy]))
    have pos := List.length_pos_of_mem here
    rw [List.length_erase_of_mem here] at step
    simp only [List.length_cons]
    omega

def size (U : Nat → Nat → Bool) (f : Nat) := (base.filter (U f)).length

theorem slice (h : Selector U) (f : Nat) (hf : f ∈ flags) : size U f ≤ limit f := by
  apply count _ _ (colour (state f)) (List.Nodup.sublist List.filter_sublist List.nodup_range)
  · intro x hx
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨x,(List.mem_filter.mp hx).1,rfl⟩)
  · intro x hx y hy
    obtain ⟨a,b⟩ := List.mem_filter.mp hx
    obtain ⟨c,d⟩ := List.mem_filter.mp hy
    exact separate h f hf x a y c b d

theorem upper (h : Selector U) : (flags.map (size U)).sum ≤ 971 := by
  rw [← budget.1]
  suffices ∀ l : List Nat, l ⊆ flags → (l.map (size U)).sum ≤ (l.map limit).sum from
    this flags (fun _ a => a)
  intro l
  induction l with
  | nil => simp
  | cons f l ih =>
    intro sublist
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (slice h f (sublist List.mem_cons_self))
      (ih (fun _ a => sublist (List.mem_cons_of_mem _ a)))

/-- One upward family attaining all eight slice bounds at once. -/
def picks (s x : Nat) : Bool :=
  let choices := [[11,13,15], [9,11,13,15], [9,11,13,14,15],
    [9,11,12,13,14,15], [5,7,11,13,15], [5,7,9,11,13,15],
    [3,5,6,7,9,11,12,13,14,15], [3,5,6,7,9,11,12,13,14,15]]
  (choices.getD s []).contains x

def witness (f x : Nat) := picks (state f) x

set_option maxHeartbeats 4000000 in
theorem localControl : states.all (fun s => base.all fun x => !picks s x ||
    ((base.all fun y => !sub x y || picks s y) &&
    (states.all fun t => !sub s t || picks t x) &&
    (base.all fun y => !picks s y || row s x != row s y || x == y))) = true := by
  decide +kernel

theorem nested {f g : Nat} (e : sub f g) : sub (state f) (state g) := by
  have step (a : Nat) : sub a f → sub a g := by
    simp only [sub, beq_iff_eq] at *
    intro h
    exact calc
      a &&& g = a &&& f &&& g := by rw [h]
      _ = a := by rw [Nat.and_assoc,e,h]
  have p := step 3
  have q := step 28
  have r := step 224
  suffices ∀ a b c d e l : Bool, (a → d) → (b → e) → (c → l) →
      sub ((if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0))
          ((if d then 1 else 0) + (if e then 2 else 0) + (if l then 4 else 0)) from
    this _ _ _ _ _ _ p q r
  decide

theorem attained : Selector witness := by
  have stateMem (f) (hf : f ∈ flags) : state f ∈ states := by
    have a := List.all_eq_true.mp lifting f hf
    rw [Bool.and_eq_true, decide_eq_true_eq] at a
    exact List.mem_range.mpr a.1
  have pick (f) (hf : f ∈ flags) (x) (p : witness f x) (hx : x ∈ base) :
      (base.all fun y => !sub x y || picks (state f) y) = true ∧
      (states.all fun t => !sub (state f) t || picks t x) = true ∧
      (base.all fun y => !picks (state f) y || row (state f) x != row (state f) y ||
          x == y) = true := by
    have a := List.all_eq_true.mp (List.all_eq_true.mp localControl _ (stateMem f hf)) x hx
    unfold witness at p
    simp only [p, Bool.not_true, Bool.false_or, Bool.and_eq_true] at a
    exact ⟨a.1.1,a.1.2,a.2⟩
  constructor
  · intro f hf g hg s x hx y hy e p
    have a := List.all_eq_true.mp (pick f hf x p hx).2.1 _ (stateMem g hg)
    simp only [nested s, Bool.not_true, Bool.false_or] at a
    have b := List.all_eq_true.mp (pick g hg x a hx).1 y hy
    simpa only [witness, e, Bool.not_true, Bool.false_or] using b
  · intro f hf x hx y hy p q e
    have a := List.all_eq_true.mp (pick f hf x p hx).2.2 y hy
    unfold witness at q
    simpa only [q, Bool.not_true, Bool.false_or, e, bne_self_eq_false, beq_iff_eq] using a

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem sharp : (flags.map (size witness)).sum = 971 := by decide +kernel

/-- A different witness for the weaker matching. Enlarge every input in
its own slice. Each resulting output is charged by at most four inputs.
With no group active the enlargement uses at least three ordinary labels. -/
def enlarge (s x : Nat) :=
  if s == 0 then [7,7,7,7,13,13,14,15,11,11,11,11,13,13,14,15].getD x 0
  else x ||| (if s == 2 then 6 else 3)

set_option maxHeartbeats 4000000 in
theorem routing : states.all (fun s => base.all fun x =>
    sub x (enlarge s x) && (enlarge s x < 16 : Bool) &&
    ((if s == 0 then 3 else 2) ≤ weight (enlarge s x) : Bool) &&
    ((base.filter fun y => row s (enlarge s y) == row s (enlarge s x)).length ≤ 4 : Bool))
    = true := by decide +kernel

def imageSize (s : Nat) := (base.map (row s)).eraseDups.length

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
theorem images : (flags.map (fun f => imageSize (state f))).sum = 1468 := by
  decide +kernel

end UpwardSelector
