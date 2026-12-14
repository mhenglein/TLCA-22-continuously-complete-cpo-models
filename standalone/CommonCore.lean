import Std
/-! A contraction on the optional labels can occur as an entire family
of extra values of a proper assignment. The three copies of the core
index the ordinary labels, their partners, and the holes, respectively. -/
namespace CommonCore
open Classical
noncomputable section
variable {A B : Type}

structure Row (A B : Type) where
  center : Prop
  last : Prop
  ordinary : A → Prop
  core : B → Prop
  tag : B → Prop
  hole : B → Prop

def Sub (S T : Row A B) : Prop :=
  (S.center → T.center) ∧ (S.last → T.last) ∧
  (∀ x, S.ordinary x → T.ordinary x) ∧ (∀ b, S.core b → T.core b) ∧
  (∀ b, S.tag b → T.tag b) ∧ (∀ b, S.hole b → T.hole b)

def Full (S : Row A B) : Prop :=
  S.center ∧ S.last ∧ (∀ x, S.ordinary x) ∧ (∀ b, S.core b) ∧
  (∀ b, S.tag b) ∧ (∀ b, S.hole b)

def rest (S : Row A B) : Prop :=
  S.last ∨ (∃ x, S.ordinary x) ∨ ∃ b, S.core b ∨ S.tag b ∨ S.hole b

def fire (S : Row A B) : Prop :=
  S.center ∧ (∀ b, S.core b) ∧ ∃ x, S.ordinary x

abbrev Map (A : Type) := (A → Prop) → A → Prop

def inc (H : Map A) : Prop :=
  ∀ X Y, (∀ x, X x → Y x) → ∀ x, H X x → H Y x

def assign (H : Map A) (S : Row A B) : Row A B where
  center := S.center
  last := S.last ∨ (∀ b, S.core b) ∧ ∀ x, S.ordinary x
  ordinary x := S.ordinary x ∨ fire S ∧ ¬H (fun a => ¬S.ordinary a) x
  core b := S.core b ∨ S.center ∧ S.tag b
  tag b := S.tag b ∨ S.center ∧ rest S
  hole b := S.hole b ∨ S.center ∧ S.tag b

theorem extensive (H : Map A) (S : Row A B) : Sub S (assign H S) :=
  ⟨id, Or.inl, fun _ => Or.inl, fun _ => Or.inl, fun _ => Or.inl, fun _ => Or.inl⟩

theorem increasing {H : Map A} (h : inc H) {S T : Row A B} (st : Sub S T) :
    Sub (assign H S) (assign H T) := by
  obtain ⟨c,z,v,j,p,l⟩ := st
  have more : rest S → rest T := by
    rintro (w | ⟨x,w⟩ | ⟨b,w⟩)
    · exact .inl (z w)
    · exact .inr (.inl ⟨x,v x w⟩)
    · exact .inr (.inr ⟨b,Or.imp (j b) (Or.imp (p b) (l b)) w⟩)
  have fires : fire S → fire T := by
    rintro ⟨a,f,x,e⟩
    exact ⟨c a,fun b => j b (f b),x,v x e⟩
  refine ⟨c, Or.imp z (fun w => ⟨fun b => j b (w.1 b),fun x => v x (w.2 x)⟩),
    ?_, fun b => Or.imp (j b) (And.imp c (p b)),
    fun b => Or.imp (p b) (And.imp c more), fun b => Or.imp (l b) (And.imp c (p b))⟩
  exact fun x => Or.imp (v x) (And.imp fires (fun no u =>
    no (h _ _ (fun a n e => n (v a e)) x u)))

def bit (p : Prop) : Nat := if p then 1 else 0

def count (v : List A) (p : A → Prop) : Nat :=
  (v.filter fun x => decide (p x)).length

def size (v : List A) (b : List B) (S : Row A B) : Nat :=
  bit S.center + bit S.last + count v S.ordinary +
    count b S.core + count b S.tag + count b S.hole

theorem split (l : List A) (p q : A → Prop) (all : ∀ x, p x ∨ q x) :
    l.length ≤ count l p + count l q := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have w := all x
    by_cases px : p x <;> by_cases qx : q x <;>
      simp [count,px,qx] at w ih ⊢ <;> omega

theorem whole (l : List A) (p : A → Prop) (h : ∀ x, p x) :
    count l p = l.length := by simp [count,h]

/-- Proper at rank |v|+|b|+2. If the variable rule fires, the
missing ordinary labels cost at most |b|. To cover all holes the
input must pay for a tag or hole at each core index. -/
theorem proper (v : List A) (b : List B) (pos : 0 < b.length)
    {H : Map A} (sub : ∀ X x, H X x → X x)
    (loss : ∀ X, (∀ x, ¬H X x) → count v X ≤ b.length)
    (S : Row A B) (small : size v b S < v.length + b.length + 2) :
    ¬Full (assign H S) := by
  rintro ⟨hc,hz,hv,hj,_,hl⟩
  change S.center at hc
  have tagPrice := split b S.hole S.tag (fun x => (hl x).imp_right And.right)
  have corePrice := split b S.core S.tag (fun x => (hj x).imp_right And.right)
  unfold size at small
  have centerCost : bit S.center = 1 := by simp [bit,hc]
  rcases hz with last | ⟨cores,vars⟩
  · have lastCost : bit S.last = 1 := by simp [bit,last]
    by_cases f : fire S
    · have allCore := whole b S.core f.2.1
      have bound := loss (fun a => ¬S.ordinary a) (by
        intro a
        rcases hv a with h | e
        · exact fun u => sub _ a u h
        · exact e.2)
      have cover := split v S.ordinary (fun a => ¬S.ordinary a) (fun a => em _)
      omega
    · have allVar := whole v S.ordinary (fun x => (hv x).resolve_right (fun e => f e.1))
      omega
  · have allCore := whole b S.core cores
    have allVar := whole v S.ordinary vars
    omega

/-- The actual input keeps the core and the complementary ordinary labels.
No partner or hole is itself used as an input. -/
def face (X : A → Prop) : Row A B :=
  ⟨True,False,fun x => ¬X x,fun _ => True,fun _ => False,fun _ => False⟩

def decode (R : Row A B) (x : A) : Prop := ¬R.ordinary x

def encode (Y : A → Prop) : Row A B :=
  ⟨True,False,fun x => ¬Y x,fun _ => True,fun _ => True,fun _ => False⟩

theorem short (v : List A) (b : List B) (X : A → Prop) :
    size v b (face X) < v.length + b.length + 2 := by
  have cnt : count v (fun a => ¬X a) ≤ v.length := List.length_filter_le _ _
  have yes := whole b (fun _ => True) (fun _ => trivial)
  have no : count b (fun _ => False) = 0 := by
    unfold count
    simp
  simp only [size,face,yes,no]
  have pos : bit True = 1 := by simp [bit]
  have neg : bit False = 0 := by simp [bit]
  omega

/-- For a proper nonempty deletion, the entire output is known, including
the tags and the missing last label. There is no hidden multiplicity. -/
theorem recover {H : Map A} (sub : ∀ X x, H X x → X x)
    {X : A → Prop} (ne : ∃ x, X x) (miss : ∃ x, ¬X x) :
    assign H (face X : Row A B) = encode (H X) := by
  have no : ¬∀ x, ¬X x := fun h => h ne.choose ne.choose_spec
  have eq : (fun x => ¬¬X x) = X := by funext a; simp
  have same : (fun a => ¬X a ∨ (∀ _ : B, True) ∧ ¬H X a) = (fun a => ¬H X a) := by
    funext a
    apply propext
    exact ⟨fun h => h.elim (fun n y => n (sub _ _ y)) And.right, fun n => .inr ⟨fun _ => trivial,n⟩⟩
  simp only [assign,face,encode,fire,rest,eq,miss,no,true_and,
    false_or,or_true,true_or,and_true,and_false,same]

theorem uncode (Y : A → Prop) : decode (encode Y : Row A B) = Y := by
  funext x
  simp [decode,encode]

/-- One additional value suffices to cover the full image, unless H is
the identity (when the lower bound on its image is immediate). -/
theorem restore {H : Map A} (sub : ∀ X x, H X x → X x) (up : inc H)
    (top : H (fun _ => True) = fun _ => True) (changed : ¬∀ X, H X = X)
    {xs : List (Row A B)}
    (cover : ∀ X : A → Prop, (∃ x, X x) → (∃ x, ¬X x) → assign H (face X) ∈ xs) :
    ∃ ys : List (A → Prop), ys.length = xs.length + 1 ∧ ∀ X, H X ∈ ys := by
  have few (X : A → Prop) (a : ∃ x, X x) (b : ∃ x, ¬X x) :
      H X ∈ xs.map decode := by
    exact List.mem_map.mpr ⟨_,cover X a b,by rw [recover sub a b,uncode]⟩
  have erased : ∃ (X : A → Prop) (x : A), X x ∧ ¬H X x := by
    apply Classical.byContradiction
    intro none
    apply changed
    intro X
    funext x
    exact propext ⟨sub X x,fun w => Classical.byContradiction fun n => none ⟨X,x,w,n⟩⟩
  obtain ⟨T,t,ht,loss⟩ := erased
  have missing : ∃ y, ¬ T y := by
    apply Classical.byContradiction
    intro all
    have eq : T = fun _ => True := by
      funext y
      exact propext ⟨fun _ => trivial,fun _ => Classical.byContradiction fun n => all ⟨y,n⟩⟩
    exact loss (by rw [eq,top];trivial)
  obtain ⟨y,ny⟩ := missing
  let L (x : A) := x = t
  have small : ∀ x, L x → T x := fun x e => (show x = t from e).symm ▸ ht
  have empty : H L = fun _ => False := by
    funext x
    apply propext
    refine ⟨fun e => ?_,False.elim⟩
    have eq : x = t := sub L x e
    exact loss (eq ▸ up L T small x e)
  have found := few L ⟨t,rfl⟩ ⟨y,fun e => ny (small y e)⟩
  rw [empty] at found
  refine ⟨(fun _ => True) :: xs.map decode, by simp, ?_⟩
  intro X
  by_cases properX : ∃ x, ¬X x
  · apply List.mem_cons_of_mem
    by_cases positive : ∃ x, X x
    · exact few X positive properX
    · have bot : H X = fun _ => False := by
        funext x
        exact propext ⟨fun e => positive ⟨x,sub X x e⟩,False.elim⟩
      rwa [bot]
  · have eq : X = fun _ => True := by
      funext x
      exact propext ⟨fun _ => trivial,fun _ => Classical.byContradiction fun n => properX ⟨x,n⟩⟩
    rw [eq,top]
    exact List.mem_cons_self

/-- Realize an index by using each ordinary variable itself and the
partner of each selected core label. Only the input controls the rules. -/
def chosen (P : A → Prop) (Q : B → Prop) (z : Prop) : Row A B :=
  ⟨True,z,P,fun _ => False,Q,fun _ => False⟩

theorem traces (H : Map A) (b : B) (P : A → Prop) (Q : B → Prop) (z : Prop) :
    let R := assign H (chosen P Q z)
    R.last = z ∧ R.ordinary = P ∧ R.core = Q ∧ R.hole = Q := by
  have none : ¬ (∀ _ : B, False) := fun f => f b
  simp [assign,chosen,fire,none]

theorem unlisted {H : Map A} (sub : ∀ X x, H X x → X x) (b : B)
    {X : A → Prop} (ne : ∃ x, X x) (miss : ∃ x, ¬X x)
    (P : A → Prop) (Q : B → Prop) (z : Prop) :
    assign H (face X : Row A B) ≠ assign H (chosen P Q z) := by
  intro same
  obtain ⟨_,_,j,h⟩ := traces H b P Q z
  rw [← same, recover sub ne miss] at j h
  have e := congrFun (j.trans h.symm) b
  exact (show True = False from e) ▸ trivial

/-- The full image has at least n+1 elements iff the actual family of
exceptional values has at least n. The upper endpoint is unique because
H fixes the whole set. An erased singleton accounts for the lower endpoint. -/
theorem bridge {H : Map A} (sub : ∀ X x, H X x → X x) (up : inc H)
    (top : H (fun _ => True) = fun _ => True) (changed : ¬∀ X, H X = X)
    (B : Type) (n : Nat) :
    (∀ ys : List (A → Prop), (∀ X, H X ∈ ys) → n + 1 ≤ ys.length) ↔
    (∀ xs : List (Row A B),
      (∀ X : A → Prop, (∃ x, X x) → (∃ x, ¬X x) → assign H (face X) ∈ xs) →
      n ≤ xs.length) := by
  constructor
  · intro large xs cover
    obtain ⟨ys,len,all⟩ := restore sub up top changed cover
    have := large ys all
    omega
  · intro localBound ys all
    have t := all (fun _ => True)
    rw [top] at t
    have pos := List.length_pos_of_mem t
    let zs := ys.erase (fun _ => True)
    have bound := localBound (zs.map encode) (by
      intro X ne miss
      rw [recover sub ne miss]
      apply List.mem_map_of_mem
      have diff : H X ≠ (fun _ => True) := by
        intro eq
        obtain ⟨x,hx⟩ := miss
        exact hx (sub X x (by rw [eq]; trivial))
      exact (List.mem_erase_of_ne diff).mpr (all X))
    rw [List.length_map] at bound
    unfold zs at bound
    rw [List.length_erase_of_mem t] at bound
    omega

end
end CommonCore
