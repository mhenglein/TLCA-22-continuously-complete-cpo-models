import Web

/-! Exactly the continuous maps respecting Rel are application rows. -/
namespace Independent.Web
open Token

/-- Fire any rule whose finite demand is supplied. -/
def fire (p x : Point) : Point where
  has t := ∃ u, p.has (rule u t) ∧ Fits u x
  ok := by
    rintro a b ⟨u,h,i⟩ ⟨v,k,j⟩
    have l := p.ok h k
    rw [Co] at l
    exact l.2 fun _ hi _ hj => x.ok (i _ hi) (j _ hj)

instance : Action Point where
  ap := fire
  row p := by
    constructor
    · rintro x y h a ⟨u,k,r⟩
      exact ⟨u,k,fun t l => h (r t l)⟩
    · rintro ι s x d l y hy a ⟨u,k,r⟩
      obtain ⟨i,hs⟩ := collect d l r
      exact hy i ⟨u,k,hs⟩
  col x := by
    constructor
    · rintro p q h a ⟨u,k,r⟩
      exact ⟨u,h k,r⟩
    · rintro ι s z d l y hy a ⟨u,k,r⟩
      obtain ⟨i,h⟩ := occurs d l k
      exact hy i ⟨u,h,r⟩

variable {p q x y : Point} {f g : Point → Point}

theorem applyRel (r : Rel p q) (s : Rel x y) : Rel (p ⬝ x) (q ⬝ y) := by
  rintro a b ⟨u,h,i⟩ ⟨v,k,j⟩
  have l := r h k
  rw [R] at l
  exact l fun _ hi _ hj => s (i _ hi) (j _ hj)

def Preserves (f : Point → Point) := ∀ ⦃x y⦄, Rel x y → Rel (f x) (f y)

theorem rowPreserves (p : Point) : Preserves (fun x => p ⬝ x) :=
  fun _ _ r => applyRel (same p) r

/-- An exact list of the tokens of a finite point. Repetition is harmless. -/
def Lists (u : List Token) (x : Point) := ∀ a, a ∈ u ↔ x.has a

theorem Lists.bound {u v} (hx : Lists u x) (hy : Lists v y)
    (j : ∀ i, i ∈ u → ∀ k, k ∈ v → Co i k) :
    ∃ z, x ≤ z ∧ y ≤ z := by
  have c : ∀ i k, x.has i → y.has k → Co i k :=
    fun i k r s => j _ ((hx _).mpr r) _ ((hy _).mpr s)
  have ok : ∀ ⦃i k⦄, x.has i ∨ y.has i → x.has k ∨ y.has k → Co i k := by
    rintro i k (r|r) (s|s)
    · exact x.ok r s
    · exact c _ _ r s
    · exact reverseCo (c _ _ s r)
    · exact y.ok r s
  exact ⟨⟨fun i => x.has i ∨ y.has i,ok⟩,fun _ h => .inl h,fun _ h => .inr h⟩

structure Map where
  run : Point → Point
  cont : Cont run
  rel : Preserves run

/-- Use all finite witnesses, including nonminimal ones. -/
def rows (f : Point → Point) : Token → Prop
  | atom _ => False
  | rule u a => ∃ x, Lists u x ∧ (f x).has a

theorem rowsRel (h : ∀ x y, Rel x y → Rel (f x) (g y)) {a b}
    (i : rows f a) (j : rows g b) : R a b := by
  cases a with
  | atom => cases i
  | rule u a =>
    cases b with
    | atom => cases j
    | rule v b =>
      obtain ⟨x,hx,l⟩ := i
      obtain ⟨y,hy,m⟩ := j
      rw [R]
      intro k
      exact h x y (fun _ _ r s => k _ ((hx _).mpr r) _ ((hy _).mpr s)) l m

def graph (f : Map) : Point where
  has := rows f.run
  ok := by
    intro a b i j
    have r := rowsRel (f := f.run) (g := f.run) (fun _ _ h => f.rel h) i j
    cases a with
    | atom => cases i
    | rule u a =>
      cases b with
      | atom => cases j
      | rule v b =>
        obtain ⟨x,hx,l⟩ := i
        obtain ⟨y,hy,m⟩ := j
        rw [Co]
        refine ⟨r,fun k => ?_⟩
        obtain ⟨z,xz,yz⟩ := hx.bound hy k
        exact (f.run z).ok (f.cont.mono xz l) (f.cont.mono yz m)

theorem graphMono {f g : Map} (h : ∀ x, f.run x ≤ g.run x) : graph f ≤ graph g := by
  intro t i
  cases t with
  | atom => cases i
  | rule u a =>
    obtain ⟨x,k,l⟩ := i
    exact ⟨x,k,h x l⟩

theorem graphApp (f : Map) (x : Point) : graph f ⬝ x = f.run x := by
  apply Pos.anti
  · rintro a ⟨u,k,h⟩
    obtain ⟨z,hz,l⟩ := k
    exact f.cont.mono (show z ≤ x from fun t m => h t ((hz t).mpr m)) l
  · intro a h
    obtain ⟨u,k⟩ := occurs (f.cont.map (partsDir x))
      (f.cont.lim (partsDir x) (partsLim x)) h
    exact ⟨u.val,⟨part x u,fun _ => Iff.rfl,k⟩,u.property⟩

def Realized (f : Point → Point) := ∃ p : Point, ∀ t, p ⬝ t = f t

theorem criterion (f : Point → Point) : Realized f ↔ Cont f ∧ Preserves f := by
  constructor
  · rintro ⟨p,e⟩
    rw [← show (fun t => p ⬝ t) = f from funext e]
    exact ⟨Action.row p,rowPreserves p⟩
  · rintro ⟨c,r⟩
    exact ⟨graph ⟨f,c,r⟩,graphApp _⟩

end Independent.Web
