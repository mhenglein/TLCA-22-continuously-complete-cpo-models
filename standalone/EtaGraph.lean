import EtaWeb

/-! The order is exactly pointwise order on rows. The graph
is a two-sided inverse on continuous maps preserving Rel. -/
namespace Independent.Eta
open Web (Token)
open Web.Token

variable {w : Shape}

/-- Fire any rule whose finite demand is supplied. -/
def fire (p x : Point w) : Point w where
  has t := ∃ u, p.has (rule u t) ∧ Fits u x
  good := by
    rintro a ⟨u,k,_⟩
    exact (valid.mp (p.good k)).1
  close := by
    rintro a b ⟨u,k,h⟩ e g
    exact ⟨u,p.close k (.step (fun i hi => ⟨i,hi,.id i⟩) e) (valid.mpr ⟨g,h.legal⟩),h⟩
  ok := by
    rintro a b ⟨u,h,i⟩ ⟨v,k,j⟩
    have l := p.ok h k
    rw [Co] at l
    exact l.2 fun _ hi _ hj => x.ok (i _ hi) (j _ hj)

instance : Action (Point w) where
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

variable {c : Bool} {p q x y : Point w} {f g : Point w → Point w}

theorem applyRel (r : Rel c p q) (s : Rel c x y) : Rel c (p ⬝ x) (q ⬝ y) := by
  rintro a b ⟨u,h,i⟩ ⟨v,k,j⟩
  have l := r h k
  rw [R] at l
  exact l fun _ hi _ hj => s (i _ hi) (j _ hj)

def Preserves (f : Point w → Point w) := ∀ ⦃c x y⦄, Rel c x y → Rel c (f x) (f y)

theorem rowPreserves (p : Point w) : Preserves (fun x => p ⬝ x) :=
  fun _ _ _ r => applyRel (same p) r

/-- For a directed family of pairs take a common stage for the rule
and its finite demand. The two coordinate suprema may vary together. -/
theorem joint {ι : Type} {p x : ι → Point w} {a b : Point w}
    (ne : Nonempty ι)
    (d : ∀ i j, ∃ k, p i ≤ p k ∧ x i ≤ x k ∧ p j ≤ p k ∧ x j ≤ x k)
    (l : Lim p a) (m : Lim x b) : Lim (fun i => p i ⬝ x i) (a ⬝ b) := by
  have dp : Dir p := ⟨ne,fun i j => by
    obtain ⟨k,h,_,g,_⟩ := d i j
    exact ⟨k,h,g⟩⟩
  have dx : Dir x := ⟨ne,fun i j => by
    obtain ⟨k,_,h,_,g⟩ := d i j
    exact ⟨k,h,g⟩⟩
  refine ⟨fun i => am (l.up i) (m.up i),?_⟩
  rintro y hy t ⟨u,r,h⟩
  obtain ⟨i,ri⟩ := occurs dp l r
  obtain ⟨j,hj⟩ := collect dx m h
  obtain ⟨k,ip,_,_,jx⟩ := d i j
  exact hy k ⟨u,ip ri,fun t ht => jx (hj t ht)⟩

/-- Entailment can always be read one arrow deep, even after transitivity. -/
theorem peel {a b} (e : Ent a b) :
    (∀ i, i ∈ need a → ∃ j, j ∈ need b ∧ Ent j i) ∧ Ent (out a) (out b) := by
  induction e with
  | id => exact ⟨fun i k => ⟨i,k,.id _⟩,.id _⟩
  | arrow w p s q =>
    refine ⟨fun i k => ?_,q⟩
    obtain ⟨j,h,g⟩ := p i k
    exact ⟨j,h,s _ _ g⟩
  | trans _ _ ih jh =>
    refine ⟨fun i k => ?_,.trans ih.2 jh.2⟩
    obtain ⟨j,h,e⟩ := ih.1 i k
    obtain ⟨l,m,d⟩ := jh.1 j h
    exact ⟨l,m,.trans d e⟩

structure Map (w : Shape) where
  run : Point w → Point w
  cont : Cont run
  rel : Preserves run

def rows (f : Point w → Point w) (a : Token) :=
  ∃ k : Legal w (need a), (f (base k)).has (out a)

theorem rowsRel (h : ∀ x y, Rel c x y → Rel c (f x) (g y)) {a b}
    (p : rows f a) (q : rows g b) : R w c a b := by
  obtain ⟨u,k⟩ := p
  obtain ⟨v,l⟩ := q
  exact rLaw.mpr fun c => h _ _ (baseRel u v c) k l

def graph (f : Map w) : Point w where
  has := rows f.run
  good := by
    rintro t ⟨u,k⟩
    exact valid.mpr ⟨(f.run _).good k,u⟩
  close := by
    rintro a b ⟨u,k⟩ e g
    have v := (valid.mp g).2
    have inc : base u ≤ base v := by
      apply baseLe
      intro i hi
      exact ⟨u.1 i hi,(peel e).1 i hi⟩
    exact ⟨v,(f.run _).close (f.cont.mono inc k) (peel e).2 (valid.mp g).1⟩
  ok := by
    intro a b p q
    refine coLaw.mpr ⟨fun _ => rowsRel (f := f.run) (g := f.run) (fun _ _ r => f.rel r) p q,?_⟩
    obtain ⟨u,k⟩ := p
    obtain ⟨v,l⟩ := q
    intro c
    obtain ⟨z,m,n⟩ := common u v c
    exact (f.run z).ok (f.cont.mono m k) (f.cont.mono n l)

theorem graphMono {f g : Map w} (h : ∀ x, f.run x ≤ g.run x) : graph f ≤ graph g := by
  rintro a ⟨k,v⟩
  exact ⟨k,h _ v⟩

theorem graphApp (f : Map w) (x : Point w) : graph f ⬝ x = f.run x := by
  apply Pos.anti
  · rintro t ⟨u,⟨g,k⟩,r⟩
    exact f.cont.mono (baseLe g r) k
  · intro t h
    obtain ⟨i,k⟩ := occurs (f.cont.map (partsDir x)) (f.cont.lim (partsDir x) (partsLim x)) h
    exact ⟨i.val,⟨i.property.legal,k⟩,i.property⟩

def rowMap (p : Point w) : Map w := ⟨fun x => p ⬝ x,Action.row p,rowPreserves p⟩

/-- Recover every token by probing at the least point covering its demand.
Conversely any rule firing there entails the token by input variance. -/
theorem appGraph (p : Point w) : graph (rowMap p) = p := by
  apply Pos.anti
  · rintro a ⟨g,u,k,h⟩
    have good : Good w a := valid.mpr ⟨(valid.mp (p.good k)).1,g⟩
    apply p.close k _ good
    exact Ent.step (fun i hi => (h i hi).2) (.id _)
  · intro a h
    have g := (valid.mp (p.good h)).2
    exact ⟨g,need a,p.close h (expand a) (valid.mpr ⟨(valid.mp (p.good h)).1,g⟩),cover g⟩

theorem reflect (h : ∀ x, p ⬝ x ≤ q ⬝ x) : p ≤ q := by
  have r := graphMono (f := rowMap p) (g := rowMap q) h
  rwa [appGraph,appGraph] at r

theorem extensional (h : ∀ x, p ⬝ x = q ⬝ x) : p = q :=
  Pos.anti (reflect fun x => by rw [h x]; exact rr)
    (reflect fun x => by rw [h x]; exact rr)

def Realized (f : Point w → Point w) := ∃ p : Point w, ∀ t, p ⬝ t = f t

theorem criterion (f : Point w → Point w) : Realized f ↔ Cont f ∧ Preserves f := by
  constructor
  · rintro ⟨p,h⟩
    rw [← funext h]
    exact ⟨Action.row p,rowPreserves p⟩
  · rintro ⟨c,h⟩
    exact ⟨graph ⟨f,c,h⟩,graphApp _⟩

end Independent.Eta
