import EtaExample

/-! Reconstruct the three label points from application alone.
A left zero applied to any point returns itself. -/
namespace Independent.Eta.Rigid
open Web (Label Token)
open Web.Label Web.Token

abbrev D := Point .chain
abbrev mark (i : Label) : D := letter i

def LeftZero (p : D) := ∀ x, p ⬝ x = p

theorem markLe {p : D} {i} : mark i ≤ p ↔ p.has (atom i) :=
  ⟨fun h => h (hit _),fun h =>
    baseLe (single i) fun _ ht => (List.mem_singleton.mp ht).symm ▸ h⟩

private theorem fromLabel {i} (t : Token) (r : Co .chain (atom i) t) :
    Ent (atom i) t := by
  cases t with
  | atom l =>
    rw [Co] at r
    subst l
    exact .id _
  | rule _ a =>
    rw [Co] at r
    exact .step (fun _ ht => by cases ht) (fromLabel a r.2)

/-- A label is maximal. In a token coherent with that label, the
output must remain coherent with it regardless of the input list. -/
theorem maximal {p : D} {i} (h : p.has (atom i)) : p = mark i := by
  exact Pos.anti (fun t k => (mark i).close (hit _) (fromLabel t (p.ok h k)) (p.good k))
    (markLe.mpr h)

private theorem outputIn {p : D} (z : LeftZero p) {t} (h : p.has t) :
    p.has (out t) := by
  rw [← appGraph p] at h
  obtain ⟨g,k⟩ := h
  change (p ⬝ base g).has (out t) at k
  rwa [z] at k

private theorem peelZero {p : D} (z : LeftZero p) (t : Token) (h : p.has t) :
    ∃ i, p = mark i := by
  cases t with
  | atom i => exact ⟨i,maximal h⟩
  | rule _ a => exact peelZero z a (outputIn z h)

theorem zeros (p : D) : LeftZero p ↔ p = bottom ∨ ∃ i, p = mark i := by
  constructor
  · intro z
    by_cases h : ∃ t, p.has t
    · obtain ⟨t,k⟩ := h
      exact .inr (peelZero z t k)
    exact .inl (Pos.anti (fun t k => (h ⟨t,k⟩).elim) (least _))
  · rintro (rfl | ⟨i,rfl⟩)
    · intro x
      refine Pos.anti ?_ (least _)
      rintro _ ⟨_,h,_⟩
      exact h
    · exact constant i

/-- A test in the language of application. -/
def Can (x y u v : D) := ∃ p : D, p ⬝ x = u ∧ p ⬝ y = v

def Implies (i j k l : Label) := ∀ c, Edge .chain c i j → Edge .chain c k l

private def entry (i k : Label) := rule [atom i] (atom k)

private theorem selfEntry (i k : Label) : Co .chain (entry i k) (entry i k) := by
  simp [entry,Co,Both,R,edgeRefl]

private theorem pairLegal {i j k l} (ne : i ≠ j) (r : Implies i j k l) :
    Legal .chain [entry i k,entry j l] := by
  have cross : Co .chain (entry i k) (entry j l) := by
    rw [entry,entry,Co]
    refine ⟨fun c => ?_,?_⟩
    · simp only [R,List.mem_singleton,forall_eq]
      exact r c
    · intro h
      exact (ne (by simpa only [Co] using h (atom i) (by simp) (atom j) (by simp))).elim
  constructor
  · simp [entry,Good,Cross,Co]
  · simp [Cross,selfEntry,cross,reverseCo cross]

theorem pairs {i j k l} (ne : i ≠ j) :
    Can (mark i) (mark j) (mark k) (mark l) ↔ Implies i j k l := by
  constructor
  · rintro ⟨p,a,b⟩ c h
    have r : Rel c (mark i) (mark j) :=
      baseRel (single i) (single j) (by simpa [Cross,R] using h)
    have q : Rel c (p ⬝ mark i) (p ⬝ mark j) := rowPreserves p r
    rw [a,b] at q
    simpa only [R] using q (hit k) (hit l)
  · intro r
    have g := pairLegal ne r
    exact ⟨base g,
      maximal ⟨[atom i],cover g (entry i k) (by simp),cover (single i)⟩,
      maximal ⟨[atom j],cover g (entry j l) (by simp),cover (single j)⟩⟩

/-- No order, special elements or preservation of the two relations
are included in this definition. -/
structure Auto (f : D → D) : Prop where
  inj : ∀ ⦃x y⦄, f x = f y → x = y
  onto : ∀ y, ∃ x, f x = y
  app : ∀ p x, f (p ⬝ x) = f p ⬝ f x

namespace Auto
variable {f : D → D} (a : Auto f)
include a

theorem mapZero {p} (z : LeftZero p) : LeftZero (f p) := by
  intro y
  obtain ⟨x,rfl⟩ := a.onto y
  rw [← a.app,z]

theorem mapPair {x y u v} (h : Can x y u v) : Can (f x) (f y) (f u) (f v) := by
  obtain ⟨p,rfl,rfl⟩ := h
  exact ⟨f p,(a.app p x).symm,(a.app p y).symm⟩

/-- Two different marks can be interchanged by a row. Monotonicity
prevents interchanging bottom and any other point. -/
theorem markImage (i) : ∃ j, f (mark i) = mark j := by
  rcases (zeros _).mp (a.mapZero (p := mark i) (constant i)) with b | h
  · obtain ⟨j,ne⟩ : ∃ j : Label, i ≠ j := by
      cases i
      · exact ⟨B,by intro h; cases h⟩
      · exact ⟨A,by intro h; cases h⟩
      · exact ⟨A,by intro h; cases h⟩
    obtain ⟨p,u,v⟩ := a.mapPair ((pairs (k := j) (l := i) ne).mpr fun _ => edgeSymm)
    have m : f (mark i) ≤ f (mark j) := by rw [b]; exact least _
    have n := (Action.row p).mono m
    change p ⬝ f (mark i) ≤ p ⬝ f (mark j) at n
    rw [u,v] at n
    exact (different ne (a.inj (Pos.anti m n))).elim
  · exact h

omit a in
private theorem path {i j k : Label} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (u : Implies i k j k) (v : Implies j k i j) : i = A ∧ j = B ∧ k = C := by
  cases i <;> cases j <;> cases k <;> simp_all [Implies,Edge,Bool.forall_bool]

theorem marks (l) : f (mark l) = mark l := by
  obtain ⟨i,hi⟩ := a.markImage A
  obtain ⟨j,hj⟩ := a.markImage B
  obtain ⟨k,hk⟩ := a.markImage C
  have distinct {p q u v : Label} (h : p ≠ q)
      (r : f (mark p) = mark u) (s : f (mark q) = mark v) : u ≠ v := by
    rintro rfl
    exact different h (a.inj (r.trans s.symm))
  have ij := distinct (by intro e; cases e) hi hj
  have ik := distinct (by intro e; cases e) hi hk
  have jk := distinct (by intro e; cases e) hj hk
  have u : Can (mark A) (mark C) (mark B) (mark C) :=
    (pairs (by intro h; cases h)).mpr (by simp [Implies,Edge,Bool.forall_bool])
  have v : Can (mark B) (mark C) (mark A) (mark B) :=
    (pairs (by intro h; cases h)).mpr (by simp [Implies,Edge,Bool.forall_bool])
  have r := a.mapPair u
  have s := a.mapPair v
  rw [hi,hj,hk] at r s
  obtain ⟨rfl,rfl,rfl⟩ := path ij ik jk ((pairs ik).mp r) ((pairs jk).mp s)
  cases l <;> assumption

theorem empty : f bottom = bottom := by
  rcases (zeros _).mp (a.mapZero ((zeros bottom).mpr (.inl rfl))) with b | ⟨i,h⟩
  · exact b
  · have e := a.inj (h.trans (a.marks i).symm)
    have k : (bottom : D).has (atom i) := by rw [e]; exact hit i
    exact k.elim

end Auto
end Independent.Eta.Rigid
