import OmissionTwoPairs

/-! Counting the sides of complementary pairs. Two good inputs with
the same output imply a different uniqueness property for the
complement of either input. -/
namespace Independent.OmissionTwo
open WitnessCube FiniteRange Spectrum

variable {A : Type} {v u : List A} {H : (A → Prop) → A → Prop}
  {s t : A → Prop} {G J : (A → Prop) → Prop} {x y z a b : A} {k n : Nat}

def other (v : List A) (s : A → Prop) (i : A) := i ∈ v ∧ ¬s i

structure Good (v : List A) (H : (A → Prop) → A → Prop) (s : A → Prop) : Prop where
  inside : On v s
  beat : ∀ x ∈ v, ¬s x → ∃ y, s y ∧ Beat H x y

def Largest (v : List A) (H : (A → Prop) → A → Prop) (s : A → Prop) :=
  On v s ∧ ∀ t, On v t → H s = H t → incl t s

def Safe (v : List A) (H : (A → Prop) → A → Prop) (s : A → Prop) :=
  Largest v H s ∨ (Good v H s ∧ ∀ t, Good v H t → H s = H t → s = t)

theorem same (st : incl s t) (ts : incl t s) : s = t :=
  funext fun i => propext ⟨st i,ts i⟩

theorem other_other (onv : On v s) : other v (other v s) = s := by
  apply same
  · exact fun i hi => Classical.byContradiction fun ni => hi.2 ⟨hi.1,ni⟩
  exact fun i si => ⟨onv i si,fun hi => hi.2 si⟩

theorem Good.larger (g : Good v H s) (h : Valid v H)
    (tv : On v t) (st : incl s t) (e : H s = H t) : s = t := by
  apply same st
  intro i ti
  apply Classical.byContradiction
  intro bad
  obtain ⟨j,sj,w⟩ := g.beat i (tv i ti) bad
  exact bad (h.sub s i (e.symm ▸ w.force h ti (st j sj)))

theorem Safe.unique (p : Safe v H s) (q : Safe v H t) (h : Valid v H)
    (e : H s = H t) : s = t := by
  rcases p with ⟨sv,ls⟩|⟨gs,us⟩ <;> rcases q with ⟨tv,lt⟩|⟨gt,_⟩
  · exact same (lt s sv e.symm) (ls t tv e)
  · exact (gt.larger h sv (ls t gt.inside e) e.symm).symm
  · exact gs.larger h tv (lt s gs.inside e.symm) e
  exact us t gt e

theorem Safe.on (p : Safe v H s) : On v s :=
  p.elim (fun h => h.1) (fun h => h.1.inside)

theorem victim (all : ¬HasBad v H) (ha : a ∈ v) (hb : b ∈ v)
    (ab : a ≠ b) (z : Zero (H (pair a b))) :
    ∃ i ∈ v, Beat H a i ∧ Beat H b i := by
  apply Classical.byContradiction
  intro no
  exact all ⟨a,b,ha,hb,ab,z,fun i hi w r => no ⟨i,hi,w,r⟩⟩

theorem good_side (h : Valid v H) (all : ¬HasBad v H) (sv : On v s) :
    Good v H s ∨ Good v H (other v s) := by
  by_cases g : Good v H s
  · exact .inl g
  right
  refine ⟨fun _ e => e.1,?_⟩
  intro x hx nx
  have sx : s x := Classical.byContradiction fun n => nx ⟨hx,n⟩
  apply Classical.byContradiction
  intro no
  apply g
  refine ⟨sv,?_⟩
  intro y hy ny
  have d : x ≠ y := fun e => ny (e ▸ sx)
  rcases play h d with w|w|z
  · exact (no ⟨y,⟨hy,ny⟩,w⟩).elim
  · exact ⟨x,sx,w⟩
  obtain ⟨i,hi,xi,yi⟩ := victim all hx hy d z
  exact ⟨i,Classical.byContradiction (fun ni => no ⟨i,⟨hi,ni⟩,xi⟩),yi⟩

/-- Any member of one difference wins against the other difference. -/
theorem across (h : Valid v H) (g : Good v H s) (f : Good v H t)
    (e : H s = H t) (sx : s x) (nt : ¬t x) :
    ∃ y, t y ∧ ¬s y ∧ Beat H x y := by
  obtain ⟨y,ty,w⟩ := f.beat x (g.inside x sx) nt
  exact ⟨y,ty,fun sy => nt (h.sub t x (e ▸ w.force h sx sy)),w⟩

theorem two_lost (h : Valid v H) (g : Good v H s) (f : Good v H t)
    (e : H s = H t) (d : s ≠ t) :
    ∃ a b, t a ∧ t b ∧ ¬s a ∧ ¬s b ∧ a ≠ b := by
  obtain ⟨x,sx,nt⟩ : ∃ x, s x ∧ ¬t x := by
    apply Classical.byContradiction
    intro no
    exact d (g.larger h f.inside
      (fun i si => Classical.byContradiction fun ni => no ⟨i,si,ni⟩) e)
  obtain ⟨a,ta,na,_⟩ := across h g f e sx nt
  obtain ⟨y,sy,ny,ay⟩ := across h f g e.symm ta na
  obtain ⟨b,tb,nb,yb⟩ := across h g f e sy ny
  exact ⟨a,b,ta,tb,na,nb,fun p => ay.asym (p.symm ▸ yb)⟩

/-- If two good inputs collide, the complement of the first is the
greatest input giving its own output. It need not be a good input. -/
theorem repair (h : Valid v H) (all : ¬HasBad v H) (g : Good v H s) (f : Good v H t)
    (e : H s = H t) (d : s ≠ t) : Largest v H (other v s) := by
  obtain ⟨a,b,ta,tb,na,nb,ab⟩ := two_lost h g f e d
  have ha := f.inside _ ta
  have hb := f.inside _ tb
  have la : ¬H t a := fun p => na (h.sub s a (e.symm ▸ p))
  have lb : ¬H t b := fun p => nb (h.sub s b (e.symm ▸ p))
  have hits {i} (si : s i) (ni : ¬t i) : Beat H i a ∨ Beat H i b := by
    obtain ⟨z,tz,nz,iz⟩ := across h g f e si ni
    by_cases za : z = a
    · exact .inl (za ▸ iz)
    by_cases zb : z = b
    · exact .inr (zb ▸ iz)
    have hz := h.cap t a b ha hb ab ta tb la lb z (f.inside z tz) tz za zb
    exact (nz (h.sub s z (e.symm ▸ hz))).elim
  obtain ⟨x,hx,ax,bx⟩ := victim all ha hb ab (h.miss_pair ta tb la lb)
  have nx : ¬s x := by
    intro sx
    have nt : ¬t x := fun tx => la (ax.force h ta tx)
    exact (hits sx nt).elim ax.asym bx.asym
  have co : other v s x := ⟨hx,nx⟩
  have oa : H (other v s) a := ax.force h ⟨ha,na⟩ co
  have ob : H (other v s) b := bx.force h ⟨hb,nb⟩ co
  refine ⟨fun _ hi => hi.1,?_⟩
  intro u uv eu i ui
  have ua := h.sub u a (eu ▸ oa)
  have ub := h.sub u b (eu ▸ ob)
  refine ⟨uv i ui,?_⟩
  intro si
  have none : ¬H u i := fun hi => (h.sub (other v s) i (eu.symm ▸ hi)).2 si
  by_cases ti : t i
  · let q := add i (pair a b)
    have qt : incl q t := add_sub ti (pair_sub ta tb)
    have qu : incl q u := add_sub ui (pair_sub ua ub)
    have qi := h.cap q a b ha hb ab (Or.inr (.inl rfl)) (Or.inr (.inr rfl))
      (fun r => la (h.inc q t qt a r)) (fun r => lb (h.inc q t qt b r))
      i (uv _ ui) (.inl rfl) (fun p => na (p ▸ si)) (fun p => nb (p ▸ si))
    exact none (h.inc q u qu i qi)
  exact (hits si ti).elim (fun w => none (w.force h ui ua)) (fun w => none (w.force h ui ub))

theorem safe_side (h : Valid v H) (all : ¬HasBad v H) (sv : On v s) :
    Safe v H s ∨ Safe v H (other v s) := by
  have step {u} (g : Good v H u) : Safe v H u ∨ Safe v H (other v u) := by
    by_cases ex : ∃ t, Good v H t ∧ H u = H t ∧ u ≠ t
    · obtain ⟨t,f,e,d⟩ := ex
      exact .inr (.inl (repair h all g f e d))
    exact .inl (.inr ⟨g,fun t f e => Classical.byContradiction fun d => ex ⟨t,f,e,d⟩⟩)
  rcases good_side h all sv with g|g
  · exact step g
  have r := step g
  rw [other_other sv] at r
  exact r.symm

/-- Add the full input to the existing enumeration of proper subsets. -/
theorem power (nd : v.Nodup) :
    ∃ ps : List (A → Prop), ps.Nodup ∧ ps.length = 2 ^ v.length ∧
      ∀ p ∈ ps, On v p := by
  obtain ⟨qs,d,k,_⟩ := enumerate nd
  refine ⟨(fun i => i ∈ v) :: qs.map Cube.has, List.nodup_cons.mpr ⟨?_,?_⟩, ?_, ?_⟩
  · intro m
    obtain ⟨q,_,e⟩ := List.mem_map.mp m
    obtain ⟨i,hi,ni⟩ := q.miss
    exact ni (e.symm ▸ hi)
  · apply injectiveList d
    intro i _ j _ e
    exact Cube.ext fun x => by rw [e]
  · rw [List.length_cons,List.length_map,k]
    have p : 0 < 2^v.length := Nat.two_pow_pos _
    omega
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact fun _ h => h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  exact q.sub

/-- Pick an input from each complementary pair. As in C016 the original
side is recoverable by comparing membership to that of the head. -/
theorem half (nd : (a :: v).Nodup) (h : Valid (a :: v) H)
    (all : ¬HasBad (a :: v) H) : Plain (a :: v) H v.length := by
  classical
  intro rows cov
  obtain ⟨ps,d,len,onv⟩ := power (List.nodup_cons.mp nd).2
  let side (s : A → Prop) := if Safe (a :: v) H s then s else other (a :: v) s
  have safe (s) (hs : s ∈ ps) : Safe (a :: v) H (side s) := by
    unfold side
    split
    · assumption
    exact (safe_side h all (s := s) (fun i hi => List.mem_cons_of_mem _ (onv _ hs i hi))).resolve_left
      (by assumption)
  have read (s) (hs : s ∈ ps) (i) (hi : i ∈ v) :
      s i ↔ ¬ (side s i ↔ side s a) := by
    have na : ¬s a := fun e => (List.nodup_cons.mp nd).1 (onv _ hs a e)
    unfold side
    split <;> simp [na,other,hi]
  have dist := injectiveList d (fun s => H (side s)) (by
    intro s hs t ht e
    have eq := (safe s hs).unique (safe t ht) h e
    funext i
    apply propext
    by_cases hi : i ∈ v
    · rw [read s hs i hi,read t ht i hi,eq]
    exact ⟨fun si => (hi (onv s hs _ si)).elim,fun ti => (hi (onv t ht _ ti)).elim⟩)
  have c := dist.length_le_of_subset (l₂ := rows) (by
    intro w hw
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hw
    exact cov _ (safe s hs).on trivial)
  rwa [List.length_map,len] at c

end Independent.OmissionTwo
