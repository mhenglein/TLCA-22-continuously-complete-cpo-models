import SpectrumEdges

/-! A monotone contractive map on a Boolean lattice has at least half as
many outputs as inputs if every two-element set has a nonempty output. -/
namespace Independent.Spectrum.Tournament
open WitnessCube FiniteRange
universe u
variable {A : Type u} {v : List A} {H : (A → Prop) → A → Prop}

/-- Only the retention of the chosen pair winners is needed below. -/
structure Games (v : List A) (H : (A → Prop) → A → Prop) where
  wins : A → A → Prop
  play : ∀ x, x ∈ v → ∀ y, y ∈ v → x ≠ y → wins x y ∨ wins y x
  asym : ∀ x y, wins x y → ¬ wins y x
  keep : ∀ s x y, s x → s y → wins x y → H s x
  sub : ∀ s x, H s x → s x

variable (g : Games v H)

def Games.Good (s : A → Prop) :=
  ∀ x, x ∈ v → ¬ s x → ∃ y, y ∈ v ∧ s y ∧ g.wins x y

theorem Games.eitherSide (s : A → Prop) :
    g.Good s ∨ g.Good (fun x => ¬ s x) := by
  classical
  by_cases a : g.Good s
  · exact .inl a
  right
  intro x hx nn
  have sx := Classical.byContradiction nn
  apply Classical.byContradiction
  intro no
  apply a
  intro y hy ny
  have ne : x ≠ y := fun e => ny (e ▸ sx)
  rcases g.play x hx y hy ne with w | w
  · exact (no ⟨y,hy,ny,w⟩).elim
  exact ⟨x,hx,sx,w⟩

/-- A collision cannot hide two vertices on the same side of a difference. -/
theorem Games.recover {s t : A → Prop} (a : g.Good s) (b : g.Good t)
    (e : H s = H t) (x : A) (hx : x ∈ v) (sx : s x) : t x := by
  apply Classical.byContradiction
  intro nx
  obtain ⟨y,hy,ty,w⟩ := b x hx nx
  have ny : ¬ s y := fun sy => nx (g.sub t x (e ▸ g.keep s x y sx sy w))
  obtain ⟨z,hz,sz,u⟩ := a y hy ny
  have nz : ¬ t z := fun tz => ny (g.sub s y (e.symm ▸ g.keep t y z ty tz u))
  have ne : x ≠ z := fun h => g.asym x y w (h.symm ▸ u)
  rcases g.play x hx z hz ne with l | l
  · exact nx (g.sub t x (e ▸ g.keep s x z sx sz l))
  exact nz (g.sub t z (e ▸ g.keep s z x sz sx l))

private theorem power (l : List A) (nd : l.Nodup) :
    ∃ ps : List (A → Prop), ps.Nodup ∧ ps.length = 2 ^ l.length ∧
      ∀ p, p ∈ ps → ∀ i, p i → i ∈ l := by
  obtain ⟨qs,d,k,_⟩ := enumerate nd
  refine ⟨(fun i => i ∈ l) :: qs.map Cube.has, List.nodup_cons.mpr ⟨?_,?_⟩, ?_, ?_⟩
  · intro m
    obtain ⟨q,_,e⟩ := List.mem_map.mp m
    obtain ⟨i,hi,ni⟩ := q.miss
    exact ni (e.symm ▸ hi)
  · apply injectiveList d
    intro x _ y _ e
    exact Cube.ext fun i => by rw [e]
  · rw [List.length_cons,List.length_map,k]
    have p : 0 < 2^l.length := Nat.two_pow_pos _
    omega
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact fun _ h => h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
  exact q.sub

/-- Index complementary pairs by their side omitting the head of the list.
The chosen good side determines this index by membership of the head. -/
theorem Games.bound {a : A} {l : List A} (d : (a :: l).Nodup)
    (games : Games (a :: l) H) {xs : List (A → Prop)} (cover : ∀ s, H s ∈ xs) :
    2^l.length ≤ xs.length := by
  classical
  let side (s : A → Prop) := if games.Good s then s else fun i => ¬ s i
  have good (s) : games.Good (side s) := by
    unfold side
    split
    · assumption
    · exact (games.eitherSide s).resolve_left (by assumption)
  obtain ⟨ps,nd,len,sub⟩ := power l (List.nodup_cons.mp d).2
  have read (s) (m : s ∈ ps) (i) :
      s i ↔ ¬ (side s i ↔ side s a) := by
    have na : ¬ s a := fun e => (List.nodup_cons.mp d).1 (sub s m _ e)
    unfold side
    split <;> simp [na]
  have dist := injectiveList nd (fun s => H (side s)) (by
    intro s hs t ht e
    have same (i) (hi : i ∈ a :: l) : side s i ↔ side t i :=
      ⟨games.recover (good s) (good t) e i hi,
       games.recover (good t) (good s) e.symm i hi⟩
    funext i
    apply propext
    by_cases hi : i ∈ l
    · rw [read s hs i, read t ht i, same i (List.mem_cons_of_mem _ hi),
          same a List.mem_cons_self]
    exact ⟨fun h => (hi (sub _ hs i h)).elim,fun h => (hi (sub _ ht i h)).elim⟩)
  have c := count (ys := xs) dist (by
    intro w hw
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hw
    exact cover _)
  rwa [List.length_map,len] at c

def pair (i j x : A) := x = i ∨ x = j

/-- Ties in H on a pair are allowed. The choice depends on the predicate,
hence is unchanged when the two labels are interchanged. -/
theorem half {a : A} {l : List A} (nd : (a :: l).Nodup)
    (sub : ∀ s x, H s x → s x)
    (mono : ∀ s t : A → Prop, (∀ i, s i → t i) → ∀ x, H s x → H t x)
    (hit : ∀ x, x ∈ a :: l → ∀ y, y ∈ a :: l → x ≠ y → ∃ i, H (pair x y) i)
    {xs : List (A → Prop)} (cover : ∀ s, H s ∈ xs) : 2^l.length ≤ xs.length := by
  classical
  let pick (p : A → Prop) := if h : ∃ i, H p i then Classical.choose h else a
  have picked (p) (h : ∃ i, H p i) : H p (pick p) := by
    simp only [pick,dite_eq_left h]
    exact Classical.choose_spec h
  have flip (x y : A) : pair x y = pair y x := by
    funext i
    exact propext Or.comm
  apply Games.bound nd _ cover
  refine { wins := fun x y => x ≠ y ∧ H (pair x y) x ∧ pick (pair x y) = x
           sub := sub, play := ?_, asym := ?_, keep := ?_ }
  · intro x hx y hy ne
    have h := picked _ (hit x hx y hy ne)
    rcases sub _ _ h with e | e
    · exact .inl ⟨ne,by rw [e] at h; exact h,e⟩
    · right
      rw [flip y x]
      exact ⟨Ne.symm ne,by rw [e] at h; exact h,e⟩
  · rintro x y ⟨ne,_,e⟩ ⟨_,_,f⟩
    rw [flip y x] at f
    exact ne (e.symm.trans f)
  · rintro s x y sx sy ⟨_,h,_⟩
    exact mono _ _ (fun i hi => Or.elim hi (fun e => e.symm ▸ sx) (fun e => e.symm ▸ sy)) x h

end Independent.Spectrum.Tournament
