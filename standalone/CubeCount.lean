import FiniteRange

namespace Independent.WitnessCube

universe u
variable {A : Type u}

structure Cube (t : List A) where
  has : A → Prop
  sub : ∀ i, has i → i ∈ t
  miss : ∃ i, i ∈ t ∧ ¬ has i

theorem Cube.ext {t : List A} {p q : Cube t}
    (h : ∀ i, p.has i ↔ q.has i) : p = q := by
  cases p with
  | mk ph ps pm =>
    cases q with
    | mk qh qs qm =>
      have e : ph = qh := funext (fun i => propext (h i))
      cases e
      rfl

instance {t : List A} : Pos (Cube t) where
  le p q := ∀ i, p.has i → q.has i
  refl _ _ h := h
  trans h k i hp := k i (h i hp)
  anti h k := Cube.ext (fun i => ⟨h i, k i⟩)

/- A support predicate without the properness (missing-point) condition. -/
private structure Partial (t : List A) where
  has : A → Prop
  sub : ∀ i, has i → i ∈ t

private theorem Partial.ext {t : List A} {p q : Partial t}
    (h : ∀ i, p.has i ↔ q.has i) : p = q := by
  cases p with
  | mk ph ps =>
    cases q with
    | mk qh qs =>
      have e : ph = qh := funext (fun i => propext (h i))
      cases e
      rfl

private def Partial.absent {a : A} {t : List A} (_ha : a ∉ t)
    (p : Partial t) : Partial (a :: t) :=
  { has := p.has
    sub := by
      intro i hi
      exact List.mem_cons_of_mem a (p.sub i hi) }

private def Partial.present {a : A} {t : List A} (ha : a ∉ t)
    (p : Partial t) : Partial (a :: t) :=
  { has := fun i => i = a ∨ p.has i
    sub := by
      intro i hi
      rcases hi with rfl | hi
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (p.sub i hi) }

private def Cube.absent {a : A} {t : List A} (ha : a ∉ t)
    (p : Partial t) : Cube (a :: t) :=
  { has := p.has
    sub := by
      intro i hi
      exact List.mem_cons_of_mem a (p.sub i hi)
    miss := ⟨a, List.mem_cons_self, fun h => ha (p.sub a h)⟩ }

private def Cube.present {a : A} {t : List A} (ha : a ∉ t)
    (p : Cube t) : Cube (a :: t) :=
  { has := fun i => i = a ∨ p.has i
    sub := by
      intro i hi
      rcases hi with rfl | hi
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (p.sub i hi)
    miss := by
      obtain ⟨i, hi, hni⟩ := p.miss
      refine ⟨i, List.mem_cons_of_mem a hi, ?_⟩
      intro h
      exact hni (h.resolve_left (fun e => ha (e ▸ hi))) }

private def all : (t : List A) → t.Nodup → List (Partial t)
  | [], _ => [{ has := fun _ => False, sub := by simp }]
  | a :: t, d =>
      let ha : a ∉ t := (List.nodup_cons.mp d).1
      let dt : t.Nodup := (List.nodup_cons.mp d).2
      (all t dt).map (Partial.absent ha) ++
        (all t dt).map (Partial.present ha)

private def proper : (t : List A) → t.Nodup → List (Cube t)
  | [], _ => []
  | a :: t, d =>
      let ha : a ∉ t := (List.nodup_cons.mp d).1
      let dt : t.Nodup := (List.nodup_cons.mp d).2
      (all t dt).map (Cube.absent ha) ++
        (proper t dt).map (Cube.present ha)

private theorem absent_not_has {a : A} {t : List A} (ha : a ∉ t)
    (p : Partial t) : ¬ (Partial.absent ha p).has a := by
  intro h
  exact ha (p.sub a h)

private theorem present_has {a : A} {t : List A} (ha : a ∉ t)
    (p : Partial t) : (Partial.present ha p).has a := by
  exact Or.inl rfl

private theorem cube_absent_not_has {a : A} {t : List A} (ha : a ∉ t)
    (p : Partial t) : ¬ (Cube.absent ha p).has a := by
  intro h
  exact ha (p.sub a h)

private theorem cube_present_has {a : A} {t : List A} (ha : a ∉ t)
    (p : Cube t) : (Cube.present ha p).has a := by
  exact Or.inl rfl

private theorem absent_inj {a : A} {t : List A} (ha : a ∉ t)
    {p q : Partial t} (h : Partial.absent ha p = Partial.absent ha q) : p = q := by
  apply Partial.ext
  intro i
  have e := congrArg (fun r : Partial (a :: t) => r.has i) h
  have e' : p.has i = q.has i := by simpa [Partial.absent] using e
  exact ⟨fun hp => e' ▸ hp, fun hq => e'.symm ▸ hq⟩

private theorem present_inj {a : A} {t : List A} (ha : a ∉ t)
    {p q : Partial t} (h : Partial.present ha p = Partial.present ha q) : p = q := by
  apply Partial.ext
  intro i
  by_cases hia : i = a
  · constructor
    · intro hi
      exact (ha (hia ▸ p.sub i hi)).elim
    · intro hi
      exact (ha (hia ▸ q.sub i hi)).elim
  · have e := congrArg (fun r : Partial (a :: t) => r.has i) h
    constructor
    · intro hp
      have hp' : (Partial.present ha p).has i := Or.inr hp
      rw [e] at hp'
      exact hp'.resolve_left hia
    · intro hq
      have hq' : (Partial.present ha q).has i := Or.inr hq
      rw [← e] at hq'
      exact hq'.resolve_left hia

private theorem cube_absent_inj {a : A} {t : List A} (ha : a ∉ t)
    {p q : Partial t} (h : Cube.absent ha p = Cube.absent ha q) : p = q := by
  apply Partial.ext
  intro i
  have e := congrArg (fun r : Cube (a :: t) => r.has i) h
  have e' : p.has i = q.has i := by simpa [Cube.absent] using e
  exact ⟨fun hp => e' ▸ hp, fun hq => e'.symm ▸ hq⟩

private theorem cube_present_inj {a : A} {t : List A} (ha : a ∉ t)
    {p q : Cube t} (h : Cube.present ha p = Cube.present ha q) : p = q := by
  apply Cube.ext
  intro i
  by_cases hia : i = a
  · constructor
    · intro hi
      exact (ha (hia ▸ p.sub i hi)).elim
    · intro hi
      exact (ha (hia ▸ q.sub i hi)).elim
  · have e := congrArg (fun r : Cube (a :: t) => r.has i) h
    constructor
    · intro hp
      have hp' : (Cube.present ha p).has i := Or.inr hp
      rw [e] at hp'
      exact hp'.resolve_left hia
    · intro hq
      have hq' : (Cube.present ha q).has i := Or.inr hq
      rw [← e] at hq'
      exact hq'.resolve_left hia

private theorem nodup_map {X Y : Type u} {f : X → Y} {xs : List X}
    (hn : xs.Nodup) (hf : ∀ ⦃x y⦄, f x = f y → x = y) : (xs.map f).Nodup := by
  change List.Pairwise (fun x y : Y => x ≠ y) (xs.map f)
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun hxy e => hxy (hf e)) hn

private theorem all_length : ∀ {t : List A} (d : t.Nodup),
    (all t d).length = 2 ^ t.length
  | [], _ => by simp [all]
  | a :: t, d => by
      obtain ⟨ha, dt⟩ := List.nodup_cons.mp d
      simp [all, all_length dt, Nat.pow_succ, Nat.mul_comm] <;> omega

private theorem all_nodup : ∀ {t : List A} (d : t.Nodup), (all t d).Nodup
  | [], _ => by simp [all]
  | a :: t, d => by
      obtain ⟨ha, dt⟩ := List.nodup_cons.mp d
      apply (List.nodup_append).2
      refine ⟨nodup_map (all_nodup dt) (fun {_ _} h => absent_inj ha h),
        nodup_map (all_nodup dt) (fun {_ _} h => present_inj ha h), ?_⟩
      intro x hx y hy e
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
      have hpa : (Partial.absent ha p).has a := by
        rw [e]
        exact present_has ha q
      exact (absent_not_has ha p) hpa

private theorem proper_length : ∀ {t : List A} (d : t.Nodup),
    (proper t d).length = 2 ^ t.length - 1
  | [], _ => by simp [proper]
  | a :: t, d => by
      obtain ⟨ha, dt⟩ := List.nodup_cons.mp d
      simp [proper, all_length dt, proper_length dt, Nat.pow_succ, Nat.mul_comm] <;> omega

private theorem proper_nodup : ∀ {t : List A} (d : t.Nodup), (proper t d).Nodup
  | [], _ => by simp [proper]
  | a :: t, d => by
      obtain ⟨ha, dt⟩ := List.nodup_cons.mp d
      apply (List.nodup_append).2
      refine ⟨nodup_map (all_nodup dt) (fun {_ _} h => cube_absent_inj ha h),
        nodup_map (proper_nodup dt) (fun {_ _} h => cube_present_inj ha h), ?_⟩
      intro x hx y hy e
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
      have hpa : (Cube.absent ha p).has a := by
        rw [e]
        exact cube_present_has ha q
      exact (cube_absent_not_has ha p) hpa

private theorem all_mem : ∀ {t : List A} (d : t.Nodup) (x : Partial t),
    x ∈ all t d
  | [], _, x => by
      have ex : x = { has := fun _ => False, sub := by simp } := by
        apply Partial.ext
        intro i
        constructor
        · intro hi
          exact (by simpa using x.sub i hi)
        · intro hi
          exact hi.elim
      rw [ex]
      simp [all]
  | a :: t, d, x => by
      obtain ⟨ha, dt⟩ := List.nodup_cons.mp d
      let q : Partial t :=
        { has := fun i => i ≠ a ∧ x.has i
          sub := by
            intro i hi
            have hm := x.sub i hi.2
            rcases List.mem_cons.mp hm with h | hm
            · exact (hi.1 h).elim
            · exact hm }
      have hq : q ∈ all t dt := all_mem dt q
      by_cases hxa : x.has a
      · have he : Partial.present ha q = x := by
          apply Partial.ext
          intro i
          constructor
          · intro hi
            rcases hi with h | hi
            · simpa [h] using hxa
            · exact hi.2
          · intro hi
            by_cases hia : i = a
            · exact Or.inl hia
            · exact Or.inr ⟨hia, hi⟩
        apply List.mem_append.mpr
        exact Or.inr (List.mem_map.mpr ⟨q, hq, he⟩)
      · have he : Partial.absent ha q = x := by
          apply Partial.ext
          intro i
          constructor
          · intro hi
            exact hi.2
          · intro hi
            exact ⟨fun hia => hxa (hia ▸ hi), hi⟩
        apply List.mem_append.mpr
        exact Or.inl (List.mem_map.mpr ⟨q, hq, he⟩)

private theorem proper_mem : ∀ {t : List A} (d : t.Nodup) (x : Cube t),
    x ∈ proper t d
  | [], _, x => by
      obtain ⟨i, hi, hni⟩ := x.miss
      simp at hi
  | a :: t, d, x => by
      obtain ⟨ha, dt⟩ := List.nodup_cons.mp d
      by_cases hxa : x.has a
      · let q : Cube t :=
          { has := fun i => i ≠ a ∧ x.has i
            sub := by
              intro i hi
              have hm := x.sub i hi.2
              rcases List.mem_cons.mp hm with h | hm
              · exact (hi.1 h).elim
              · exact hm
            miss := by
              obtain ⟨i, hi, hni⟩ := x.miss
              have hia : i ≠ a := by
                intro e
                exact hni (e ▸ hxa)
              have hit : i ∈ t := by
                rcases List.mem_cons.mp hi with h | hi
                · exact (hia h).elim
                · exact hi
              refine ⟨i, hit, ?_⟩
              intro hq
              exact hni hq.2 }
        have hq : q ∈ proper t dt := proper_mem dt q
        have he : Cube.present ha q = x := by
          apply Cube.ext
          intro i
          constructor
          · intro hi
            rcases hi with h | hi
            · simpa [h] using hxa
            · exact hi.2
          · intro hi
            by_cases hia : i = a
            · exact Or.inl hia
            · exact Or.inr ⟨hia, hi⟩
        apply List.mem_append.mpr
        exact Or.inr (List.mem_map.mpr ⟨q, hq, he⟩)
      · let q : Partial t :=
          { has := fun i => i ≠ a ∧ x.has i
            sub := by
              intro i hi
              have hm := x.sub i hi.2
              rcases List.mem_cons.mp hm with h | hm
              · exact (hi.1 h).elim
              · exact hm }
        have hq : q ∈ all t dt := all_mem dt q
        have he : Cube.absent ha q = x := by
          apply Cube.ext
          intro i
          constructor
          · intro hi
            exact hi.2
          · intro hi
            exact ⟨fun hia => hxa (hia ▸ hi), hi⟩
        apply List.mem_append.mpr
        exact Or.inl (List.mem_map.mpr ⟨q, hq, he⟩)

theorem enumerate {t : List A} (d : t.Nodup) :
    ∃ l : List (Cube t), l.Nodup ∧ l.length = 2 ^ t.length - 1 ∧
      ∀ x, x ∈ l := by
  exact ⟨proper t d, proper_nodup d, proper_length d, fun x => proper_mem d x⟩

end Independent.WitnessCube
