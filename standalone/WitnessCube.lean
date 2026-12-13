import StepCodes
import CubeSplit

/-! Two retractions onto the same finite order give a missing continuous
self-map. Their embeddings generally have different images. -/
namespace Independent.WitnessCube
open FiniteRange
universe u
variable {A D : Type u} [Pos D] {t : List A}

structure Copy (D : Type u) [Pos D] {A : Type u} (t : List A) where
  project : D → Cube t
  embed : Cube t → D
  down : Preserves project
  up : Preserves embed
  split (q : Cube t) : project (embed q) = q

noncomputable def Face.copy {v : A → D} {ys : List A} (a : Face v ys t) (bc : BC D) :
    Copy D t := ⟨a.project,a.embed bc,a.projectCont,a.embedCont bc,a.split bc⟩

def Exactly (n : Nat) (g : D → D) :=
  AtMost n g ∧ ∀ k, AtMost k g → n ≤ k

def transfer (a b : Copy D t) (x : D) := b.embed (a.project x)

theorem transferCont (a b : Copy D t) : Cont (transfer a b) := compose (p := a.project) (e := b.embed) a.down b.up

theorem transferSize (d : t.Nodup) (a b : Copy D t) :
    Exactly (2 ^ t.length - 1) (transfer a b) := by
  obtain ⟨l,distinct,size,all⟩ := enumerate d
  constructor
  · refine ⟨l.map b.embed,by simp only [List.length_map,size,Nat.le_refl],fun x => ?_⟩
    exact List.mem_map.mpr ⟨_,all (a.project x),rfl⟩
  rintro k ⟨xs,h,cover⟩
  have sub : ∀ q, q ∈ l → q ∈ xs.map b.project := by
    intro q _
    apply List.mem_map.mpr
    refine ⟨_,cover (a.embed q),?_⟩
    rw [transfer,a.split,b.split]
  have le := count distinct sub
  rw [size,List.length_map] at le
  exact Nat.le_trans le h

variable [Action D] {s : Scott D} {f : D → D}

def MissingCube (D : Type u) [Pos D] [Action D] (r : Nat) :=
  ∃ (A : Type u) (t : List A) (a b : Copy D t),
    t.Nodup ∧ t.length = r ∧ Cont (transfer a b) ∧
    Exactly (2 ^ r - 1) (transfer a b) ∧ ¬ Code (transfer a b)

theorem triggers (M : Core D) (r : Reflects D) (c : Cont f) (ys : List (Step s f))
    (unb : ¬ ListBound Step.point ys) : ¬ ListBound Step.k ys := by
  rintro ⟨p,h⟩
  apply unb
  refine ⟨M.K ⬝ f p,fun i hi => (i.le r).mpr ?_⟩
  rw [M.k]
  exact tr i.below (c.mono (h i hi))

theorem fromList (M : Core D) (r : Reflects D) (c : Cont f) (xs : List (Step s f))
    (h : ¬ ListBound Step.point xs) :
    ∃ n, 2 ≤ n ∧ n ≤ xs.length ∧ MissingCube D n := by
  obtain ⟨ys,_,ly,ob⟩ := minimize s.bot Step.point xs h
  obtain ⟨t,sub,lt,ot⟩ := minimize s.bot Step.k ys (triggers M r c ys ob.no)
  have ne := List.length_pos_iff_exists_mem.mp (Nat.lt_of_lt_of_le (by decide : 0 < 2) ot.two)
  let left : Face Step.k t t :=
    ⟨ot,fun _ h => h,ne,ot.unique,fun i _ => i.input⟩
  let right : Face Step.point ys t :=
    ⟨ob,sub,ne,ot.unique,fun i _ => i.compact r⟩
  let a := left.copy s.bc
  let b := right.copy s.bc
  refine ⟨t.length,ot.two,Nat.le_trans lt ly,Step s f,t,a,b,ot.unique,rfl,
    transferCont a b,transferSize ot.unique a b,?_⟩
  rintro ⟨p,hp⟩
  apply ob.no
  refine ⟨M.S ⬝ p ⬝ M.ident,fun i hi => (i.le r).mpr ?_⟩
  rw [M.s,M.ident_app,hp,transfer]
  have selected : i.point ≤ b.embed (a.project i.k) := by
    apply right.inc s.bc _ i hi
    by_cases m : i ∈ t
    · exact .inr ⟨m,rr,fun j hj n => (n hj).elim⟩
    · exact .inl m
  exact (i.le r).mp selected

/-- Any omitted continuous self-map forces some finite split-cube omission.
There is no claim of minimality for its range. -/
theorem finiteWitness [Complete D] (s : Scott D) (M : Core D) (r : Reflects D)
    (two : SmallMaps 2 D) (c : Cont f) (no : ¬ Code f) :
    ∃ n, 2 ≤ n ∧ MissingCube D n := by
  have u : ¬ Bounded (Step.point (s := s) (f := f)) :=
    fun h => no (ofUpper M r two c h)
  obtain ⟨xs,h⟩ := finiteObstruction s.bc _ u
  obtain ⟨n,hn,_,w⟩ := fromList M r c xs h
  exact ⟨n,hn,w⟩

end Independent.WitnessCube
