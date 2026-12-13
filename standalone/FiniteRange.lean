import Order

/-! Finite images in a poset. A list may contain spurious entries and duplicates. -/

namespace Independent.FiniteRange

universe u v
variable {D : Type u} {I : Type v}

def Occurs (f : I → D) (v : D) := ∃ i, f i = v
def Covers (xs : List D) (f : I → D) := ∀ i, f i ∈ xs
def AtMost (n : Nat) (f : I → D) := ∃ xs : List D, xs.length ≤ n ∧ Covers xs f

theorem Covers.mem {xs : List D} {f : I → D} (h : Covers xs f) {v : D}
    (hv : Occurs f v) : v ∈ xs := hv.elim fun i hi => hi ▸ h i

theorem count {xs ys : List D} (d : xs.Nodup) (h : ∀ a, a ∈ xs → a ∈ ys) :
    xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨ha,hd⟩ := List.nodup_cons.mp d
    have ays := h a (by simp)
    have ht : ∀ b, b ∈ xs → b ∈ ys.erase a := by
      intro b hb
      have ne : b ≠ a := fun e => ha (e ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (h b (by simp [hb]))
    have q := ih hd ht
    rw [List.length_erase_of_mem ays] at q
    have p : ys.length ≠ 0 := by
      intro e
      rw [List.length_eq_zero_iff.mp e] at ays
      contradiction
    simp only [List.length_cons]
    omega

variable [Pos D]
def Bounded (f : I → D) := ∃ z, ∀ i, f i ≤ z
structure Maximal (f : I → D) (z : D) : Prop where
  occ : Occurs f z
  top : ∀ {v}, Occurs f v → z ≤ v → v = z

private theorem climb (P : D → Prop) (xs : List D) {a : D} (ha : P a) :
    ∃ z, P z ∧ a ≤ z ∧ ∀ v, v ∈ xs → P v → z ≤ v → v = z := by
  induction xs generalizing a with
  | nil => exact ⟨a,ha,rr,by simp⟩
  | cons b xs ih =>
    by_cases h : P b ∧ a ≤ b
    · obtain ⟨z,hz,bz,q⟩ := ih h.1
      refine ⟨z,hz,tr h.2 bz,?_⟩
      intro v hv pv zv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Pos.anti bz zv
      · exact q v hv pv zv
    · obtain ⟨z,hz,az,q⟩ := ih ha
      refine ⟨z,hz,az,?_⟩
      intro v hv pv zv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact (h ⟨pv,tr az zv⟩).elim
      · exact q v hv pv zv

variable {xs : List D}
theorem above {f : I → D} (h : Covers xs f) {a} (ha : Occurs f a) :
    ∃ z, Maximal f z ∧ a ≤ z := by
  obtain ⟨z,hz,az,q⟩ := climb (Occurs f) xs ha
  exact ⟨z,⟨hz,fun hv => q _ (h.mem hv) hv⟩,az⟩

/-- A directed family with a finite image attains its supremum. -/
theorem attained {s : I → D} {x} (h : Covers xs s) (d : Dir s) (l : Lim s x) :
    Occurs s x := by
  obtain ⟨i⟩ := d.1
  obtain ⟨z,m,_⟩ := above h (show Occurs s (s i) from ⟨i,rfl⟩)
  obtain ⟨j,rfl⟩ := m.occ
  refine ⟨j,Pos.anti (l.up j) (l.least _ fun k => ?_)⟩
  obtain ⟨r,jr,kr⟩ := d.2 j k
  rwa [m.top ⟨r,rfl⟩ jr] at kr

variable {f : D → D}
/-- Only the order on actual outputs matters for postcomposition. -/
theorem post (c : Cont f) (h : Covers xs f) (g : D → D)
    (m : ∀ v w, Occurs f v → Occurs f w → v ≤ w → g v ≤ g w) :
    Cont (fun x => g (f x)) := by
  refine ⟨fun x y xy => m _ _ ⟨x,rfl⟩ ⟨y,rfl⟩ (c.mono xy),?_⟩
  intro ι s x d l y hy
  obtain ⟨i,hi⟩ := attained (xs := xs) (fun j => h (s j)) (c.map d) (c.lim d l)
  change f (s i) = f x at hi
  change g (f x) ≤ y
  rw [← hi]
  exact hy i

def Other (f : D → D) (a v : D) := ∃ b, Maximal f b ∧ b ≠ a ∧ v ≤ b

theorem Other.down {a v w} (h : Other f a w) (e : v ≤ w) : Other f a v := by
  obtain ⟨b,m,n,k⟩ := h
  exact ⟨b,m,n,tr e k⟩

theorem Other.notMax {a v} (h : Other f a v) (m : Maximal f a) (k : v ≤ a) :
    ¬ Maximal f v := by
  obtain ⟨b,p,n,l⟩ := h
  exact fun q => n ((q.top p.occ l).trans (q.top m.occ k).symm)

structure Cut (f : D → D) (a b : D) : Prop where
  left : Maximal f a
  right : Maximal f b
  ne : b ≠ a
  overlap : ∀ v, Occurs f v → v ≤ a → Other f a v → v ≤ b

theorem cut (c : Cont f) (h : Covers xs f) (size : xs.length ≤ 6)
    (bot : D) (least : ∀ v, bot ≤ v) (unb : ¬ Bounded f) :
    ∃ a b, Cut f a b := by
  apply Classical.byContradiction
  intro no
  have fail : ∀ a b, Maximal f a → Maximal f b → b ≠ a →
      ∃ v, Occurs f v ∧ v ≤ a ∧ Other f a v ∧ ¬ v ≤ b := by
    intro a b ma mb n
    apply Classical.byContradiction
    intro bad
    refine no ⟨a,b,ma,mb,n,fun v hv va shared => ?_⟩
    exact Classical.byContradiction fun e => bad ⟨v,hv,va,shared,e⟩
  have lo : ∀ {v}, Occurs f v → f bot ≤ v := by
    rintro _ ⟨x,rfl⟩
    exact c.mono (least x)
  have ho : Occurs f (f bot) := ⟨bot,rfl⟩
  obtain ⟨a,ma,_⟩ := above h ho
  obtain ⟨x,hx⟩ := Classical.not_forall.mp (show ¬ ∀ x, f x ≤ a from fun q => unb ⟨a,q⟩)
  obtain ⟨b,mb,xb⟩ := above h (show Occurs f (f x) from ⟨x,rfl⟩)
  have ba : b ≠ a := fun e => hx (e ▸ xb)
  obtain ⟨d,od,da,sd,db⟩ := fail a b ma mb ba
  have nd := sd.notMax ma da
  obtain ⟨z,mz,za,dz⟩ := sd
  have zb : z ≠ b := fun e => db (e ▸ dz)
  obtain ⟨e,oe,ea,se,ez⟩ := fail a z ma mz za
  obtain ⟨g,og,gb,sg,ga⟩ := fail b a mb ma ba.symm
  have ne := se.notMax ma ea
  have ng := sg.notMax mb gb
  have nl : ¬ Maximal f (f bot) := fun m =>
    ba ((m.top mb.occ (lo mb.occ)).trans (m.top ma.occ (lo ma.occ)).symm)
  have diff : ∀ {v w}, Maximal f v → ¬ Maximal f w → v ≠ w :=
    fun mv nw j => nw (j ▸ mv)
  have ld : f bot ≠ d := fun j => db (j ▸ lo mb.occ)
  have le : f bot ≠ e := fun j => ez (j ▸ lo mz.occ)
  have lg : f bot ≠ g := fun j => ga (j ▸ lo ma.occ)
  have de : d ≠ e := fun j => ez (j ▸ dz)
  have dg : d ≠ g := fun j => ga (j ▸ da)
  have eg : e ≠ g := fun j => ga (j ▸ ea)
  have distinct : [f bot,a,b,z,d,e,g].Nodup := by
    simp [ld,le,lg,de,dg,eg,ba.symm,za.symm,zb.symm,
      (diff ma nl).symm,(diff mb nl).symm,(diff mz nl).symm,
      diff ma nd,diff ma ne,diff ma ng,diff mb nd,diff mb ne,diff mb ng,
      diff mz nd,diff mz ne,diff mz ng]
  have sev : 7 ≤ xs.length := by
    apply count (ys := xs) distinct
    intro v hv
    apply h.mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ho
    · exact ma.occ
    · exact mb.occ
    · exact mz.occ
    · exact od
    · exact oe
    · exact og
  omega

end Independent.FiniteRange
