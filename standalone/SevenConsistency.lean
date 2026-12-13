import SevenExample

/-! If each three triples have a common related upper triple, either
all entries have a single upper bound, or three members force a specific
exceptional triple. Two pair bounds force every remaining coordinate. -/
namespace Independent.Seven.Ground

variable {I : Type}

private theorem onlyTwo {i j : Label} {x : E} (ne : i ≠ j)
    (p : atom i ≤ x) (q : atom j ≤ x) (k) (u : atom k ≤ x) : k = i ∨ k = j := by
  obtain ⟨s,t,h⟩ := support x
  have hp := h _ p
  have hq := h _ q
  have hu := h _ u
  grind

private theorem pairLabels {i j k} (h : atom k ≤ pair i j) : k = i ∨ k = j := by
  by_cases e : i = j
  · subst j
    have v : pair i i = atom i := by cases i <;> rfl
    rw [v] at h
    exact .inl (atom_inj ((below_atom h).resolve_left (atom_ne_zero _)))
  exact onlyTwo e (atom_le_pair i j) (atom_le_pair_right i j) k h

private theorem cover (P : Label → Prop)
    (h : ∀ i, P i → ∀ j, P j → ∀ k, P k → Triple (atom i) (atom j) (atom k)) :
    ∃ x, ∀ i, P i ↔ atom i ≤ x := by
  by_cases a₁ : ∃ i, P i
  · obtain ⟨i,u⟩ := a₁
    by_cases a₂ : ∃ j, P j ∧ i ≠ j
    · obtain ⟨j,v,ne⟩ := a₂
      refine ⟨pair i j,fun k => ⟨fun w => ?_,fun t => ?_⟩⟩
      case refine_2 =>
        rcases pairLabels t with rfl|rfl <;> assumption
      obtain ⟨x,p,q,r⟩ := h i u j v k w
      rcases onlyTwo ne p q _ r with rfl|rfl
      · exact atom_le_pair _ _
      · exact atom_le_pair_right _ _
    refine ⟨atom i,fun k => ⟨fun w => ?_,fun t => ?_⟩⟩
    case refine_2 =>
      have eq := atom_inj ((below_atom t).resolve_left (atom_ne_zero k))
      rwa [eq]
    have eq : i = k := Classical.byContradiction fun n => a₂ ⟨k,w,n⟩
    rw [eq]; exact rr
  exact ⟨zero,fun i => ⟨fun u => (a₁ ⟨i,u⟩).elim,fun t =>
    (atom_ne_zero i (Pos.anti t (least _))).elim⟩⟩

theorem bc : WitnessCube.BC E := by
  rintro P ⟨z,hz⟩
  let L i := ∃ x, P x ∧ atom i ≤ x
  have inc {i} (u : L i) : atom i ≤ z := by
    obtain ⟨x,h,g⟩ := u
    exact tr g (hz _ h)
  obtain ⟨w,t⟩ := cover L (fun _ s _ v _ r => ⟨z,inc s,inc v,inc r⟩)
  refine ⟨w,fun x h => byAtoms (fun i u => (t i).mp ⟨x,h,u⟩),fun x u => byAtoms ?_⟩
  intro i a₁
  obtain ⟨y,p,q⟩ := (t i).mpr a₁
  exact tr q (u y p)

private def Box (a₁ b₁ c₁ : I → E) (i k l : I) :=
  ∃ w, Within (a₁ i) (a₁ k) (a₁ l) w ∧ Within (b₁ i) (b₁ k) (b₁ l) w ∧
    Within (c₁ i) (c₁ k) (c₁ l) w

private theorem allBound {a₁ b₁ c₁ : I → E} (h : ∀ i k l, Box a₁ b₁ c₁ i k l) :
    ∃ w, (∀ i, a₁ i ≤ w) ∧ (∀ i, b₁ i ≤ w) ∧ (∀ i, c₁ i ≤ w) := by
  let P s := ∃ i, atom s ≤ a₁ i ∨ atom s ≤ b₁ i ∨ atom s ≤ c₁ i
  have aux {t x y z w} (u : atom t ≤ x ∨ atom t ≤ y ∨ atom t ≤ z)
      (p : x ≤ w) (q : y ≤ w) (r : z ≤ w) : atom t ≤ w :=
    u.elim (fun v => tr v p) (fun v => v.elim (fun k => tr k q) (fun k => tr k r))
  obtain ⟨w,u⟩ := cover P (by
    rintro s ⟨i,p⟩ t ⟨k,q⟩ v ⟨l,r⟩
    obtain ⟨w,⟨a₁',a₂,a₃⟩,⟨b₁',b₂,b₃⟩,⟨c₁',c₂,c₃⟩⟩ := h i k l
    exact ⟨w,aux p a₁' b₁' c₁',aux q a₂ b₂ c₂,aux r a₃ b₃ c₃⟩)
  exact ⟨w,fun i => byAtoms (fun s v => (u s).mp ⟨i,.inl v⟩),
    fun i => byAtoms (fun s v => (u s).mp ⟨i,.inr (.inl v)⟩),
    fun i => byAtoms (fun s v => (u s).mp ⟨i,.inr (.inr v)⟩)⟩

private def Single (x : E) := ∃ i, x = atom i

private theorem singles {j x y z} (h : groundTests.rel j x y z) (no : ¬ Triple x y z) :
    Single x ∧ Single y ∧ Single z := by
  rcases h with v|⟨_,_,p⟩
  · exact (no v).elim
  rcases p with t|t|t|t|t|t <;> rcases t with ⟨rfl,rfl,rfl⟩ <;>
    exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,⟨_,rfl⟩⟩

private theorem hit {x : E} (s : Single x) {a₁ : I → E} {i k l}
    (h : Within (a₁ i) (a₁ k) (a₁ l) x) (n : ¬ Within (a₁ i) (a₁ k) (a₁ l) zero) :
    ∃ t, a₁ t = x := by
  obtain ⟨p,rfl⟩ := s
  apply Classical.byContradiction
  intro no
  have v (t) (u : a₁ t ≤ atom p) : a₁ t ≤ zero :=
    (below_atom u).elim (fun m => by rw [m]; exact rr) (fun m => (no ⟨t,m⟩).elim)
  exact n ⟨v _ h.1,v _ h.2.1,v _ h.2.2⟩

private def Both (p q : I → E) :=
  ∀ i k l, ∃ w, Within (p i) (p k) (p l) w ∧ Within (q i) (q k) (q l) w

private theorem rev {p q : I → E} (h : Both p q) : Both q p := by
  intro i k l
  obtain ⟨w,x,y⟩ := h i k l
  exact ⟨w,y,x⟩

private theorem force {p q r : I → E} {x y z : E}
    (hx : Single x) (hy : Single y) (hz : Single z)
    (no : ¬ Triple x y z) (pq : Both p q) (pr : Both p r)
    {i j k} (u : p i = x) (v : q j = y) (w : r k = z) (t) : p t ≤ x := by
  obtain ⟨s,rfl⟩ := hx
  obtain ⟨l,rfl⟩ := hy
  obtain ⟨m,rfl⟩ := hz
  have ne : s ≠ l := by
    rintro rfl
    exact no ⟨pair s m,atom_le_pair _ _,atom_le_pair _ _,atom_le_pair_right _ _⟩
  have ne' : s ≠ m := by
    rintro rfl
    exact no ⟨pair s l,atom_le_pair _ _,atom_le_pair_right _ _,atom_le_pair _ _⟩
  have dif : l ≠ m := by
    rintro rfl
    exact no ⟨pair s l,atom_le_pair _ _,atom_le_pair_right _ _,atom_le_pair_right _ _⟩
  obtain ⟨b₁,⟨pi,_,pt⟩,⟨_,qj,_⟩⟩ := pq i j t
  obtain ⟨b₂,⟨pi',_,pt'⟩,⟨_,rk,_⟩⟩ := pr i k t
  rw [u] at pi pi'
  rw [v] at qj
  rw [w] at rk
  apply byAtoms
  intro o g
  have eq := onlyTwo ne pi qj o (tr g pt)
  have eq' := onlyTwo ne' pi' rk o (tr g pt')
  have ok : o = s := by grind
  rw [ok]; exact rr

theorem strong : Strong groundTests := by
  intro j J x y z h
  by_cases full : ∀ i k l, Box x y z i k l
  · obtain ⟨w,p,q,r⟩ := allBound full
    exact ⟨w,w,w,groundTests.bounded j ⟨w,rr,rr,rr⟩,p,q,r⟩
  obtain ⟨i,hi⟩ := Classical.not_forall.mp full
  obtain ⟨k,hk⟩ := Classical.not_forall.mp hi
  obtain ⟨l,miss⟩ := Classical.not_forall.mp hk
  obtain ⟨p,q,r,e,xp,yq,zr⟩ := h i k l
  have push {w u v t : E} (a₁ : Within u v t w) {s} (b₁ : w ≤ s) : Within u v t s :=
    ⟨tr a₁.1 b₁,tr a₁.2.1 b₁,tr a₁.2.2 b₁⟩
  have no : ¬ Triple p q r := by
    rintro ⟨s,u,v,t⟩; exact miss ⟨s,push xp u,push yq v,push zr t⟩
  obtain ⟨sp,sq,sr⟩ := singles e no
  obtain ⟨⟨w,u,v⟩,⟨w',u',v'⟩,⟨w'',u'',v''⟩⟩ := groundTests.pairs e
  obtain ⟨i₁,h₁⟩ := hit sp xp (fun n => miss ⟨w'',push n (least _),push yq u'',push zr v''⟩)
  obtain ⟨i₂,h₂⟩ := hit sq yq (fun n => miss ⟨w',push xp u',push n (least _),push zr v'⟩)
  obtain ⟨i₃,h₃⟩ := hit sr zr (fun n => miss ⟨w,push xp u,push yq v,push n (least _)⟩)
  have xy : Both x y := by
    intro s t o
    obtain ⟨_,_,_,m,hx,hy,_⟩ := h s t o
    obtain ⟨d₁,l₁,r₁⟩ := (groundTests.pairs m).1
    exact ⟨d₁,push hx l₁,push hy r₁⟩
  have xz : Both x z := by
    intro s t o
    obtain ⟨_,_,_,m,hx,_,hz⟩ := h s t o
    obtain ⟨d₁,l₁,r₁⟩ := (groundTests.pairs m).2.1
    exact ⟨d₁,push hx l₁,push hz r₁⟩
  have yz : Both y z := by
    intro s t o
    obtain ⟨_,_,_,m,_,hy,hz⟩ := h s t o
    obtain ⟨d₁,l₁,r₁⟩ := (groundTests.pairs m).2.2
    exact ⟨d₁,push hy l₁,push hz r₁⟩
  have no' : ¬ Triple q p r := by rintro ⟨s,g,m,n⟩; exact no ⟨s,m,g,n⟩
  have no'' : ¬ Triple r p q := by rintro ⟨s,g,m,n⟩; exact no ⟨s,m,n,g⟩
  exact ⟨p,q,r,e,force sp sq sr no xy xz h₁ h₂ h₃,
    force sq sp sr no' (rev xy) yz h₂ h₁ h₃,
    force sr sp sq no'' (rev xz) (rev yz) h₃ h₁ h₂⟩

end Independent.Seven.Ground
