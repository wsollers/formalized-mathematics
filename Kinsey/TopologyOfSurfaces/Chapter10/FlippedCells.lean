import Kinsey.TopologyOfSurfaces.Chapter04.FoldedCells
import Kinsey.TopologyOfSurfaces.Chapter10.FlippedCube

/-! The cyclically flipped cube is a three-pseudomanifold. Cut the cube into eight small cubes by
its three middle squares; every square of the assembled space then lies on exactly two of them. -/

namespace Kinsey.TopologyOfSurfaces.Chapter10.SmallCubes
open Set Metric Function Topology Chapter04

/-! ### Names of the cells -/

/-- On an edge of the cube: `0`, `2`, `4` name the points `0`, `1/2`, `1`; `1`, `3` the gaps. -/
abbrev Tag := Fin 5
abbrev Name := Tag × Tag × Tag

def size : Tag → ℕ := ![0,1,0,1,0]
def sub : Tag → Tag → Bool
  | 0,1 | 2,1 | 2,3 | 4,3 => true
  | _,_ => false
def total (i : Name) : ℕ := size i.1+(size i.2.1+size i.2.2)
def under (i j : Name) : Bool :=
  (i.1 = j.1 || sub i.1 j.1) && (i.2.1 = j.2.1 || sub i.2.1 j.2.1) &&
    (i.2.2 = j.2.2 || sub i.2.2 j.2.2)

def stepX (i : Name) : Name := if i.1 = 4 then (0,i.2.1.rev,i.2.2) else i
def stepY (i : Name) : Name := if i.2.1 = 4 then (i.1,0,i.2.2.rev) else i
def stepZ (i : Name) : Name := if i.2.2 = 4 then (i.1.rev,i.2.1,0) else i
def step (i : Name) : Name :=
  if i.1 = 4 then stepX i else if i.2.1 = 4 then stepY i else stepZ i

/-- The chosen name of a cell after assembly. The four corners at the vertex would chase each
other, so they are named separately. -/
def rep (i : Name) : Name :=
  if i = (4,4,4) ∨ i = (0,0,4) ∨ i = (4,0,0) ∨ i = (0,4,0) then (4,4,4) else step (step (step i))

def side (i j : Name) : Bool := decide (∃ a : Name, a ≠ j ∧ under a j = true ∧ rep a = i)

def solids : List Name := [(1,1,1),(1,1,3),(1,3,1),(1,3,3),(3,1,1),(3,1,3),(3,3,1),(3,3,3)]

lemma rep_rep : ∀ i, rep (rep i) = rep i := by decide +kernel
lemma rep_total : ∀ i, total (rep i) = total i := by decide +kernel
lemma rep_x : ∀ b c : Tag, rep (4,b,c) = rep (0,b.rev,c) := by decide +kernel
lemma rep_y : ∀ a c : Tag, rep (a,4,c) = rep (a,0,c.rev) := by decide +kernel
lemma rep_z : ∀ a b : Tag, rep (a,b,4) = rep (a.rev,b,0) := by decide +kernel
lemma solid_iff : ∀ i, (rep i = i ∧ total i = 3) ↔ i ∈ solids := by decide +kernel
lemma total_le : ∀ i, total i ≤ 3 := by decide +kernel
lemma some_solid : ∀ i, rep i = i → ∃ j ∈ solids, i = j ∨ side i j = true := by decide +kernel
def onlyTwo (i a b : Name) : Bool := solids.all fun j => side i j == (decide (j = a) || decide (j = b))
lemma two_listed : ∀ i, rep i = i → total i = 2 →
    ∃ a ∈ solids, ∃ b ∈ solids, a ≠ b ∧ onlyTwo i a b = true := by decide +kernel
lemma two_solids (i) (h : rep i = i) (k : total i = 2) :
    ∃ a ∈ solids, ∃ b ∈ solids, a ≠ b ∧ ∀ j ∈ solids, side i j = true ↔ j = a ∨ j = b := by
  obtain ⟨a,ha,b,hb,n,t⟩ := two_listed i h k
  refine ⟨a,ha,b,hb,n,fun j hj => ?_⟩
  have := List.all_eq_true.mp t j hj
  rw [beq_iff_eq] at this
  rw [this,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]
def shares (i j : Name) : Bool :=
  decide (∃ k : Name, rep k = k ∧ total k = 2 ∧ side k i = true ∧ side k j = true)
lemma solids_joined : ∀ i ∈ solids, ∃ a ∈ solids, ∃ b ∈ solids,
    shares i a = true ∧ shares a b = true ∧ shares b (1,1,1) = true := by decide +kernel
lemma shares_symm (i j) : shares i j = shares j i := by
  unfold shares; congr 1; exact propext (exists_congr fun k => by tauto)

noncomputable section

/-! ### The cells themselves -/

def line : Cells Tag ℝ where
  dim := size
  core := ![{0},Ioo 0 (1/2),{1/2},Ioo (1/2) 1,{1}]
  faces i := {j | sub j i = true}

def dot (a : ℝ) : ↥({a} : Set ℝ) ≃ₜ Disc 0 where
  toFun _ := ⟨0,mem_ball_self one_pos⟩
  invFun _ := ⟨a,rfl⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

lemma gap {a b : ℝ} (h : a < b) : Nonempty (↥(Ioo a b) ≃ₜ Disc 1) := by
  let e : ℝ ≃L[ℝ] Chapter02.Point 1 :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Chapter02.Point,Chapter02.p013_l25])
  have k : Ioo a b = ball ((a+b)/2) ((b-a)/2) := by rw [Real.ball_eq_Ioo]; congr 1 <;> ring
  let u := OpenPartialHomeomorph.univBall ((a+b)/2) ((b-a)/2)
  have hu : IsOpenEmbedding u := u.to_isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have r : range u = Ioo a b := by
    rw [k,← OpenPartialHomeomorph.univBall_target ((a+b)/2) (by linarith : 0 < (b-a)/2),
      ← u.image_source_eq_target,OpenPartialHomeomorph.univBall_source,image_univ]
  exact ⟨(((Homeomorph.setCongr r).symm.trans hu.isEmbedding.toHomeomorph.symm).trans
    e.toHomeomorph).trans Homeomorph.unitBall⟩

lemma line_apart (i j : Tag) (x) (hi : x ∈ line.core i) (hj : x ∈ line.core j) : i = j := by
  fin_cases i <;> fin_cases j <;> simp [line] at hi hj ⊢ <;> linarith

lemma line_data (i : Tag) : CellData line i := by
  have f : (line.faces i).Finite := toFinite _
  fin_cases i
  · refine ⟨⟨dot 0⟩,f,fun j h => ?_,?_⟩
    · fin_cases j <;> simp [line,sub] at h
    · change closure ({0} : Set ℝ) \ {0} = _
      rw [closure_singleton]; symm
      simp only [sdiff_self,iUnion_eq_empty]
      intro j h; fin_cases j <;> simp [line,sub] at h
  · refine ⟨gap (by norm_num),f,fun j h => ?_,?_⟩
    · fin_cases j <;> simp [line,sub,size] at h ⊢
    · change closure (Ioo (0:ℝ) (1/2)) \ Ioo 0 (1/2) = _
      rw [closure_Ioo (by norm_num)]
      ext x
      simp only [mem_iUnion,line,mem_setOf_eq]
      constructor
      · rintro ⟨⟨a,b⟩,n⟩
        by_cases e : x = 0
        · exact ⟨0,rfl,e⟩
        · exact ⟨2,rfl,by_contra fun k => n ⟨lt_of_le_of_ne a (Ne.symm e),lt_of_le_of_ne b k⟩⟩
      · rintro ⟨j,h,k⟩
        fin_cases j <;> simp [sub] at h k ⊢ <;> norm_num [k]
  · refine ⟨⟨dot (1/2)⟩,f,fun j h => ?_,?_⟩
    · fin_cases j <;> simp [line,sub] at h
    · change closure ({1/2} : Set ℝ) \ {1/2} = _
      rw [closure_singleton]; symm
      simp only [sdiff_self,iUnion_eq_empty]
      intro j h; fin_cases j <;> simp [line,sub] at h
  · refine ⟨gap (by norm_num),f,fun j h => ?_,?_⟩
    · fin_cases j <;> simp [line,sub,size] at h ⊢
    · change closure (Ioo (1/2:ℝ) 1) \ Ioo (1/2) 1 = _
      rw [closure_Ioo (by norm_num)]
      ext x
      simp only [mem_iUnion,line,mem_setOf_eq]
      constructor
      · rintro ⟨⟨a,b⟩,n⟩
        by_cases e : x = 1/2
        · exact ⟨2,rfl,e⟩
        · exact ⟨4,rfl,by_contra fun k => n ⟨lt_of_le_of_ne a (Ne.symm e),lt_of_le_of_ne b k⟩⟩
      · rintro ⟨j,h,k⟩
        fin_cases j <;> simp [sub] at h k ⊢ <;> norm_num [k]
  · refine ⟨⟨dot 1⟩,f,fun j h => ?_,?_⟩
    · fin_cases j <;> simp [line,sub] at h
    · change closure ({1} : Set ℝ) \ {1} = _
      rw [closure_singleton]; symm
      simp only [sdiff_self,iUnion_eq_empty]
      intro j h; fin_cases j <;> simp [line,sub] at h

lemma line_complex : CellComplex line univ :=
  complex_of finite_univ (fun i _ => line_data i) (fun _ _ => subset_univ _)
    fun i _ j _ n => disjoint_left.mpr fun x hi hj => n (line_apart i j x hi hj)

/-- Each closed cell stays in one half of the edge. -/
lemma line_half (i : Tag) : closure (line.core i) ⊆ Icc 0 (1/2) ∨ closure (line.core i) ⊆ Icc (1/2) 1 := by
  fin_cases i
  · left; exact closure_minimal (fun x h => by
      obtain rfl : x = 0 := h
      constructor <;> norm_num) isClosed_Icc
  · left; exact closure_minimal Ioo_subset_Icc_self isClosed_Icc
  · left; exact closure_minimal (fun x h => by
      obtain rfl : x = 1/2 := h
      constructor <;> norm_num) isClosed_Icc
  · right; exact closure_minimal Ioo_subset_Icc_self isClosed_Icc
  · right; exact closure_minimal (fun x h => by
      obtain rfl : x = 1 := h
      constructor <;> norm_num) isClosed_Icc

lemma line_unit (i : Tag) : closure (line.core i) ⊆ Icc 0 1 := by
  rcases line_half i with h|h <;> refine h.trans (Icc_subset_Icc ?_ ?_) <;> norm_num

lemma line_all : Realization line univ = Icc 0 1 := by
  apply Subset.antisymm (iUnion₂_subset fun i _ => line_unit i)
  rintro x ⟨a,b⟩
  rcases le_total x (1/2) with h|h
  · refine mem_iUnion₂.mpr ⟨1,mem_univ _,?_⟩
    change x ∈ closure (Ioo (0:ℝ) (1/2))
    rw [closure_Ioo (by norm_num)]; exact ⟨a,h⟩
  · refine mem_iUnion₂.mpr ⟨3,mem_univ _,?_⟩
    change x ∈ closure (Ioo (1/2:ℝ) 1)
    rw [closure_Ioo (by norm_num)]; exact ⟨h,b⟩

lemma line_rev {i : Tag} {x : ℝ} (h : x ∈ line.core i) : 1-x ∈ line.core i.rev := by
  fin_cases i <;> simp [line,Fin.rev] at h ⊢ <;> first | (constructor <;> linarith) | (subst h; norm_num)

def boxes : Cells Name (ℝ × ℝ × ℝ) := line.times (line.times line)

lemma boxes_core (i : Name) : boxes.core i = line.core i.1 ×ˢ (line.core i.2.1 ×ˢ line.core i.2.2) := rfl

lemma boxes_complex : CellComplex boxes univ ∧
    Realization boxes univ = Icc 0 1 ×ˢ (Icc 0 1 ×ˢ Icc 0 1) := by
  have h := times_complex line_complex line_complex
  have k := times_complex line_complex h.1
  rw [h.2,line_all] at k
  unfold boxes
  simpa only [univ_prod_univ] using k

lemma boxes_faces (i j : Name) : j ∈ boxes.faces i ↔ j ≠ i ∧ under j i = true := by
  have second : (j.2 = i.2 ∨ j.2 ∈ (line.times line).faces i.2) ↔
      (j.2.1 = i.2.1 ∨ sub j.2.1 i.2.1 = true) ∧ (j.2.2 = i.2.2 ∨ sub j.2.2 i.2.2 = true) := by
    constructor
    · rintro (h|h)
      · exact ⟨.inl (congrArg Prod.fst h),.inl (congrArg Prod.snd h)⟩
      · exact h.2
    · intro h
      by_cases e : j.2 = i.2
      · exact .inl e
      · exact .inr ⟨e,h⟩
  have whole : j ∈ boxes.faces i ↔ j ≠ i ∧ (j.1 = i.1 ∨ sub j.1 i.1 = true) ∧
      (j.2 = i.2 ∨ j.2 ∈ (line.times line).faces i.2) := Iff.rfl
  rw [whole,second]
  simp only [under,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,and_assoc]

/-! ### Assembling the cells -/

/-- The assembled cube, read from real coordinates. -/
def put (p : ℝ × ℝ × ℝ) : example_10_19 :=
  flipPoint (projIcc 0 1 zero_le_one p.1,projIcc 0 1 zero_le_one p.2.1,projIcc 0 1 zero_le_one p.2.2)

lemma put_cont : Continuous put := by
  have := flip_quotient.continuous
  have := continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))
  unfold put; fun_prop

lemma put_at (p : Room) : put (p.1,p.2.1,p.2.2) = flipPoint p := by
  unfold put; simp only [projIcc_val]

lemma half_related {x y : I} {s t : Bool} (h : Related x y s t)
    (c : x.val ≤ 1/2 ∧ y.val ≤ 1/2 ∨ 1/2 ≤ x.val ∧ 1/2 ≤ y.val) : x = y := by
  cases s <;> cases t
  · exact Eq.symm h
  · rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num at c
  · exact h.1.symm
  · have h : y = unitInterval.symm x := h
    subst h
    rw [unitInterval.coe_symm_eq] at c
    exact Subtype.ext (by rw [unitInterval.coe_symm_eq]; rcases c with c|c <;> linarith)

lemma room_of {i : Name} {p : ℝ × ℝ × ℝ} (h : p ∈ closure (boxes.core i)) :
    ∃ q : Room, p = (q.1.val,q.2.1.val,q.2.2.val) := by
  rw [boxes_core,closure_prod_eq,closure_prod_eq] at h
  exact ⟨(⟨_,line_unit _ h.1⟩,⟨_,line_unit _ h.2.1⟩,⟨_,line_unit _ h.2.2⟩),rfl⟩

lemma put_inj (i : Name) : InjOn put (closure (boxes.core i)) := by
  intro p hp q hq e
  obtain ⟨⟨x,y,z⟩,rfl⟩ := room_of hp
  obtain ⟨⟨x',y',z'⟩,rfl⟩ := room_of hq
  rw [boxes_core,closure_prod_eq,closure_prod_eq] at hp hq
  rw [put_at (x,y,z),put_at (x',y',z')] at e
  have e := congrArg flipped_torus e
  obtain ⟨⟨a,b,c⟩,h⟩ := (fold_eq _ _).mp e
  have half {j} {s t : I} (hs : s.val ∈ closure (line.core j)) (ht : t.val ∈ closure (line.core j)) :
      s.val ≤ 1/2 ∧ t.val ≤ 1/2 ∨ 1/2 ≤ s.val ∧ 1/2 ≤ t.val :=
    (line_half j).imp (fun k => ⟨(k hs).2,(k ht).2⟩) fun k => ⟨(k hs).1,(k ht).1⟩
  have h1 := half_related (unit_match _ _ x x' (congrArg Prod.fst h)) (half hp.1 hq.1)
  have h2 := half_related (unit_match _ _ y y' (congrArg (fun p : Wheel => p.2.1) h)) (half hp.2.1 hq.2.1)
  have h3 := half_related (unit_match _ _ z z' (congrArg (fun p : Wheel => p.2.2) h)) (half hp.2.2 hq.2.2)
  rw [h1,h2,h3]

lemma put_x {y z : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) : put (1,y,z) = put (0,1-y,z) := by
  have h : flipPoint (1,⟨y,hy⟩,⟨z,hz⟩) = flipPoint (0,unitInterval.symm ⟨y,hy⟩,⟨z,hz⟩) :=
    Quotient.sound (s := Relation.EqvGen.setoid CyclicFlip) (.rel _ _ (.x _ _))
  simpa [← put_at] using h
lemma put_y {x z : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) : put (x,1,z) = put (x,0,1-z) := by
  have h : flipPoint (⟨x,hx⟩,1,⟨z,hz⟩) = flipPoint (⟨x,hx⟩,0,unitInterval.symm ⟨z,hz⟩) :=
    Quotient.sound (s := Relation.EqvGen.setoid CyclicFlip) (.rel _ _ (.y _ _))
  simpa [← put_at] using h
lemma put_z {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) : put (x,y,1) = put (1-x,y,0) := by
  have h : flipPoint (⟨x,hx⟩,⟨y,hy⟩,1) = flipPoint (unitInterval.symm ⟨x,hx⟩,⟨y,hy⟩,0) :=
    Quotient.sound (s := Relation.EqvGen.setoid CyclicFlip) (.rel _ _ (.z _ _))
  simpa [← put_at] using h

lemma in_unit {i : Tag} {x : ℝ} (h : x ∈ line.core i) : x ∈ Icc (0:ℝ) 1 := line_unit i (subset_closure h)

lemma rev_back {i : Tag} {x : ℝ} (h : x ∈ line.core i.rev) : 1-x ∈ line.core i := by
  simpa using line_rev h

abbrev image (i : Name) := put '' boxes.core i

lemma same_x (b c : Tag) : image (4,b,c) = image (0,b.rev,c) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x,y,z⟩,⟨hx,hy,hz⟩,rfl⟩
    obtain rfl : x = 1 := hx
    exact ⟨(0,1-y,z),⟨rfl,line_rev hy,hz⟩,(put_x (in_unit hy) (in_unit hz)).symm⟩
  · rintro _ ⟨⟨x,y,z⟩,⟨hx,hy,hz⟩,rfl⟩
    obtain rfl : x = 0 := hx
    have k := rev_back hy
    exact ⟨(1,1-y,z),⟨rfl,k,hz⟩,by rw [put_x (in_unit k) (in_unit hz),sub_sub_cancel]⟩
lemma same_y (a c : Tag) : image (a,4,c) = image (a,0,c.rev) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x,y,z⟩,⟨hx,hy,hz⟩,rfl⟩
    obtain rfl : y = 1 := hy
    exact ⟨(x,0,1-z),⟨hx,rfl,line_rev hz⟩,(put_y (in_unit hx) (in_unit hz)).symm⟩
  · rintro _ ⟨⟨x,y,z⟩,⟨hx,hy,hz⟩,rfl⟩
    obtain rfl : y = 0 := hy
    have k := rev_back hz
    exact ⟨(x,1,1-z),⟨hx,rfl,k⟩,by rw [put_y (in_unit hx) (in_unit k),sub_sub_cancel]⟩
lemma same_z (a b : Tag) : image (a,b,4) = image (a.rev,b,0) := by
  apply Subset.antisymm
  · rintro _ ⟨⟨x,y,z⟩,⟨hx,hy,hz⟩,rfl⟩
    obtain rfl : z = 1 := hz
    exact ⟨(1-x,y,0),⟨line_rev hx,hy,rfl⟩,(put_z (in_unit hx) (in_unit hy)).symm⟩
  · rintro _ ⟨⟨x,y,z⟩,⟨hx,hy,hz⟩,rfl⟩
    obtain rfl : z = 0 := hz
    have k := rev_back hx
    exact ⟨(1-x,y,1),⟨k,hy,rfl⟩,by rw [put_z (in_unit k) (in_unit hy),sub_sub_cancel]⟩

lemma same_step (i : Name) : image (step i) = image i := by
  obtain ⟨a,b,c⟩ := i
  unfold step stepX stepY stepZ
  dsimp only
  split_ifs with h k l
  · subst h; exact (same_x b c).symm
  · subst k; exact (same_y a c).symm
  · subst l; exact (same_z a b).symm
  · rfl

lemma same_rep (i : Name) : image (rep i) = image i := by
  unfold rep
  have h1 : image (4,4,4) = image (0,0,4) := same_x 4 4
  have h2 : image (0,0,4) = image (4,0,0) := same_z 0 0
  have h3 : image (4,0,0) = image (0,4,0) := same_x 0 0
  split_ifs with h
  · rcases h with rfl|rfl|rfl|rfl
    exacts [rfl,h1,h1.trans h2,h1.trans (h2.trans h3)]
  · rw [same_step,same_step,same_step]

/-- The name of the cell of an edge that contains `x`. -/
lemma tag_exists (x : I) : ∃! i, x.val ∈ line.core i := by
  have h : x.val ∈ Realization line univ := line_all ▸ x.2
  simpa using (p064_l16 _ line_complex _).mp h

def tag (x : I) : Tag := (tag_exists x).choose
lemma tag_mem (x) : x.val ∈ line.core (tag x) := (tag_exists x).choose_spec.1
lemma tag_eq {x : I} {i} (h : x.val ∈ line.core i) : tag x = i := line_apart _ _ _ (tag_mem x) h
def tags (p : Room) : Name := (tag p.1,tag p.2.1,tag p.2.2)

lemma tag_one : tag 1 = 4 := tag_eq (by change ((1:I):ℝ) = 1; simp)
lemma tag_zero : tag 0 = 0 := tag_eq (by change ((0:I):ℝ) = 0; simp)
lemma tag_symm (x) : tag (unitInterval.symm x) = (tag x).rev :=
  tag_eq (by rw [unitInterval.coe_symm_eq]; exact line_rev (tag_mem x))

lemma rep_tags : Relation.EqvGen.setoid CyclicFlip ≤ Setoid.ker (rep ∘ tags) := by
  refine Setoid.eqvGen_le fun p q h => ?_
  change rep (tags p) = rep (tags q)
  cases h with
  | x y z => simp only [tags,tag_one,tag_zero,tag_symm]; exact rep_x _ _
  | y x z => simp only [tags,tag_one,tag_zero,tag_symm]; exact rep_y _ _
  | z x y => simp only [tags,tag_one,tag_zero,tag_symm]; exact rep_z _ _

lemma put_apart (i j : Name) (p) (hp : p ∈ boxes.core i) (q) (hq : q ∈ boxes.core j)
    (e : put p = put q) : rep i = rep j := by
  obtain ⟨a,rfl⟩ := room_of (subset_closure hp)
  obtain ⟨b,rfl⟩ := room_of (subset_closure hq)
  rw [put_at,put_at] at e
  have h : rep (tags a) = rep (tags b) :=
    rep_tags (Quotient.exact (s := Relation.EqvGen.setoid CyclicFlip) e)
  have ta : tags a = i := Prod.ext (tag_eq hp.1) (Prod.ext (tag_eq hp.2.1) (tag_eq hp.2.2))
  have tb : tags b = j := Prod.ext (tag_eq hq.1) (Prod.ext (tag_eq hq.2.1) (tag_eq hq.2.2))
  rwa [ta,tb] at h

/-- The cells of the assembled cube. -/
def flippedCells : Cells Name example_10_19 := boxes.fold put rep
def chosen : Set Name := {i | rep i = i}

lemma flipped_complex : CellComplex flippedCells chosen ∧ Realization flippedCells chosen = univ := by
  have b := boxes_complex
  have comp : IsCompact (Realization boxes univ) := by
    rw [b.2]; exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have h := fold_complex b.1 comp put_cont.continuousOn (fun i _ => put_inj i)
    (rep := rep) (fun _ _ => mem_univ _) (fun i _ => same_rep i) (fun i _ => rep_total i)
    (fun i _ => rep_rep i) fun i _ j _ x hx y hy => put_apart i j x hx y hy
  have s : {i | i ∈ (univ : Set Name) ∧ rep i = i} = chosen := by ext i; simp [chosen]
  rw [s] at h
  refine ⟨h.1,h.2.trans (eq_univ_of_forall fun x => ?_)⟩
  obtain ⟨p,rfl⟩ := flip_quotient.surjective x
  exact ⟨(p.1,p.2.1,p.2.2),by rw [b.2]; exact ⟨p.1.2,p.2.1.2,p.2.2.2⟩,put_at p⟩

lemma flipped_faces (i j : Name) : i ∈ flippedCells.faces j ↔ side i j = true := by
  unfold side
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a,((boxes_faces _ _).mp ha).1,((boxes_faces _ _).mp ha).2,rfl⟩
  · rintro ⟨a,n,u,rfl⟩
    exact ⟨a,(boxes_faces _ _).mpr ⟨n,u⟩,rfl⟩

lemma flipped_solid (i : Name) : i ∈ ExactSkeleton flippedCells chosen 3 ↔ i ∈ solids := solid_iff i
lemma flipped_square (i : Name) : i ∈ ExactSkeleton flippedCells chosen 2 ↔ rep i = i ∧ total i = 2 := Iff.rfl

end
end SmallCubes
open SmallCubes Set Chapter04

/-- Cut into eight small cubes, the assembled space is a three-pseudomanifold. -/
theorem flipped_pseudomanifold :
    definition_10_20 flippedCells chosen ∧ Realization flippedCells chosen = univ := by
  have f := flipped_complex
  refine ⟨⟨f.1,?_,?_,?_,?_,?_⟩,f.2⟩
  · exact ⟨⟨(1,1,1),(by decide +kernel : rep (1,1,1) = (1,1,1)),rfl⟩,
      fun n ⟨i,_,h⟩ => h ▸ total_le i⟩
  · rw [f.2]
    haveI : ConnectedSpace example_10_19 := flip_quotient.surjective.connectedSpace flip_quotient.continuous
    exact isConnected_univ
  · intro i hi
    obtain ⟨j,hj,h⟩ := some_solid i hi
    exact ⟨j,(flipped_solid j).mpr hj,h.imp_right (flipped_faces i j).mpr⟩
  · intro i hi
    obtain ⟨a,ha,b,hb,n,h⟩ := two_solids i hi.1 hi.2
    refine ⟨a,b,n,fun j => ?_⟩
    rw [flipped_solid,flipped_faces]
    constructor
    · rintro ⟨hj,k⟩; exact (h j hj).mp k
    · intro k
      have hj : j ∈ solids := by rcases k with rfl|rfl <;> assumption
      exact ⟨hj,(h j hj).mpr k⟩
  · have next {i j : Name} (hi : i ∈ solids) (hj : j ∈ solids) (h : shares i j = true) :
        adjacent flippedCells chosen i j := by
      obtain ⟨k,r,t,a,b⟩ := of_decide_eq_true h
      exact ⟨(flipped_solid i).mpr hi,(flipped_solid j).mpr hj,k,⟨r,t⟩,
        (flipped_faces k i).mpr a,(flipped_faces k j).mpr b⟩
    have one : ((1,1,1) : Name) ∈ solids := by decide
    have to_one {i : Name} (hi : i ∈ solids) :
        Relation.ReflTransGen (adjacent flippedCells chosen) i (1,1,1) ∧
        Relation.ReflTransGen (adjacent flippedCells chosen) (1,1,1) i := by
      obtain ⟨a,ha,b,hb,p,q,r⟩ := solids_joined i hi
      exact ⟨((Relation.ReflTransGen.single (next hi ha p)).tail (next ha hb q)).tail (next hb one r),
        ((Relation.ReflTransGen.single (next one hb (shares_symm _ _ ▸ r))).tail
          (next hb ha (shares_symm _ _ ▸ q))).tail (next ha hi (shares_symm _ _ ▸ p))⟩
    intro i hi j hj
    exact (to_one ((flipped_solid i).mp hi)).1.trans (to_one ((flipped_solid j).mp hj)).2

/-- Around the vertex `P` the four corner pieces form a neighborhood with a projective plane as
frontier, so `P` has no ball neighborhood. The space is a pseudomanifold but not a manifold. -/
theorem figure_10_21 :
    (∀ r : ℝ, 0 < r → r < 1/2 → vertex ∈ interior (flipPoint '' cornerPieces r) ∧
      Nonempty (↥(frontier (flipPoint '' cornerPieces r)) ≃ₜ ProjectivePlane)) ∧
    ¬ RoundAt 3 vertex ∧ ¬ Manifold 3 example_10_19 ∧
    ∃ (C : Cells Name example_10_19) (K : Set Name),
      definition_10_20 C K ∧ Realization C K = univ :=
  ⟨fun _ h k => vertex_link h k,vertex_not_round,flipped_not_manifold,_,_,flipped_pseudomanifold⟩
abbrev PseudomanifoldThatIsNoManifold := figure_10_21

end Kinsey.TopologyOfSurfaces.Chapter10
