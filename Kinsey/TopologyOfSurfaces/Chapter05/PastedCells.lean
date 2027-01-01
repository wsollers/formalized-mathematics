import Kinsey.TopologyOfSurfaces.Chapter04.PastedPoints
import Kinsey.TopologyOfSurfaces.Chapter05.EulerInvariance
import Kinsey.TopologyOfSurfaces.Chapter04.QuotientCharts

/-! A pile of polygons with sides pasted is a cell complex: its cells are the open polygons, one
open edge for each label, and the corners. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Set Topology Function Metric Chapter04 Chapter04.Words Angles
noncomputable section

private abbrev D := Chapter01.Disc
private abbrev I := unitInterval

/-- A map from a compact space that glues nothing to an open part embeds that part. -/
lemma part_homeo {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] [CompactSpace A] [T2Space X]
    {F : A → X} (hF : Continuous F) (U : Set A) (h : ∀ x ∈ U, ∀ y, F x = F y → x = y) :
    Nonempty (U ≃ₜ F '' U) := by
  have e : F ⁻¹' (F '' U) = U := Subset.antisymm
    (fun y ⟨x,hx,hy⟩ => h x hx y hy ▸ hx) (subset_preimage_image F U)
  let G : F ⁻¹' (F '' U) → F '' U := (F '' U).restrictPreimage F
  have inj : Injective G := fun x y k =>
    Subtype.ext (h x.1 (e.le x.2) y.1 (congrArg Subtype.val k))
  have onto : Surjective G := fun ⟨_,x,hx,hy⟩ => ⟨⟨x,e.ge hx⟩,Subtype.ext hy⟩
  have cont : Continuous G := (hF.comp continuous_subtype_val).subtype_mk _
  exact ⟨(Homeomorph.setCongr e.symm).trans
    ((Equiv.ofBijective G ⟨inj,onto⟩).toHomeomorphOfContinuousClosed cont (hF.isClosedMap.restrictPreimage _))⟩

/-- Every rim point of a polygon lies on one of its sides. -/
lemma rim_onto {N : ℕ} (hN : 0 < N) {z : D} (hz : ‖z.val‖ = 1) : ∃ i < N, ∃ t, side N i t = z := by
  obtain ⟨i,hi,a,rfl⟩ := sector_onto hN z
  have s := a.property.2
  rw [Fin.sum_univ_three] at s
  have r : a.val 0+a.val 1 = 1 := (ray_norm _ _ _).symm.trans hz
  refine ⟨i,hi,⟨a.val 1,a.property.1 1,by linarith [a.property.1 0]⟩,?_⟩
  rw [← sector_rim]
  congr 1
  refine Bary.tri_ext ?_ ?_ ?_ <;> simp [Bary.span] <;> linarith

def flatBall : ↥(ball (0:ℂ) 1) ≃ₜ Chapter04.Disc 2 :=
  Homeomorph.unitBall.symm.trans (Complex.orthonormalBasisOneI.repr.toHomeomorph.trans Homeomorph.unitBall)

variable (W : List Word)

/-- Faces, labels of edges, and points that may be vertices. -/
abbrev PileCell := Fin W.length ⊕ ℕ ⊕ Pasted W

def faceMap (j : Fin W.length) (z : D) : Pasted W := Quot.mk _ (j,z)
def edgeMap (f : Slice W) (t : I) : Pasted W := Quot.mk _ (rimAt W f t)
def inside : Set D := {z | ‖z.val‖ < 1}
def between : Set I := {t | t ≠ 0 ∧ t ≠ 1}

def pastedCells : Cells (PileCell W) (Pasted W) where
  dim | .inl _ => 2 | .inr (.inl _) => 1 | .inr (.inr _) => 0
  core
    | .inl j => faceMap W j '' inside
    | .inr (.inl c) => ⋃ f ∈ {f | (letter W f).label = c}, edgeMap W f '' between
    | .inr (.inr x) => {x}
  faces
    | .inl j => range (fun i => .inr (.inl (letter W ⟨j,i⟩).label)) ∪ range (fun i => .inr (.inr (nook W ⟨j,i⟩)))
    | .inr (.inl c) => {k | ∃ f b, (letter W f).label = c ∧ k = .inr (.inr (place W (f,b)))}
    | .inr (.inr _) => ∅

/-- All the cells: each polygon, each label in use, and each corner. -/
def pile : Set (PileCell W) := range .inl ∪ (range (fun f => .inr (.inl (letter W f).label)) ∪
  range (fun f => .inr (.inr (nook W f))))

variable {W}

lemma place_nook (x : Spot W) : ∃ f, place W x = nook W f ∧ f.1 = x.1.1 := by
  obtain ⟨f,b⟩ := x
  cases b
  · exact ⟨f,rfl,rfl⟩
  · exact ⟨follow W f,place_iff.mpr (Quot.sound (.turn f)),rfl⟩

lemma edgeMap_tip (f : Slice W) (b : Bool) : edgeMap W f (tip b) = place W (f,b) := rfl

lemma faceMap_cont (j : Fin W.length) : Continuous (faceMap W j) := continuous_quot_mk.comp (by fun_prop)

lemma edgeMap_cont (f : Slice W) : Continuous (edgeMap W f) :=
  (faceMap_cont f.1).comp (side_cont _ _)

lemma face_inj {j k : Fin W.length} {z w : D} (hz : z ∈ inside) (e : faceMap W j z = faceMap W k w) :
    j = k ∧ z = w := Prod.mk.inj (inner_apart (x := (j,z)) hz e)

lemma rim_not_inside (f : Slice W) (t : I) {j : Fin W.length} {z : D} (hz : z ∈ inside) :
    faceMap W j z ≠ edgeMap W f t := fun e => by
  have := (face_inj (w := side (W.get f.1).length f.2 t) hz e).2
  rw [this] at hz
  exact (side_norm _ _ _).not_lt hz

lemma edge_inj {f g : Slice W} {s t : I} (hs : s ∈ between) (e : edgeMap W f s = edgeMap W g t) :
    (letter W f).label = (letter W g).label ∧ t ∈ between ∧ (f = g → s = t) := by
  obtain ⟨h,q,r⟩ := edge_apart hs e
  have hu := (toward_inner (letter W h).along _).mpr ((toward_inner (letter W f).along s).mpr hs)
  rcases rimAt_same r with ⟨rfl,b⟩ | ⟨_,b,_⟩ | ⟨_,b,_⟩
  · refine ⟨q,b ▸ hu,?_⟩
    rintro rfl
    rw [b,toward_twice]
  · exact absurd b hu.1
  · exact absurd b hu.2

lemma vertex_not_between {f : Slice W} {s : I} (hs : s ∈ between) (x : Spot W) :
    edgeMap W f s ≠ place W x := fun e => by
  have := (edge_inj (g := x.1) (t := tip x.2) hs e).2.1
  cases h : x.2
  · exact this.1 (by rw [h]; rfl)
  · exact this.2 (by rw [h]; rfl)

lemma edge_core (f : Slice W) : (pastedCells W).core (.inr (.inl (letter W f).label)) = edgeMap W f '' between := by
  refine Subset.antisymm (iUnion₂_subset fun g hg => ?_)
    (subset_biUnion_of_mem (u := fun f => edgeMap W f '' between) (show f ∈ {g | _ = _} from rfl))
  rintro _ ⟨s,hs,rfl⟩
  refine ⟨toward (letter W f).along (toward (letter W g).along s),
    (toward_inner _ _).mpr ((toward_inner _ _).mpr hs),?_⟩
  refine Quot.sound (pairing_iff.mpr ⟨f,g,_,hg.symm,rfl,?_⟩)
  rw [toward_twice]

lemma edge_disc [T2Space (Pasted W)] (f : Slice W) :
    Nonempty ((pastedCells W).core (.inr (.inl (letter W f).label)) ≃ₜ Chapter04.Disc 1) := by
  obtain ⟨e⟩ := part_homeo (edgeMap_cont f) between fun x hx y h => (edge_inj hx h).2.2 rfl
  let q : ↥between ≃ₜ ↥(Ioo (0:ℝ) 1) :=
    { toFun t := ⟨t.1.1,lt_of_le_of_ne t.1.2.1 fun h => t.2.1 (Subtype.ext h.symm),
        lt_of_le_of_ne t.1.2.2 fun h => t.2.2 (Subtype.ext h)⟩
      invFun t := ⟨⟨t.1,t.2.1.le,t.2.2.le⟩,fun h => t.2.1.ne' (congrArg Subtype.val h),
        fun h => t.2.2.ne (congrArg Subtype.val h)⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨(Homeomorph.setCongr (edge_core f)).trans (e.symm.trans (q.trans interval_disc))⟩

lemma face_disc [T2Space (Pasted W)] (j : Fin W.length) :
    Nonempty ((pastedCells W).core (.inl j) ≃ₜ Chapter04.Disc 2) := by
  obtain ⟨e⟩ := part_homeo (faceMap_cont j) inside fun x hx y h => (face_inj hx h).2
  let q : ↥inside ≃ₜ ↥(ball (0:ℂ) 1) :=
    { toFun z := ⟨z.1.1,mem_ball_zero_iff.mpr z.2⟩
      invFun z := ⟨⟨z.1,ball_subset_closedBall z.2⟩,mem_ball_zero_iff.mp z.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨e.symm.trans (q.trans flatBall)⟩

lemma between_dense : closure between = univ := by
  have h : (between : Set I) = Ioo 0 1 := Set.ext fun t =>
    ⟨fun h => ⟨unitInterval.pos_iff_ne_zero.mpr h.1,unitInterval.lt_one_iff_ne_one.mpr h.2⟩,
      fun h => ⟨h.1.ne',h.2.ne⟩⟩
  rw [h,closure_Ioo zero_ne_one]
  exact eq_univ_of_forall fun t => ⟨t.2.1,t.2.2⟩

lemma inside_dense : closure inside = univ := by
  have h : inside = Subtype.val ⁻¹' ball (0:ℂ) 1 := Set.ext fun z => mem_ball_zero_iff.symm
  rw [h]
  refine eq_univ_of_forall fun z => ?_
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image,Subtype.image_preimage_coe,
    inter_eq_right.mpr ball_subset_closedBall,mem_preimage,closure_ball 0 one_ne_zero]
  exact z.2

lemma image_closure {A X : Type*} [TopologicalSpace A] [TopologicalSpace X] [CompactSpace A] [T2Space X]
    {F : A → X} (hF : Continuous F) {U : Set A} (h : closure U = univ) : closure (F '' U) = range F := by
  rw [hF.isClosedMap.closure_image_eq_of_continuous hF,h,image_univ]

lemma edge_data [T2Space (Pasted W)] (f : Slice W) : CellData (pastedCells W) (.inr (.inl (letter W f).label)) := by
  have only (g : Slice W) (b : Bool) (h : (letter W g).label = (letter W f).label) :
      ∃ b', place W (g,b) = place W (f,b') := ⟨_,place_iff.mpr (Quot.sound (.glue b h))⟩
  refine ⟨edge_disc f,(finite_range fun x : Spot W => (.inr (.inr (place W x)) : PileCell W)).subset ?_,?_,?_⟩
  · rintro _ ⟨g,b,_,rfl⟩
    exact ⟨(g,b),rfl⟩
  · rintro _ ⟨g,b,_,rfl⟩
    exact ⟨Nat.zero_lt_one,empty_subset _⟩
  · rw [edge_core,image_closure (edgeMap_cont f) between_dense]
    ext x
    simp only [mem_sdiff,mem_iUnion]
    constructor
    · rintro ⟨⟨t,rfl⟩,no⟩
      obtain ⟨b,rfl⟩ := tip_or fun h => no ⟨t,h,rfl⟩
      exact ⟨_,⟨f,b,rfl,rfl⟩,rfl⟩
    · rintro ⟨_,⟨g,b,h,rfl⟩,rfl⟩
      obtain ⟨b',h'⟩ := only g b h
      exact ⟨⟨tip b',h'.symm⟩,fun ⟨s,hs,e⟩ => vertex_not_between hs _ e⟩

lemma vertex_data [T2Space (Pasted W)] (x : Pasted W) : CellData (pastedCells W) (.inr (.inr x)) := by
  haveI : Subsingleton (Chapter04.Disc 0) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  letI : Unique (Chapter04.Disc 0) := ⟨⟨⟨0,mem_ball_self one_pos⟩⟩,fun _ => Subsingleton.elim _ _⟩
  refine ⟨⟨Homeomorph.homeomorphOfUnique ↥({x} : Set (Pasted W)) (Chapter04.Disc 0)⟩,finite_empty,
    fun _ h => h.elim,?_⟩
  change closure {x} \ {x} = ⋃ j ∈ (∅ : Set (PileCell W)), _
  rw [closure_singleton,sdiff_self,biUnion_empty]

lemma face_data [T2Space (Pasted W)] (ne : ∀ w ∈ W, w ≠ []) (j : Fin W.length) :
    CellData (pastedCells W) (.inl j) := by
  refine ⟨face_disc j,(finite_range _).union (finite_range _),?_,?_⟩
  · rintro _ (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · refine ⟨Nat.one_lt_two,?_⟩
      rintro _ ⟨g,b,h,rfl⟩
      obtain ⟨b',h'⟩ : ∃ b', place W (g,b) = place W (⟨j,i⟩,b') := ⟨_,place_iff.mpr (Quot.sound (.glue b h))⟩
      obtain ⟨⟨k,l⟩,e,q⟩ := place_nook (⟨j,i⟩,b')
      change k = j at q
      subst q
      exact .inr ⟨l,by rw [h',e]⟩
    · exact ⟨Nat.zero_lt_two,empty_subset _⟩
  · change closure (faceMap W j '' inside) \ (faceMap W j '' inside) = _
    rw [image_closure (faceMap_cont j) inside_dense]
    ext x
    simp only [mem_sdiff,mem_iUnion]
    constructor
    · rintro ⟨⟨z,rfl⟩,no⟩
      have hz : ‖z.val‖ = 1 := (mem_closedBall_zero_iff.mp z.2).antisymm (not_lt.mp fun h => no ⟨z,h,rfl⟩)
      obtain ⟨i,hi,t,rfl⟩ := rim_onto (List.length_pos_iff.mpr (ne _ (W.get_mem j))) hz
      by_cases ht : t ∈ between
      · refine ⟨_,.inl ⟨⟨i,hi⟩,rfl⟩,?_⟩
        rw [edge_core]
        exact ⟨t,ht,rfl⟩
      · obtain ⟨b,rfl⟩ := tip_or ht
        obtain ⟨⟨k,l⟩,e,q⟩ := place_nook (W := W) (⟨j,i,hi⟩,b)
        change k = j at q
        subst q
        exact ⟨_,.inr ⟨l,rfl⟩,e⟩
    · rintro ⟨_,⟨i,rfl⟩ | ⟨i,rfl⟩,hx⟩
      · rw [edge_core] at hx
        obtain ⟨t,ht,rfl⟩ := hx
        exact ⟨⟨_,rfl⟩,fun ⟨z,hz,e⟩ => rim_not_inside _ _ hz e⟩
      · obtain rfl : x = _ := hx
        exact ⟨⟨_,rfl⟩,fun ⟨z,hz,e⟩ => rim_not_inside ⟨j,i⟩ 0 hz e⟩

lemma pile_apart {a b : PileCell W} (ha : a ∈ pile W) (hb : b ∈ pile W) {x : Pasted W}
    (hx : x ∈ (pastedCells W).core a) (hy : x ∈ (pastedCells W).core b) : a = b := by
  rcases ha with ⟨j,rfl⟩ | ⟨f,rfl⟩ | ⟨f,rfl⟩ <;> rcases hb with ⟨k,rfl⟩ | ⟨g,rfl⟩ | ⟨g,rfl⟩
  · obtain ⟨z,hz,rfl⟩ := hx
    obtain ⟨w,_,e⟩ := hy
    rw [(face_inj hz e.symm).1]
  · obtain ⟨z,hz,rfl⟩ := hx
    rw [edge_core] at hy
    obtain ⟨t,_,e⟩ := hy
    exact (rim_not_inside _ _ hz e.symm).elim
  · obtain ⟨z,hz,rfl⟩ := hx
    exact (rim_not_inside g 0 hz hy).elim
  · obtain ⟨z,hz,rfl⟩ := hy
    rw [edge_core] at hx
    obtain ⟨t,_,e⟩ := hx
    exact (rim_not_inside _ _ hz e.symm).elim
  · rw [edge_core] at hx hy
    obtain ⟨s,hs,rfl⟩ := hx
    obtain ⟨t,_,e⟩ := hy
    exact congrArg (fun c => (.inr (.inl c) : PileCell W)) (edge_inj hs e.symm).1
  · rw [edge_core] at hx
    obtain ⟨s,hs,rfl⟩ := hx
    exact (vertex_not_between hs _ hy).elim
  · obtain ⟨z,hz,rfl⟩ := hy
    exact (rim_not_inside f 0 hz hx).elim
  · rw [edge_core] at hy
    obtain ⟨s,hs,rfl⟩ := hy
    exact (vertex_not_between hs _ hx).elim
  · exact congrArg (fun x => (.inr (.inr x) : PileCell W)) ((show x = _ from hx).symm.trans hy)

/-- The open polygons, the edges and the corners form a cell complex. -/
theorem pasted_complex [T2Space (Pasted W)] (ne : ∀ w ∈ W, w ≠ []) : CellComplex (pastedCells W) (pile W) := by
  have data (a) (h : a ∈ pile W) : CellData (pastedCells W) a := by
    rcases h with ⟨j,rfl⟩ | ⟨f,rfl⟩ | ⟨f,rfl⟩
    exacts [face_data ne j,edge_data f,vertex_data _]
  have sub : FaceClosed (pastedCells W) (pile W) := by
    rintro _ (⟨j,rfl⟩ | ⟨f,rfl⟩ | ⟨f,rfl⟩) k hk
    · rcases hk with ⟨i,rfl⟩ | ⟨i,rfl⟩
      exacts [.inr (.inl ⟨⟨j,i⟩,rfl⟩),.inr (.inr ⟨⟨j,i⟩,rfl⟩)]
    · obtain ⟨g,b,_,rfl⟩ := hk
      obtain ⟨l,e,_⟩ := place_nook (g,b)
      exact .inr (.inr ⟨l,by rw [e]⟩)
    · exact hk.elim
  have apart : (pile W).Pairwise fun a b => Disjoint ((pastedCells W).core a) ((pastedCells W).core b) :=
    fun a ha b hb h => disjoint_left.mpr fun x hx hy => h (pile_apart ha hb hx hy)
  exact ⟨(finite_range _).union ((finite_range _).union (finite_range _)),
    fun a ha => ⟨data a ha,fun b hb => data b (sub a ha hb),apart.mono (sub a ha)⟩,sub,apart⟩

theorem pasted_fills [T2Space (Pasted W)] : Realization (pastedCells W) (pile W) = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨⟨j,z⟩,rfl⟩ := Quot.exists_rep x
  refine mem_iUnion₂.mpr ⟨.inl j,.inl ⟨j,rfl⟩,?_⟩
  exact (image_closure (faceMap_cont j) inside_dense).ge ⟨z,rfl⟩

lemma pile_flat {a : PileCell W} : (pastedCells W).dim a ≤ 2 := by
  rcases a with j | c | x
  exacts [le_rfl,one_le_two,Nat.zero_le _]

variable (W) in
/-- The corners after pasting. -/
def nooks : Finset (Pasted W) := (Set.finite_range (nook W)).toFinset
variable (W) in
/-- The labels in use. -/
def labels : Finset ℕ := Finset.univ.image fun f => (letter W f).label

/-- The Euler characteristic of a pasted pile counts its corners, labels and polygons. -/
theorem pasted_euler [T2Space (Pasted W)] (ne : ∀ w ∈ W, w ≠ []) :
    CellEuler (pastedCells W) _ (pasted_complex ne) = euler (nooks W).card (labels W).card W.length := by
  have mem (a) : a ∈ (pasted_complex ne).1.toFinset ↔ a ∈ pile W := Set.Finite.mem_toFinset _
  unfold CellEuler definition_5_9
  rw [p103_l17 _ _ fun _ _ => pile_flat]
  have zero : level (pastedCells W).dim (pasted_complex ne).1.toFinset 0 = (nooks W).card := by
    refine (Finset.card_bij (fun x _ => (.inr (.inr x) : PileCell W)) ?_
      (fun _ _ _ _ h => Sum.inr_injective (Sum.inr_injective h)) ?_).symm
    · intro x hx
      obtain ⟨f,rfl⟩ := (Set.Finite.mem_toFinset _).mp hx
      exact Finset.mem_filter.mpr ⟨(mem _).mpr (.inr (.inr ⟨f,rfl⟩)),rfl⟩
    · intro a ha
      obtain ⟨ha,d⟩ := Finset.mem_filter.mp ha
      rcases (mem _).mp ha with ⟨j,rfl⟩ | ⟨f,rfl⟩ | ⟨f,rfl⟩
      · exact absurd d (by change 2 ≠ 0; norm_num)
      · exact absurd d (by change 1 ≠ 0; norm_num)
      · exact ⟨_,(Set.Finite.mem_toFinset _).mpr ⟨f,rfl⟩,rfl⟩
  have one : level (pastedCells W).dim (pasted_complex ne).1.toFinset 1 = (labels W).card := by
    refine (Finset.card_bij (fun x _ => (.inr (.inl x) : PileCell W)) ?_
      (fun _ _ _ _ h => Sum.inl_injective (Sum.inr_injective h)) ?_).symm
    · intro x hx
      obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨(mem _).mpr (.inr (.inl ⟨f,rfl⟩)),rfl⟩
    · intro a ha
      obtain ⟨ha,d⟩ := Finset.mem_filter.mp ha
      rcases (mem _).mp ha with ⟨j,rfl⟩ | ⟨f,rfl⟩ | ⟨f,rfl⟩
      · exact absurd d (by change 2 ≠ 1; norm_num)
      · exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ f),rfl⟩
      · exact absurd d (by change 0 ≠ 1; norm_num)
  have two : level (pastedCells W).dim (pasted_complex ne).1.toFinset 2 = W.length := by
    refine (Finset.card_bij (fun (j : Fin W.length) (_ : j ∈ Finset.univ) => (.inl j : PileCell W)) ?_
      (fun _ _ _ _ h => Sum.inl_injective h) ?_).symm.trans (Finset.card_fin _)
    · intro j _
      exact Finset.mem_filter.mpr ⟨(mem _).mpr (.inl ⟨j,rfl⟩),rfl⟩
    · intro a ha
      obtain ⟨ha,d⟩ := Finset.mem_filter.mp ha
      rcases (mem _).mp ha with ⟨j,rfl⟩ | ⟨f,rfl⟩ | ⟨f,rfl⟩
      · exact ⟨j,Finset.mem_univ _,rfl⟩
      · exact absurd d (by change 1 ≠ 2; norm_num)
      · exact absurd d (by change 0 ≠ 2; norm_num)
  rw [zero,one,two]

/-- A pile of polygons pasted into a sphere satisfies Euler's formula. -/
theorem pasted_sphere (hW : W ≠ []) (ne : ∀ w ∈ W, w ≠ []) (e : Pasted W ≃ₜ Chapter01.Globe) :
    euler (nooks W).card (labels W).card W.length = 2 := by
  haveI : T2Space (Pasted W) := e.isEmbedding.t2Space
  rw [← pasted_euler ne]
  refine theorem_5_10 (pasted_complex ne) ⟨⟨.inl ⟨0,List.length_pos_iff.mpr hW⟩,.inl ⟨_,rfl⟩,rfl⟩,?_⟩
    ((Homeomorph.setCongr pasted_fills).trans ((Homeomorph.Set.univ _).trans (e.trans Chapter04.globeCoordinates)))
  rintro _ ⟨a,_,rfl⟩
  exact pile_flat

end
end Kinsey.TopologyOfSurfaces.Chapter05
