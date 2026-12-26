import Wilansky.TopologyForAnalysis.Chapter08.Disk
import Wilansky.TopologyForAnalysis.Chapter08.SphereExamples
import Wilansky.TopologyForAnalysis.Chapter06.Gluing
import Wilansky.TopologyForAnalysis.Chapter05.ConvexDomains
import Wilansky.TopologyForAnalysis.Chapter04.FiniteSpaces

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology OnePoint Chapter05 Chapter06

theorem problem_8_1_122 (x : ℝ) :
    Nonempty (NoPointExtension x ≃ₜ OnePoint (ℝ ⊕ ℝ)) := by
  obtain ⟨split,apart,⟨left⟩,⟨right⟩⟩ := p086_l33 x
  let l := (Subtype.val : Iio x → ℝ) ∘ left
  let r := (Subtype.val : Ioi x → ℝ) ∘ right
  let arms := Sum.elim l r
  have embedding : IsOpenEmbedding arms := by
    apply isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    refine ⟨(continuous_subtype_val.comp left.continuous).sumElim
      (continuous_subtype_val.comp right.continuous),?_,
      (isOpen_Iio.isOpenMap_subtype_val.comp left.isOpenMap).sumElim
        (isOpen_Ioi.isOpenMap_subtype_val.comp right.isOpenMap)⟩
    rintro (a|a) (b|b) same
    · exact congrArg Sum.inl (left.injective (Subtype.ext same))
    · exact (disjoint_left.mp apart (left a).property
        ((show (left a).val = (right b).val from same).symm ▸ (right b).property)).elim
    · exact (disjoint_left.mp apart (left b).property
        ((show (right a).val = (left b).val from same) ▸ (right a).property)).elim
    · exact congrArg Sum.inr (right.injective (Subtype.ext same))
  have covers : range arms = {x}ᶜ := by
    rw [split]
    ext t
    constructor
    · rintro ⟨a|b,rfl⟩
      · exact .inl (left a).property
      · exact .inr (right b).property
    · rintro (below|above)
      · exact ⟨.inl (left.symm ⟨t,below⟩),congrArg Subtype.val (left.apply_symm_apply _)⟩
      · exact ⟨.inr (right.symm ⟨t,above⟩),congrArg Subtype.val (right.apply_symm_apply _)⟩
  exact ⟨(embedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr covers)).symm.onePointCongr⟩
abbrev FigureEightAsTwoLinesWithSharedInfinity := problem_8_1_122

abbrev interiorSegment := Ioo (0 : ℝ) 1
def segmentIn : interiorSegment → unitInterval := inclusion Ioo_subset_Icc_self
def circleIn := wrap ∘ segmentIn

theorem example_8_4_1_interval : HausdorffCompactification segmentIn :=
  ⟨⟨inferInstance,IsEmbedding.inclusion Ioo_subset_Icc_self,
    (denseRange_inclusion_iff Ioo_subset_Icc_self).mpr (closure_Ioo zero_ne_one).ge⟩,inferInstance⟩
abbrev ClosedSegmentCompactifiesInterior := example_8_4_1_interval

theorem example_8_4_1_circle : HausdorffCompactification circleIn ∧
    range circleIn = {wrap 0}ᶜ := by
  have dense : DenseRange circleIn :=
    wrapOnto.denseRange.comp example_8_4_1_interval.1.2.2 wrapContinuous
  refine ⟨⟨⟨inferInstance,p123_l48.isEmbedding,dense⟩,inferInstance⟩,?_⟩
  ext z
  constructor
  · rintro ⟨x,rfl⟩ same
    have equal : (⟨x.val,Ioo_subset_Ico_self x.property⟩ : Ico (0 : ℝ) 1) =
        ⟨0,le_rfl,zero_lt_one⟩ := wrapHalfBijective.1 same
    exact x.property.1.ne' (congrArg Subtype.val equal)
  · intro outside
    obtain ⟨x,rfl⟩ := wrapHalfBijective.2 z
    have positive : 0 < x.val := x.property.1.lt_of_ne fun equal =>
      outside (congrArg wrap (Subtype.ext equal.symm))
    exact ⟨⟨x,positive,x.property.2⟩,rfl⟩
abbrev CircleCompactifiesSegmentByWrapping := example_8_4_1_circle

private theorem sameSeam : wrap 1 = wrap 0 := by
  change AddCircle.homeomorphCircle one_ne_zero ((1 : ℝ) : AddCircle (1 : ℝ)) =
    AddCircle.homeomorphCircle one_ne_zero ((0 : ℝ) : AddCircle (1 : ℝ))
  rw [AddCircle.coe_period,AddCircle.coe_zero]

private theorem cannotUnwrap (h : Circle → unitInterval) (regular : Continuous h)
    (agrees : h ∘ circleIn = segmentIn) : False := by
  have inverse : h ∘ wrap = id :=
    example_8_4_1_interval.1.2.2.equalizer (regular.comp wrapContinuous) continuous_id agrees
  exact (one_ne_zero : (1 : unitInterval) ≠ 0)
    ((congrFun inverse 1).symm.trans ((congrArg h sameSeam).trans (congrFun inverse 0)))

theorem example_8_4_1 : Dominates segmentIn circleIn ∧ ¬ Dominates circleIn segmentIn := by
  refine ⟨⟨⟨wrap,wrapContinuous⟩,wrapOnto,rfl⟩,?_⟩
  rintro ⟨h,_,agrees⟩
  exact cannotUnwrap h h.continuous agrees
abbrev SegmentStrictlyDominatesWrappedCircle := example_8_4_1

theorem problem_8_1_5_hint :
    let j := inclusion (Ioo_subset_Ico_self : interiorSegment ⊆ Ico (0 : ℝ) 1)
    ¬ Continuous (OnePoint.map j) := by
  intro j regular
  let half := inclusion (Ico_subset_Icc_self : Ico (0 : ℝ) 1 ⊆ unitInterval)
  have covers : range half = {1}ᶜ := by
    ext p
    constructor
    · rintro ⟨t,rfl⟩ hit
      exact t.property.2.ne (congrArg Subtype.val (show half t = 1 from hit))
    · intro different
      exact ⟨⟨p.val,p.property.1,p.property.2.lt_of_ne fun same =>
        different (Subtype.ext same)⟩,rfl⟩
  let interval := equivOfIsEmbeddingOfRangeEq 1 half (IsEmbedding.inclusion _) covers
  let circle := equivOfIsEmbeddingOfRangeEq (wrap 0) circleIn
    example_8_4_1_circle.1.1.2.1 example_8_4_1_circle.2
  apply cannotUnwrap (interval ∘ OnePoint.map j ∘ circle.symm)
    (interval.continuous.comp (regular.comp circle.symm.continuous))
  funext t
  change interval (OnePoint.map j (circle.symm (circle ↑t))) = _
  rw [circle.symm_apply_apply]
  rfl
abbrev SegmentInclusionFailsAtInfinity := problem_8_1_5_hint

theorem problem_8_1_101_hint :
    let inverse := (Equiv.ofBijective wrapHalf wrapHalfBijective).symm
    ContinuousOn inverse {wrap 0}ᶜ ∧ ¬ ContinuousAt inverse (wrap 0) := by
  intro inverse
  have agrees (t : interiorSegment) : inverse (circleIn t) = inclusion Ioo_subset_Ico_self t :=
    (Equiv.ofBijective wrapHalf wrapHalfBijective).symm_apply_apply (inclusion Ioo_subset_Ico_self t)
  have regular (t : interiorSegment) : ContinuousAt inverse (circleIn t) := by
    have chart : IsOpenEmbedding circleIn := p123_l48
    apply chart.continuousAt_iff.mp
    rw [show inverse ∘ circleIn = _ from funext agrees]
    exact (continuous_subtype_val.subtype_mk _).continuousAt
  have away (z : Circle) (different : z ≠ wrap 0) : ContinuousAt inverse z := by
    obtain ⟨t,rfl⟩ := (show z ∈ range circleIn by rw [example_8_4_1_circle.2]; exact different)
    exact regular t
  refine ⟨fun z different => (away z different).continuousWithinAt,fun atSeam => ?_⟩
  have cont : Continuous inverse := continuous_iff_continuousAt.mpr fun z =>
    (eq_or_ne z (wrap 0)).elim (fun same => same.symm ▸ atSeam) (away z)
  let half := inclusion (Ico_subset_Icc_self : Ico (0 : ℝ) 1 ⊆ unitInterval)
  exact cannotUnwrap (half ∘ inverse) ((continuous_subtype_val.subtype_mk _).comp cont)
    (funext fun t => congrArg half (agrees t))
abbrev InverseOfHalfOpenWrappingFailsOnlyAtSeam := problem_8_1_101_hint

theorem example_8_4_2 {A Y Z : Type*} [TopologicalSpace A] [TopologicalSpace Y]
    [TopologicalSpace Z] {i : A → Y} {j : A → Z}
    (left : HausdorffCompactification i) (right : HausdorffCompactification j)
    (comparison : Dominates i j) :
    ∃ h : C(Y,Z), (∀ x, h (i x) = j x) ∧ h '' (range i)ᶜ = (range j)ᶜ := by
  haveI := left.2
  obtain ⟨h,onto,agrees⟩ := comparison
  exact ⟨h,congrFun agrees,p172_l43 left.1 right.1 h onto agrees⟩
abbrev CommonDenseCopyFixedAndRemaindersCovered := @example_8_4_2

theorem example_8_4_3_one :
    HausdorffCompactification (circleIn ∘ openSegmentLine.symm) ∧
      (range (circleIn ∘ openSegmentLine.symm))ᶜ = {wrap 0} := by
  obtain ⟨⟨⟨compact,embedding,dense⟩,separated⟩,image⟩ := example_8_4_1_circle
  have same : range (circleIn ∘ openSegmentLine.symm) = range circleIn := by
    rw [range_comp,openSegmentLine.symm.surjective.range_eq,image_univ]
  refine ⟨⟨⟨compact,embedding.comp openSegmentLine.symm.isEmbedding,?_⟩,separated⟩,?_⟩
  · rw [DenseRange,same]; exact dense
  · rw [same,image,compl_compl]
abbrev LineHasOnePointCircleCompactification := example_8_4_3_one

theorem problem_8_2_101_curve :
    ¬ ∃ f : Circle → ℝ × ℝ, IsEmbedding f ∧
      range f = range (fun x => (RationalCoordinate 1 x,RationalCoordinate 2 x)) := by
  let pair (t : ℝ) := (RationalCoordinate 1 t,RationalCoordinate 2 t)
  rintro ⟨f,embedding,image⟩
  obtain ⟨pole,origin⟩ := (show pair 0 ∈ range f by rw [image]; exact mem_range_self _)
  let rotate := Homeomorph.mulLeft (pole * (wrap 0)⁻¹)
  have sends : rotate (wrap 0) = pole := inv_mul_cancel_right _ _
  let path := f ∘ rotate ∘ circleIn ∘ openSegmentLine.symm
  have connected : IsPreconnected (Prod.fst '' range path) :=
    (isPreconnected_range (embedding.continuous.comp (rotate.continuous.comp
      example_8_4_3_one.1.1.2.1.continuous))).image Prod.fst continuous_fst.continuousOn
  have covers (t : ℝ) (away : t ≠ 0) : RationalCoordinate 1 t ∈ Prod.fst '' range path := by
    obtain ⟨p,matchPoint⟩ := (show pair t ∈ range f by rw [image]; exact mem_range_self _)
    have different : rotate.symm p ≠ wrap 0 := by
      intro same
      have atPole : p = pole := (rotate.apply_symm_apply p).symm.trans
        ((congrArg rotate same).trans sends)
      exact away (problem_8_2_101_injective (matchPoint.symm.trans ((congrArg f atPole).trans origin)))
    obtain ⟨x,atPoint⟩ := (show rotate.symm p ∈ range circleIn by
      rw [example_8_4_1_circle.2]; exact different)
    refine ⟨pair t,⟨openSegmentLine x,?_⟩,rfl⟩
    simp only [path,Function.comp_apply,Homeomorph.symm_apply_apply,atPoint,
      Homeomorph.apply_symm_apply,matchPoint]
  have middle : (0 : ℝ) ∈ Prod.fst '' range path :=
    connected.ordConnected.out (covers (-1) (by norm_num)) (covers 1 one_ne_zero)
      (by constructor <;> norm_num [RationalCoordinate,problem_8_2_101_def])
  obtain ⟨_,⟨x,rfl⟩,vanishes⟩ := middle
  obtain ⟨t,equal⟩ := (show path x ∈ range pair from image ▸ mem_range_self
    (f := f) (rotate (circleIn (openSegmentLine.symm x))))
  have zero : t = 0 := by
    have division : t / (1 + t^2) = 0 := by
      simpa [pair,RationalCoordinate,problem_8_2_101_def] using
        (congrArg Prod.fst equal).trans vanishes
    exact (div_eq_zero_iff.mp division).resolve_right (by positivity)
  subst t
  have reaches : circleIn (openSegmentLine.symm x) = wrap 0 :=
    rotate.injective ((embedding.injective (equal.symm.trans origin.symm)).trans sends.symm)
  have forbidden : wrap 0 ∈ range circleIn := ⟨_,reaches⟩
  rw [example_8_4_1_circle.2] at forbidden
  exact forbidden rfl
abbrev RationalCoordinateImageIsNotASimpleClosedCurve := problem_8_2_101_curve

theorem example_8_4_3_two :
    HausdorffCompactification (segmentIn ∘ openSegmentLine.symm) ∧
      (range (segmentIn ∘ openSegmentLine.symm))ᶜ = {0,1} := by
  obtain ⟨⟨compact,embedding,dense⟩,separated⟩ := example_8_4_1_interval
  have same : range (segmentIn ∘ openSegmentLine.symm) = range segmentIn := by
    rw [range_comp,openSegmentLine.symm.surjective.range_eq,image_univ]
  refine ⟨⟨⟨compact,embedding.comp openSegmentLine.symm.isEmbedding,?_⟩,separated⟩,?_⟩
  · rw [DenseRange,same]; exact dense
  rw [same]
  ext t
  constructor
  · intro outside
    by_cases zero : t = 0
    · exact .inl zero
    by_cases one : t = 1
    · exact .inr one
    exact (outside ⟨⟨t,t.property.1.lt_of_ne (fun equal => zero (Subtype.ext equal.symm)),
      t.property.2.lt_of_ne (fun equal => one (Subtype.ext equal))⟩,rfl⟩).elim
  · rintro ends ⟨s,rfl⟩
    rcases ends with first | last
    · exact s.property.1.ne' (congrArg Subtype.val first)
    · exact s.property.2.ne (congrArg Subtype.val last)
abbrev LineHasTwoPointSegmentCompactification := example_8_4_3_two

theorem example_8_4_3_three {Y : Type*} [TopologicalSpace Y] {e : ℝ → Y}
    (extension : HausdorffCompactification e) (a b c : Y)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : (range e)ᶜ ≠ {a,b,c} := by
  intro remainder
  obtain ⟨⟨compact,embedding,dense⟩,separated⟩ := extension
  obtain ⟨U,around,pairwise⟩ := Chapter04.problem_4_1_101 a b c
  have abApart := pairwise (show a ∈ ({a,b,c} : Set Y) by simp) (by simp) ab
  have acApart := pairwise (show a ∈ ({a,b,c} : Set Y) by simp) (by simp) ac
  have bcApart := pairwise (show b ∈ ({a,b,c} : Set Y) by simp) (by simp) bc
  let V := U a ∪ (U b ∪ U c)
  have opened : IsOpen V := (around a).2.union ((around b).2.union (around c).2)
  have contains : (range e)ᶜ ⊆ V := by
    rw [remainder]
    rintro y (rfl | rfl | rfl)
    · exact .inl (around _).1
    · exact .inr (.inl (around _).1)
    · exact .inr (.inr (around _).1)
  have bounded : IsCompact (e ⁻¹' Vᶜ) := by
    rw [embedding.isCompact_iff,image_preimage_eq_of_subset
      (compl_subset_comm.mp contains)]
    exact opened.isClosed_compl.isCompact
  obtain ⟨l,low⟩ := bounded.bddBelow
  obtain ⟨r,high⟩ := bounded.bddAbove
  have tails (S : Set ℝ) (connected : IsPreconnected S) (inside : e '' S ⊆ V) :
      e '' S ⊆ U a ∨ e '' S ⊆ U b ∨ e '' S ⊆ U c := by
    have image := connected.image e embedding.continuous.continuousOn
    rcases image.subset_or_subset (around a).2 ((around b).2.union (around c).2)
        (disjoint_union_right.mpr ⟨abApart,acApart⟩) inside with first | rest
    · exact .inl first
    exact .inr (image.subset_or_subset (around b).2 (around c).2 bcApart rest)
  have left := tails (Iio l) isPreconnected_Iio (by
    rintro _ ⟨x,below,rfl⟩; exact Classical.byContradiction fun missing => (show x < l from below).not_ge
      (low (show x ∈ e ⁻¹' Vᶜ from missing)))
  have right := tails (Ioi r) isPreconnected_Ioi (by
    rintro _ ⟨x,above,rfl⟩; exact Classical.byContradiction fun missing => (show r < x from above).not_ge
      (high (show x ∈ e ⁻¹' Vᶜ from missing)))
  have meets (y : Y) (member : y ∈ ({a,b,c} : Set Y)) :
      ((e '' Iio l) ∩ U y).Nonempty ∨ ((e '' Ioi r) ∩ U y).Nonempty := by
    have outside : y ∉ range e := by rw [← remainder] at member; exact member
    have near := ((isCompact_Icc (a := l) (b := r)).image embedding.continuous).isClosed
      |>.isOpen_compl.mem_nhds (show y ∉ e '' Icc l r from
        fun hit => outside (image_subset_range _ _ hit))
    obtain ⟨_,⟨hit,miss⟩,x,rfl⟩ := mem_closure_iff_nhds.mp (dense y) _
      (Filter.inter_mem ((around y).2.mem_nhds (around y).1) near)
    rcases lt_or_ge x l with below | above
    · exact .inl ⟨_,mem_image_of_mem _ below,hit⟩
    exact .inr ⟨_,mem_image_of_mem _ (lt_of_not_ge fun before =>
      miss (mem_image_of_mem _ (show x ∈ Icc l r from ⟨above,before⟩))),hit⟩
  have missed (y : Y) (member : y ∈ ({a,b,c} : Set Y)) (u v : Y)
      (leftIn : e '' Iio l ⊆ U u) (rightIn : e '' Ioi r ⊆ U v)
      (first : Disjoint (U u) (U y)) (second : Disjoint (U v) (U y)) : False := by
    rcases meets y member with ⟨_,h,k⟩ | ⟨_,h,k⟩
    · exact disjoint_left.mp first (leftIn h) k
    · exact disjoint_left.mp second (rightIn h) k
  rcases left with first | first | first <;> rcases right with second | second | second
  · exact missed b (by simp) a a first second abApart abApart
  · exact missed c (by simp) a b first second acApart bcApart
  · exact missed b (by simp) a c first second abApart bcApart.symm
  · exact missed c (by simp) b a first second bcApart acApart
  · exact missed a (by simp) b b first second abApart.symm abApart.symm
  · exact missed a (by simp) b c first second abApart.symm acApart.symm
  · exact missed b (by simp) c a first second bcApart.symm abApart
  · exact missed a (by simp) c b first second acApart.symm abApart.symm
  · exact missed a (by simp) c c first second acApart.symm acApart.symm
abbrev LineHasNoThreePointHausdorffCompactification := @example_8_4_3_three

end Wilansky.TopologyForAnalysis.Chapter08
