import OSearcoid.MetricSpaces.Chapter10.Tietze
import OSearcoid.MetricSpaces.Chapter10.Products
import OSearcoid.MetricSpaces.Chapter03.Graphs
import OSearcoid.MetricSpaces.Chapter03.Midpoints
import OSearcoid.MetricSpaces.Chapter09.Cantor
import OSearcoid.MetricSpaces.Chapter09.Examples
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter10

open Set Filter Metric Function Bornology Chapter02 Chapter03 Chapter06 Chapter07 Chapter09
open Chapter08 (NonnegativeRay)
open scoped Topology
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z] {S : Set X}

theorem extendAlong [CompleteSpace Y] {copy : Z → X} (embedding : Isometry copy)
    (dense : DenseRange copy) {f : Z → Y} (uniform : UniformContinuous f) :
    ∃ g : X → Y, UniformContinuous g ∧ ∀ z, g (copy z) = f z := by
  let lift := embedding.isUniformInducing.isDenseInducing dense
  exact ⟨lift.extend f, uniformContinuous_uniformly_extend embedding.isUniformInducing dense uniform,
    lift.extend_eq uniform.continuous⟩

theorem theorem_10_9_1 [CompleteSpace Y] (dense : Dense S) {f : S → Y}
    (uniform : UniformContinuous f) :
    ∃ g : X → Y, UniformContinuous g ∧ (∀ s : S, g s.val = f s) ∧
      ∀ h : X → Y, Continuous h → (∀ s : S, h s.val = f s) → h = g :=
  ⟨dense.extend f,dense.uniformContinuous_extend uniform,dense.extend_of_ind uniform,
    fun _ continuous agrees => (dense.extend_unique agrees continuous).symm⟩
abbrev UniformExtensionFromDenseSetsIsUniqueEvenAmongContinuousMaps := @theorem_10_9_1

theorem p192_l08 [CompleteSpace Y] {f : S → Y} (uniform : UniformContinuous f) :
    ∃ g : closure S → Y, UniformContinuous g ∧ ∀ s : S, g (inclusion subset_closure s) = f s :=
  extendAlong (show Isometry (inclusion (subset_closure (s := S))) from fun _ _ => rfl)
    ((denseRange_inclusion_iff _).mpr Subset.rfl) uniform
abbrev UniformExtensionToTheClosureOfAnArbitraryDomain := @p192_l08

theorem p192_l29 {f : S → Y} (uniform : UniformContinuous f) {ε : ℝ} (positive : 0 < ε) :
    IsGreatest {r : ℝ | r ∈ Ioc (0 : ℝ) 1 ∧
      ∀ x y, dist x y < r → dist (f x) (f y) < ε}
      (sSup {r : ℝ | r ∈ Ioc (0 : ℝ) 1 ∧ ∀ x y, dist x y < r → dist (f x) (f y) < ε}) := by
  let radii := {r : ℝ | r ∈ Ioc (0 : ℝ) 1 ∧ ∀ x y, dist x y < r → dist (f x) (f y) < ε}
  obtain ⟨δ,radius,controls⟩ := Metric.uniformContinuous_iff.mp uniform ε positive
  have available : min δ 1 ∈ radii := ⟨⟨lt_min radius zero_lt_one,min_le_right _ _⟩,
    fun _ _ small => controls (small.trans_le (min_le_left _ _))⟩
  have bounded : BddAbove radii := ⟨1,fun _ member => member.1.2⟩
  have top := isLUB_csSup (show radii.Nonempty from ⟨_,available⟩) bounded
  refine ⟨⟨⟨available.1.1.trans_le (top.1 available),top.2 (fun _ h => h.1.2)⟩,?_⟩,top.1⟩
  intro x y near
  obtain ⟨r,member,above,_⟩ := top.exists_between near
  exact member.2 x y above
abbrev AMaximumAdmissibleUniformRadiusExistsBelowOne := @p192_l29

def localValues (f : S → Y) (z : X) (r : ℝ) :=
  f '' {s : S | dist s.val z < r/2}

theorem p192_l30 {f : S → Y} {ε r : ℝ}
    (control : ∀ a b, dist a b < r → dist (f a) (f b) < ε) (z : X) :
    ∀ a ∈ closure (localValues f z r), ∀ b ∈ closure (localValues f z r), dist a b ≤ ε := by
  have raw (a : Y) (ha : a ∈ localValues f z r) :
      localValues f z r ⊆ closedBall a ε := by
    obtain ⟨s,hs,rfl⟩ := ha
    rintro _ ⟨t,ht,rfl⟩
    change dist s.val z < r/2 at hs
    change dist t.val z < r/2 at ht
    exact (control t s (show dist t.val s.val < r by linarith [dist_triangle_right t.val s.val z])).le
  intro a ha b hb
  exact closure_minimal (show localValues f z r ⊆ closedBall b ε from fun x hx =>
    (dist_comm x b).trans_le (mem_closedBall.mp (closure_minimal (raw x hx) isClosed_closedBall hb)))
    isClosed_closedBall ha
abbrev ClosingLocalImageSetsKeepsTheSameDiameterBound := @p192_l30

theorem p192_l45 {f : S → Y} (dense : Dense S) {g : X → Y} (regular : Continuous g)
    (agrees : ∀ s : S, g s.val = f s) (z : X) {r : ℝ} (positive : 0 < r) :
    g z ∈ closure (localValues f z r) := by
  refine Metric.mem_closure_iff.mpr fun ε pos => ?_
  obtain ⟨δ,small,control⟩ := Metric.continuous_iff.mp regular z ε pos
  obtain ⟨s,member,near⟩ := Metric.mem_closure_iff.mp (dense z) _ (lt_min small (half_pos positive))
  rw [dist_comm] at near
  exact ⟨g s,⟨⟨s,member⟩,(lt_min_iff.mp near).2,(agrees ⟨s,member⟩).symm⟩,
    (dist_comm _ _).trans_lt (control _ (lt_min_iff.mp near).1)⟩
abbrev EveryContinuousExtensionValueLiesInAllClosedLocalImages := @p192_l45

theorem p192_l46 {f : S → Y} (dense : Dense S) (uniform : UniformContinuous f)
    {g : X → Y} (regular : Continuous g) (agrees : ∀ s : S, g s.val = f s) (z : X) :
    (⋂ r > 0, closure (localValues f z r)) = {g z} := by
  ext y
  rw [mem_iInter₂,mem_singleton_iff]
  refine ⟨fun all => ?_,by rintro rfl r pos; exact p192_l45 dense regular agrees _ pos⟩
  by_contra distinct
  have positive := dist_pos.mpr distinct
  obtain ⟨r,pos,control⟩ := Metric.uniformContinuous_iff.mp uniform _ (half_pos positive)
  exact (half_lt_self positive).not_ge (p192_l30 (f := f) (r := r)
    (fun _ _ near => control near) z y (all r pos) (g z) (p192_l45 dense regular agrees _ pos))
abbrev ClosedImagesOfShrinkingBallsDetermineTheExtensionUniquely := @p192_l46

theorem p305_l06 {g : X → Y} (uniform : UniformContinuous g) (dense : Dense S)
    (a b : X) {ε : ℝ} (positive : 0 < ε) :
    ∃ δ ∈ Ioo (0 : ℝ) (ε/4), ∃ u ∈ S, ∃ v ∈ S, dist a u < δ ∧ dist b v < δ ∧
      dist (g a) (g u) < ε/4 ∧ dist (g b) (g v) < ε/4 := by
  obtain ⟨r,pos,control⟩ := Metric.uniformContinuous_iff.mp uniform _ (show 0 < ε/4 by positivity)
  obtain ⟨δ,small,less⟩ := exists_between (lt_min pos (show 0 < ε/4 by positivity))
  obtain ⟨u,hu,first⟩ := Metric.mem_closure_iff.mp (dense a) δ small
  obtain ⟨v,hv,second⟩ := Metric.mem_closure_iff.mp (dense b) δ small
  exact ⟨δ,⟨small,(lt_min_iff.mp less).2⟩,u,hu,v,hv,first,second,
    control (first.trans (lt_min_iff.mp less).1),control (second.trans (lt_min_iff.mp less).1)⟩
abbrev CommonQuarterToleranceForApproximatingBothEndpoints := @p305_l06

theorem p305_l09 {g : X → Y} {a b u v : X} {ε : ℝ}
    (first : dist a u < ε/4) (second : dist b v < ε/4)
    (firstImage : dist (g a) (g u) < ε/4) (secondImage : dist (g b) (g v) < ε/4)
    (same : dist (g u) (g v) = dist u v) : |dist (g a) (g b) - dist a b| ≤ ε := by
  rw [abs_le]
  constructor <;> linarith [dist_triangle4_right a b u v,dist_triangle4_left a b u v,
    dist_triangle4_right (g a) (g b) (g u) (g v),dist_triangle4_left (g a) (g b) (g u) (g v)]
abbrev FourQuarterErrorsControlDistanceDistortion := @p305_l09

theorem denseIsometry {copy : Z → X} (embedding : Isometry copy) (dense : DenseRange copy)
    {f : Z → Y} (preserves : Isometry f) {g : X → Y} (continuous : Continuous g)
    (agrees : ∀ z, g (copy z) = f z) : Isometry g := by
  apply Isometry.of_dist_eq
  exact dense.induction_on₂ (p := fun a b => dist (g a) (g b) = dist a b)
    (isClosed_eq ((continuous.comp continuous_fst).dist (continuous.comp continuous_snd))
      (continuous_fst.dist continuous_snd))
    (fun a b => by rw [agrees,agrees,preserves.dist_eq,embedding.dist_eq])

theorem exercise_10_14 [CompleteSpace Y] (dense : Dense S) {f : S → Y} (copy : Isometry f) :
    Isometry (dense.extend f) ∧
      ∀ g : X → Y, Continuous g → (∀ s : S, g s.val = f s) → g = dense.extend f :=
  ⟨denseIsometry isometry_subtype_coe dense.denseRange_val copy
    (dense.uniformContinuous_extend copy.uniformContinuous).continuous
    (dense.extend_of_ind copy.uniformContinuous),
    fun _ continuous agrees => (dense.extend_unique agrees continuous).symm⟩
abbrev UniqueContinuousExtensionOfADenseIsometryIsIsometric := @exercise_10_14

abbrev deletedLine := {x : ℝ // x ≠ 0}
def invertNonzero (x : deletedLine) : deletedLine := ⟨x.val⁻¹,inv_ne_zero x.property⟩

theorem example_10_9_2 : Continuous invertNonzero ∧ ¬ UniformContinuous invertNonzero ∧
    ∀ g : ℝ → ℝ, (∀ x ≠ 0, g x = x⁻¹) → ¬ ContinuousAt g 0 := by
  have escapes := example_9_2_2_sequence.2.2.2.2
  refine ⟨(continuous_subtype_val.inv₀ fun x : deletedLine => x.property).subtype_mk _,
    fun uniform => escapes ?_, fun g agrees regular => escapes ?_⟩
  · let includePositive : Ioc (0 : ℝ) 1 → deletedLine := fun x => ⟨x.val,x.property.1.ne'⟩
    have copy : Isometry includePositive := fun _ _ => rfl
    exact (isometry_subtype_coe.uniformContinuous.comp (uniform.comp copy.uniformContinuous)
      ).comp_cauchySeq example_6_8_5.1
  exact ((regular.tendsto.comp example_6_1_7).congr'
    (Eventually.of_forall fun n => agrees _ (reciprocalBounds n).1.ne')).cauchySeq
abbrev ReciprocalIsContinuousButNeitherUniformNorExtendibleAtZero := example_10_9_2

def oscillation (x : Ioi (0 : ℝ)) := Real.sin (1 / x.val)
def oscillationBand (condition : ℝ → Prop) : Set NonnegativeRay :=
  {x | 0 < x.val ∧ condition (Real.sin (1 / x.val))}

theorem recurringBand {condition : ℝ → Prop} {value : ℝ} (bounds : value ∈ Icc (-1 : ℝ) 1)
    (accepted : condition value) :
    (⟨0,mem_Ici.mpr le_rfl⟩ : NonnegativeRay) ∈ closure (oscillationBand condition) := by
  apply Metric.mem_closure_iff.mpr
  intro ε positive
  obtain ⟨n,_,_,above,below,equal⟩ := p297_l21 bounds positive
  refine ⟨⟨_,mem_Ici.mpr above.le⟩,⟨above,(congrArg condition equal).mpr accepted⟩,?_⟩
  change |(0:ℝ) - _| < ε
  simpa only [zero_sub,abs_neg,abs_of_pos above] using below

theorem example_10_9_5 : Continuous oscillation ∧ IsBounded (range oscillation) ∧
    ¬ ∃ g : NonnegativeRay → ℝ, Continuous g ∧
      ∀ x : Ioi (0 : ℝ), g ⟨x.val,mem_Ici.mpr (mem_Ioi.mp x.property).le⟩ = oscillation x := by
  have reciprocalContinuous : Continuous (fun x : Ioi (0 : ℝ) => 1 / x.val) :=
    continuous_const.div continuous_subtype_val (fun x => (mem_Ioi.mp x.property).ne')
  have bounded : range oscillation ⊆ Icc (-1 : ℝ) 1 :=
    range_subset_iff.mpr fun x => ⟨Real.neg_one_le_sin (1 / x.val), Real.sin_le_one (1 / x.val)⟩
  refine ⟨Real.continuous_sin.comp reciprocalContinuous, (isBounded_Icc (-1) 1).subset bounded, ?_⟩
  rintro ⟨g,regular,agrees⟩
  have forces (v : ℝ) (bounds : v ∈ Icc (-1 : ℝ) 1) : g ⟨0,mem_Ici.mpr le_rfl⟩ = v := by
    have constant : oscillationBand (· = v) ⊆ {x | g x = v} := by
      intro x member
      exact (agrees ⟨x.val,mem_Ioi.mpr member.1⟩).trans member.2
    exact closure_minimal constant (isClosed_eq regular continuous_const)
      (recurringBand (condition := (· = v)) bounds rfl)
  linarith [forces 1 (by norm_num),forces (-1) (by norm_num)]
abbrev BoundedContinuousReciprocalSineCannotExtendToTheClosedRay := example_10_9_5

theorem p195_l10 :
    let A := oscillationBand (· ≤ -(1/3))
    let B := oscillationBand (1/3 ≤ ·)
    Disjoint A B ∧ ¬ IsClosed A ∧ ¬ IsClosed B ∧
      infDist (⟨0,mem_Ici.mpr le_rfl⟩ : NonnegativeRay) A +
        infDist ⟨0,mem_Ici.mpr le_rfl⟩ B = 0 := by
  have left := recurringBand (condition := (· ≤ -(1/3))) (value := -1) (by norm_num) (by norm_num)
  have right := recurringBand (condition := (1/3 ≤ ·)) (value := 1) (by norm_num) (by norm_num)
  refine ⟨disjoint_left.mpr fun x hx hy => ?_, fun closed => ?_, fun closed => ?_, ?_⟩
  · linarith [hx.2,hy.2]
  · rw [closed.closure_eq] at left; exact lt_irrefl _ left.1
  · rw [closed.closure_eq] at right; exact lt_irrefl _ right.1
  rw [infDist_zero_of_mem_closure left, infDist_zero_of_mem_closure right,zero_add]
abbrev DisjointOscillationBandsLoseTheirDistanceDenominatorAtZero := p195_l10

theorem example_10_9_6 {f : S → ℝ} (uniform : UniformContinuous f)
    {a b : ℝ} (lower : IsGLB (range f) a) (upper : IsLUB (range f) b) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ x, g x ∈ Icc a b) ∧ ∀ s : S, g s.val = f s := by
  obtain ⟨h,regular,agrees⟩ := p192_l08 uniform
  have dense : DenseRange (inclusion (subset_closure (s := S))) :=
    (denseRange_inclusion_iff _).mpr Subset.rfl
  have values (x : closure S) : h x ∈ Icc a b := by
    refine dense.induction_on x (isClosed_Icc.preimage regular.continuous) fun s => ?_
    rw [agrees]; exact ⟨lower.1 (mem_range_self s),upper.1 (mem_range_self s)⟩
  obtain ⟨_,⟨x,rfl⟩,_⟩ := lower.exists_between (lt_add_one a)
  obtain ⟨g,bounds,same⟩ := ContinuousMap.exists_restrict_eq_forall_mem_of_closed
    (⟨h,regular.continuous⟩ : C(closure S,ℝ)) values
    ⟨f x,lower.1 (mem_range_self x),upper.1 (mem_range_self x)⟩ isClosed_closure
  exact ⟨g,g.continuous,bounds,fun s => (DFunLike.congr_fun same
    (inclusion subset_closure s)).trans (agrees s)⟩
abbrev UniformBoundedRealDataExtendContinuouslyWithTheSameBounds := @example_10_9_6

theorem p195_l23 (X : Type*) [MetricSpace X] :
    CompactSpace X ↔ CompleteSpace X ∧ TotallyBounded (univ : Set X) := by
  rw [← isCompact_univ_iff,isCompact_iff_totallyBounded_isComplete,completeSpace_iff_isComplete_univ,
    and_comm]
abbrev CompactExactlyCompleteAndTotallyBounded := p195_l23

theorem p195_l28 [CompactSpace X] [Nonempty X] :
    ∃ A : Set ℝ, A ⊆ cantorSet ∧ ∃ f : A → X, Bijective f ∧ UniformContinuous f ∧
      ∃ g : closure A → X, UniformContinuous g ∧ (∀ x : A, g (inclusion subset_closure x) = f x) ∧
        (Injective g → IsClosed A) := by
  obtain ⟨A,inside,f,bijection,uniform⟩ :=
    (theorem_9_3_1 (X := X)).mp isCompact_univ.totallyBounded
  obtain ⟨g,regular,agrees⟩ := p192_l08 uniform
  refine ⟨A,inside,f,bijection,uniform,g,regular,agrees,fun injective =>
    isClosed_of_closure_subset fun x hx => ?_⟩
  obtain ⟨s,equal⟩ := bijection.2 (g ⟨x,hx⟩)
  have same := injective ((agrees s).trans equal)
  have sameValue : s.val = x := congrArg Subtype.val same
  rw [← sameValue]
  exact s.property
abbrev ExtendingTheCantorSubsetBijectionLosesInjectivityUnlessClosed := @p195_l28

theorem p195_l35 {A : Set ℝ} (closed : IsClosed A) (present : A.Nonempty) (x : ℝ) :
    x - infDist x A ∈ A ∨ x + infDist x A ∈ A := by
  obtain ⟨y,member,near⟩ := closed.exists_infDist_eq_dist present x
  rw [near,Real.dist_eq]
  rcases le_total y x with before | after
  · left; rwa [abs_of_nonneg (sub_nonneg.mpr before),sub_sub_cancel]
  right; rwa [abs_of_nonpos (sub_nonpos.mpr after),show x + -(x-y) = y by ring]
abbrev OnlyLeftAndRightClearanceOffsetsCanBeClosest := @p195_l35

theorem p195_l39 {A : Set ℝ} (inside : A ⊆ cantorSet) {x : ℝ} (member : x ∈ cantorSet)
    (outside : x ∉ A) (left : x-infDist x A ∈ A) (right : x+infDist x A ∈ A) : ReducedThird x := by
  have different : x-infDist x A ≠ x+infDist x A := by
    intro same
    rw [show x-infDist x A = x by linarith] at left
    contradiction
  exact (show x ∈ cantorSet ∩ {t | ReducedThird t} by
    rw [← exercise_3_9]; exact ⟨member,_,inside left,_,inside right,different,by ring⟩).2
abbrev ADoubleNearestPointInTheCantorSetForcesATriadicGridPoint := @p195_l39

theorem p195_l33 {A : Set ℝ} (inside : A ⊆ cantorSet) (closed : IsClosed A)
    (present : A.Nonempty) {f : A → Y} (regular : Continuous f) :
    ∃ g : cantorSet → Y, UniformContinuous g ∧ ∀ a : A, g (inclusion inside a) = f a := by
  letI : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  let code := cantorSetHomeomorphNatToBool
  let decode := (Subtype.val : cantorSet → ℝ) ∘ code.symm
  have continuous : Continuous decode := continuous_subtype_val.comp code.symm.continuous
  have inverse (a : A) : decode (code (inclusion inside a)) = a.val := by simp [decode]
  obtain ⟨a,member⟩ := present
  have inhabited : (decode ⁻¹' A).Nonempty :=
    ⟨code (inclusion inside ⟨a,member⟩),by rw [mem_preimage,inverse]; exact member⟩
  obtain ⟨retract,fixed,onto,smooth⟩ :=
    PiNat.exists_retraction_of_isClosed (closed.preimage continuous) inhabited
  let choose : cantorSet → A := fun x =>
    ⟨decode (retract (code x)),show retract (code x) ∈ decode ⁻¹' A by
      rw [← onto]; exact mem_range_self _⟩
  have lift : Continuous choose := (continuous.comp (smooth.comp code.continuous)).subtype_mk _
  refine ⟨f ∘ choose,CompactSpace.uniformContinuous_of_continuous (regular.comp lift),fun x =>
    congrArg f (Subtype.ext ?_)⟩
  change decode (retract (code (inclusion inside x))) = x.val
  rw [fixed _ (by rw [mem_preimage,inverse]; exact x.property),inverse]
abbrev ContinuousDataOnANonemptyClosedCantorPartExtendUniformly := @p195_l33

theorem example_10_9_7 (X : Type*) [MetricSpace X] [Nonempty X] [CompactSpace X] :
    ∃ f : cantorSet → X, UniformContinuous f ∧ Surjective f := by
  letI : CompactSpace cantorSet := isCompact_iff_compactSpace.mp isCompact_cantorSet
  obtain ⟨map,continuous,onto⟩ := exists_nat_bool_continuous_surjective_of_compact X
  exact ⟨map ∘ cantorSetHomeomorphNatToBool,
    CompactSpace.uniformContinuous_of_continuous (continuous.comp cantorSetHomeomorphNatToBool.continuous),
    onto.comp cantorSetHomeomorphNatToBool.surjective⟩
abbrev EveryNonemptyCompactMetricSpaceIsAUniformImageOfTheCantorSet := example_10_9_7

end OSearcoid.MetricSpaces.Chapter10
