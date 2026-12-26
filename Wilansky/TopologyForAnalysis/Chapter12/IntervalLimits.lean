import Wilansky.TopologyForAnalysis.Chapter12.CauchyProducts
import Wilansky.TopologyForAnalysis.Chapter12.CompleteQuotients
import Wilansky.TopologyForAnalysis.Chapter12.GroupCompletion
import Wilansky.TopologyForAnalysis.Chapter02.NaturalSpaces
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Topology Filter Chapter02

def plateau : IntervalMaps where
  toFun x := ⟨min (2*x.val) 1,le_min (by have := x.property.1; positivity) zero_le_one,
    min_le_right _ _⟩
  continuous_toFun := by fun_prop

def ascending := {f : IntervalGroup | Monotone f}
def fixedEnds := {f : IntervalMaps | f 0 = 0 ∧ f 1 = 1}
theorem problem_12_2_102_endpoints :
    Continuous (fun f : IntervalMaps => (f 0).val) ∧
    Continuous (fun f : IntervalMaps => (f 1).val - 1) ∧ IsClosed fixedEnds :=
  ⟨by fun_prop,by fun_prop,(isClosed_eq (by fun_prop) continuous_const).inter
    (isClosed_eq (by fun_prop) continuous_const)⟩
abbrev ClosedEndpointConditions := problem_12_2_102_endpoints -- 278:35-38

private theorem ascendingIso (f : IntervalMaps) (ends : f ∈ fixedEnds)
    (strict : StrictMono f) : ∃ g ∈ ascending, asMap g = f := by
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨x,_,equal⟩ := intermediate_value_Icc (zero_le_one : (0 : unitInterval) ≤ 1)
      f.continuous.continuousOn (show y ∈ Icc (f 0) (f 1) by
        rw [ends.1,ends.2]; exact ⟨bot_le,le_top⟩)
    exact ⟨x,equal⟩
  let e := StrictMono.orderIsoOfSurjective f strict onto
  exact ⟨e.toHomeomorph,e.monotone,ContinuousMap.ext fun x => by simp [e,asMap]⟩

theorem problem_12_2_102_strict :
    asMap '' ascending = {f ∈ fixedEnds | StrictMono f} := by
  ext f
  constructor
  · rintro ⟨g,monotone,rfl⟩
    have increasing : Monotone g := monotone
    refine ⟨⟨le_antisymm ?_ bot_le,le_antisymm le_top ?_⟩,increasing.strictMono_of_injective g.injective⟩
    · simpa [asMap] using increasing (show (0 : unitInterval) ≤ g.symm 0 from bot_le)
    simpa [asMap] using increasing (show g.symm 1 ≤ (1 : unitInterval) from le_top)
  exact fun hit => ascendingIso f hit.1 hit.2
abbrev IncreasingHomeomorphismsByStrictOrder := problem_12_2_102_strict -- 278:38-40

theorem problem_12_2_102_closure :
    closure (asMap '' ascending) = {f ∈ fixedEnds | Monotone f} := by
  apply Subset.antisymm
  · apply closure_minimal
    · rw [problem_12_2_102_strict]
      exact fun _ hit => ⟨hit.1,hit.2.monotone⟩
    exact problem_12_2_102_endpoints.2.2.inter
      (isClosed_monotone.preimage (continuous_pi fun x => continuous_eval_const x))
  rintro f ⟨ends,monotone⟩
  apply Metric.mem_closure_iff.mpr
  intro ε positive
  obtain ⟨a,pos,small⟩ := exists_between (lt_min positive zero_lt_one)
  have upper := (lt_min_iff.mp small).2
  let g : IntervalMaps := {
    toFun := fun x => ⟨(1-a)*(f x).val+a*x.val,by
      have := (f x).property.1
      have := x.property.1
      constructor
      · exact add_nonneg (mul_nonneg (by linarith) (f x).property.1) (mul_nonneg pos.le x.property.1)
      nlinarith [(f x).property.2,x.property.2]⟩
    continuous_toFun := by fun_prop }
  have strict : StrictMono g := by
    intro x y before
    change (1-a)*(f x).val+a*x.val < (1-a)*(f y).val+a*y.val
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (monotone before.le) (by linarith))
      (mul_lt_mul_of_pos_left before pos)
  have boundary : g ∈ fixedEnds := by
    constructor <;> apply Subtype.ext <;> simp [g,ends.1,ends.2]
  refine ⟨g,ascendingIso _ boundary strict,ContinuousMap.dist_lt_of_nonempty fun x => ?_⟩
  change dist (f x).val ((1-a)*(f x).val+a*x.val) < ε
  rw [Real.dist_eq,abs_lt]
  have bound := (lt_min_iff.mp small).1
  constructor <;> nlinarith [(f x).property.1,(f x).property.2,x.property.1,x.property.2]
abbrev IncreasingLimitsAreWeaklyMonotone := problem_12_2_102_closure -- 278:38-40

theorem problem_12_2_1 : plateau ∈ closure (range asMap) \ range asMap := by
  constructor
  · apply closure_mono (image_subset_range asMap ascending)
    rw [problem_12_2_102_closure]
    refine ⟨⟨?_,?_⟩,?_⟩
    · apply Subtype.ext; norm_num [plateau]
    · apply Subtype.ext; norm_num [plateau]
    intro x y ordered
    change min (2*x.val) 1 ≤ min (2*y.val) 1
    exact min_le_min (mul_le_mul_of_nonneg_left (show x.val ≤ y.val from ordered) zero_le_two) le_rfl
  rintro ⟨g,equal⟩
  let half : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  have collapsed : asMap g half = asMap g 1 := by
    rw [equal]
    apply Subtype.ext
    norm_num [plateau,half]
  have impossible := congrArg Subtype.val (g.injective collapsed)
  norm_num [half] at impossible
abbrev PlateauIsUniformLimitButNotInvertible := problem_12_2_1 -- 277:62-278:18

abbrev forwardUniformity := UniformSpace.comap asMap inferInstance
abbrev reverseUniformity := UniformSpace.comap (fun g : IntervalGroup => asMap g⁻¹) inferInstance

theorem example_12_2_3_right : ¬ @CompleteSpace IntervalGroup forwardUniformity := by
  letI : UniformSpace IntervalGroup := forwardUniformity
  have induced : @IsUniformInducing IntervalGroup IntervalMaps forwardUniformity _ asMap := ⟨rfl⟩
  intro complete
  have closed := ((completeSpace_iff_isComplete_range induced).mp complete).isClosed
  exact problem_12_2_1.2 (closed.closure_eq ▸ problem_12_2_1.1)
abbrev ForwardUniformLimitCanEscapeHomeomorphisms := example_12_2_3_right -- 275:20-27
theorem example_12_2_3_both :
    @CompleteSpace IntervalGroup (reverseUniformity ⊓ forwardUniformity) := by
  rw [inf_comm]
  exact problem_12_2_104
abbrev HomeomorphismsCompleteInBothDirections := example_12_2_3_both -- 275:27-45
theorem example_12_2_3 : reverseUniformity ≠ forwardUniformity := by
  intro equal
  have complete := example_12_2_3_both
  rw [equal,inf_idem] at complete
  exact example_12_2_3_right complete
abbrev IntervalHomeomorphismUniformitiesDiffer := example_12_2_3 -- 275:13-20
theorem problem_12_2_4_converse :
    @CompleteSpace IntervalGroup (reverseUniformity ⊓ forwardUniformity) ∧
      ¬ @CompleteSpace IntervalGroup reverseUniformity := by
  refine ⟨example_12_2_3_both,fun complete => example_12_2_3_right ?_⟩
  have inducing : @IsUniformInducing IntervalGroup IntervalGroup
      forwardUniformity reverseUniformity Inv.inv := by
    apply (@isUniformInducing_iff_uniformSpace IntervalGroup IntervalGroup
      forwardUniformity reverseUniformity Inv.inv).mpr
    have cancel : (fun g : IntervalGroup => asMap g⁻¹) ∘ Inv.inv = asMap :=
      funext fun g => congrArg asMap (inv_inv g)
    rw [reverseUniformity,forwardUniformity,← UniformSpace.comap_comap,cancel]
  exact (@IsUniformInducing.completeSpace_congr IntervalGroup IntervalGroup
    forwardUniformity reverseUniformity Inv.inv inducing inv_surjective).mpr complete
abbrev BilateralCompletenessNeedNotImplyLeftCompleteness := problem_12_2_4_converse -- 278:24-25
theorem problem_12_2_6 :
    ¬ ∀ F : Filter IntervalGroup,
      @Cauchy IntervalGroup reverseUniformity F ↔ @Cauchy IntervalGroup forwardUniformity F := by
  intro same
  apply problem_12_2_4_converse.2
  refine @CompleteSpace.mk IntervalGroup reverseUniformity (fun {F} small => ?_)
  have both : @Cauchy IntervalGroup (reverseUniformity ⊓ forwardUniformity) F :=
    cauchy_inf_uniformSpace.mpr ⟨small,(same F).mp small⟩
  obtain ⟨g,limit⟩ := @CompleteSpace.complete IntervalGroup (reverseUniformity ⊓ forwardUniformity)
    example_12_2_3_both F both
  refine ⟨g,limit.trans ?_⟩
  exact nhds_mono (show (reverseUniformity ⊓ forwardUniformity).toTopologicalSpace ≤
      reverseUniformity.toTopologicalSpace from UniformSpace.toTopologicalSpace_mono inf_le_left)
abbrev OneSidedCauchyClassesDifferOnHomeomorphisms := problem_12_2_6 -- 278:29

def perturbed (n : ℕ) (x : ℝ) := min (2*x) 1 - reciprocal n * (x*(1-x))

private theorem increasingPerturbation (n : ℕ) :
    StrictMonoOn (perturbed n) (Icc (0 : ℝ) 1) := by
  have positive := reciprocalPositive n
  have bound : reciprocal n ≤ 1 := by
    simpa [reciprocal] using reciprocalDecreases.antitone (Nat.zero_le n)
  have first (x y : ℝ) (lower : 0 ≤ x) (upper : y ≤ 1/2) (before : x < y) :
      perturbed n x < perturbed n y := by
    unfold perturbed
    rw [min_eq_left (by linarith : 2*x ≤ 1),min_eq_left (by linarith : 2*y ≤ 1)]
    have slope : 0 < 2 - reciprocal n + reciprocal n*(x+y) :=
      add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg positive.le (by linarith))
    nlinarith [mul_pos (sub_pos.mpr before) slope]
  have second (x y : ℝ) (lower : 1/2 ≤ x) (before : x < y) :
      perturbed n x < perturbed n y := by
    unfold perturbed
    rw [min_eq_right (by linarith : 1 ≤ 2*x),min_eq_right (by linarith : 1 ≤ 2*y)]
    nlinarith [mul_pos positive (mul_pos (sub_pos.mpr before) (show 0 < x+y-1 by linarith))]
  intro x inside y _ before
  rcases le_or_gt y (1/2) with small | large
  · exact first x y inside.1 small before
  rcases le_or_gt (1/2) x with high | low
  · exact second x y high before
  exact (first x _ inside.1 le_rfl low).trans (second _ y le_rfl large)

theorem problem_12_2_1_hint :
    ∃ sequence : ℕ → IntervalGroup,
      (∀ n x, (sequence n x).val = perturbed n x.val) ∧
      Tendsto (fun n => asMap (sequence n)) atTop (𝓝 plateau) := by
  have models (n : ℕ) : ∃ g : IntervalGroup, ∀ x, (g x).val = perturbed n x.val := by
    have zero : perturbed n 0 = 0 := by norm_num [perturbed]
    have one : perturbed n 1 = 1 := by norm_num [perturbed]
    have increasing := increasingPerturbation n
    let f : IntervalMaps := {
      toFun := fun x => ⟨perturbed n x.val,
        zero ▸ increasing.monotoneOn (left_mem_Icc.mpr zero_le_one) x.property x.property.1,
        one ▸ increasing.monotoneOn x.property (right_mem_Icc.mpr zero_le_one) x.property.2⟩
      continuous_toFun := by unfold perturbed; fun_prop }
    have ends : f ∈ fixedEnds := ⟨Subtype.ext zero,Subtype.ext one⟩
    obtain ⟨g,_,equal⟩ := ascendingIso f ends (fun x y before =>
      increasing x.property y.property before)
    exact ⟨g,fun x => congrArg Subtype.val (DFunLike.congr_fun equal x)⟩
  choose sequence value using models
  refine ⟨sequence,value,Metric.tendsto_nhds.mpr fun ε positive => ?_⟩
  obtain ⟨start,small⟩ := smallReciprocal positive
  filter_upwards [eventually_ge_atTop start] with n large
  apply ContinuousMap.dist_lt_of_nonempty
  intro x
  change dist (sequence n x).val (min (2*x.val) 1) < ε
  rw [value,perturbed,Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,
    abs_of_nonneg (mul_nonneg (reciprocalPositive n).le
      (mul_nonneg x.property.1 (sub_nonneg.mpr x.property.2)))]
  have bound : x.val * (1-x.val) ≤ 1 :=
    (mul_le_of_le_one_right x.property.1 (sub_le_self _ x.property.1)).trans x.property.2
  exact (mul_le_of_le_one_right (reciprocalPositive n).le bound).trans_lt
    ((reciprocalDecreases.antitone large).trans_lt small)
abbrev PolynomialPerturbationsApproximatePlateau := problem_12_2_1_hint -- 277:65-278:18

theorem problem_12_2_101 (sequence : ℕ → IntervalGroup)
    (value : ∀ n x, (sequence n x).val = perturbed n x.val) :
    ¬ @Cauchy IntervalGroup reverseUniformity (map sequence atTop) := by
  intro small
  let inverse (g : IntervalGroup) := asMap g⁻¹
  letI : UniformSpace IntervalGroup := reverseUniformity
  have induced : @IsUniformInducing IntervalGroup IntervalMaps reverseUniformity _ inverse := ⟨rfl⟩
  have cauchy := induced.cauchy_map_iff.mpr small
  rw [map_map] at cauchy
  obtain ⟨n,close⟩ := Metric.cauchySeq_iff.mp cauchy (1/4) (by norm_num)
  let half : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  have approaches : Tendsto (fun m => sequence m half) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε positive
    obtain ⟨start,tiny⟩ := smallReciprocal positive
    filter_upwards [eventually_ge_atTop start] with m large
    change dist (sequence m half).val (1 : ℝ) < ε
    rw [value,perturbed,Real.dist_eq,abs_lt]
    norm_num [half]
    constructor <;> linarith [reciprocalPositive m,reciprocalDecreases.antitone large]
  have ends : sequence n 1 = 1 := Subtype.ext (by rw [value]; norm_num [perturbed])
  have limit : Tendsto (fun m => (sequence n).symm (sequence m half)) atTop (𝓝 1) := by
    have inverseEnd : (sequence n).symm 1 = 1 := by
      simpa only [ends] using (sequence n).symm_apply_apply (1 : unitInterval)
    simpa only [inverseEnd,Function.comp_def] using
      ((sequence n).symm.continuous.tendsto 1).comp approaches
  obtain ⟨m,large,near⟩ := ((eventually_ge_atTop n).and
    (Metric.tendsto_nhds.mp limit (1/4) (by norm_num))).exists
  have point := (ContinuousMap.dist_apply_le_dist (sequence m half)).trans_lt
    (close m large n le_rfl)
  change dist ((sequence m).symm (sequence m half)) ((sequence n).symm (sequence m half)) < _ at point
  rw [Homeomorph.symm_apply_apply] at point
  have impossible := (dist_triangle half _ 1).trans_lt (add_lt_add point near)
  change dist (1/2 : ℝ) 1 < _ at impossible
  norm_num [Real.dist_eq] at impossible
abbrev InversesOfPerturbationsAreNotUniformlyCauchy := problem_12_2_101 -- 278:33-34

section Identification
local instance forwardMetric : PseudoMetricSpace IntervalGroup :=
  asSpace (problem_12_1_7_a example_12_1_3.toLengthLaws).1
local instance intervalLaw : IsTopologicalGroup IntervalGroup :=
  problem_12_1_7_b example_12_1_3

theorem p275_l24 :
    RightStructure IntervalGroup = forwardUniformity ∧
      LeftStructure IntervalGroup = reverseUniformity := by
  have isometry : Isometry asMap := Isometry.of_dist_eq fun f g => (p260_l10 f g).symm
  have right : RightStructure IntervalGroup = forwardUniformity :=
    (p264_l04 (problem_12_1_7_a example_12_1_3.toLengthLaws).2).symm.trans
      isometry.isUniformInducing.comap_uniformSpace.symm
  have swap : @IsUniformInducing IntervalGroup IntervalGroup
      (LeftStructure IntervalGroup) (RightStructure IntervalGroup) Inv.inv := by
    refine @IsUniformInducing.of_comp IntervalGroup IntervalGroup IntervalGroup
      (LeftStructure IntervalGroup) (RightStructure IntervalGroup) (LeftStructure IntervalGroup)
      Inv.inv Inv.inv problem_12_2_105_b problem_12_2_105_a ?_
    rw [show (Inv.inv : IntervalGroup → IntervalGroup) ∘ Inv.inv = id from funext inv_inv]
    exact @IsUniformInducing.id IntervalGroup (LeftStructure IntervalGroup)
  refine ⟨right,(@IsUniformInducing.comap_uniformSpace IntervalGroup IntervalGroup
    (LeftStructure IntervalGroup) (RightStructure IntervalGroup) Inv.inv swap).symm.trans ?_⟩
  rw [right,forwardUniformity]
  exact (UniformSpace.comap_comap (f := (Inv.inv : IntervalGroup → IntervalGroup)) (g := asMap)).symm
abbrev IntervalGroupSidedUniformitiesByEvaluation := p275_l24 -- 275:21-24

theorem example_12_2_4 :
    ¬ ∃ m : MetricSpace IntervalGroup,
      m.toUniformSpace.toTopologicalSpace = forwardMetric.toUniformSpace.toTopologicalSpace ∧
        BiInvariant (@dist _ m.toDist) := by
  rintro ⟨m,same,both⟩
  have compatible : @IsTopologicalGroup IntervalGroup m.toUniformSpace.toTopologicalSpace _ := by
    rw [same]; exact intervalLaw
  have equal := (@example_12_1_7 IntervalGroup _ m.toPseudoMetricSpace compatible both.1).symm.trans
    (@p264_l04 IntervalGroup _ m.toPseudoMetricSpace compatible both.2)
  have invariant : ∀ law : @IsTopologicalGroup IntervalGroup forwardMetric.toUniformSpace.toTopologicalSpace _,
      @LeftStructure IntervalGroup _ forwardMetric.toUniformSpace.toTopologicalSpace law =
        @RightStructure IntervalGroup _ forwardMetric.toUniformSpace.toTopologicalSpace law := by
    rw [← same]
    exact fun _ => equal
  apply example_12_2_3
  rw [← p275_l24.1,← p275_l24.2]
  exact invariant intervalLaw
abbrev IntervalGroupHasNoCompatibleBiInvariantMetric := example_12_2_4 -- 275:46-51

theorem example_12_2_6 {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (complete : @CompleteSpace H (LeftStructure H)) (e : IntervalGroup →* H) :
    ¬ IsEmbedding e := by
  intro embedded
  apply problem_12_2_6
  rw [← p275_l24.1,← p275_l24.2]
  exact p276_l27 (f := e) embedded.isInducing complete
abbrev NoLeftCompleteGroupContainsTheIntervalGroup := @example_12_2_6 -- 276:21-33

theorem problem_12_2_209 :
    TopologicalSpace.IsCompletelyPseudoMetrizableSpace IntervalGroup ∧
      ¬ @CompleteSpace IntervalGroup (LeftStructure IntervalGroup) := by
  refine ⟨?_,by rw [p275_l24.2]; exact problem_12_2_4_converse.2⟩
  have complete : @CompleteSpace IntervalGroup (BilateralStructure IntervalGroup) := by
    rw [BilateralStructure,p262_l54,p275_l24.1,p275_l24.2]
    exact example_12_2_3_both
  suffices @TopologicalSpace.IsCompletelyPseudoMetrizableSpace IntervalGroup
      (BilateralStructure IntervalGroup).toTopologicalSpace by rwa [p262_l55] at this
  letI := BilateralStructure IntervalGroup
  haveI : (uniformity IntervalGroup).IsCountablyGenerated := by
    change IsCountablyGenerated
      (comap (fun p : IntervalGroup × IntervalGroup => p.1⁻¹*p.2)
        (@nhds _ forwardMetric.toUniformSpace.toTopologicalSpace 1) ⊓
       comap (fun p : IntervalGroup × IntervalGroup => p.2*p.1⁻¹)
        (@nhds _ forwardMetric.toUniformSpace.toTopologicalSpace 1))
    infer_instance
  infer_instance
abbrev IntervalGroupTopologicallyCompleteButNotLeftComplete := problem_12_2_209 -- 281:53

theorem problem_12_2_106 : @CompleteSpace IntervalGroup (BilateralStructure IntervalGroup) ∧
    ¬ @CompleteSpace IntervalGroup (LeftStructure IntervalGroup) := by
  refine ⟨?_,problem_12_2_209.2⟩
  rw [BilateralStructure,p262_l54,p275_l24.1,p275_l24.2]
  exact example_12_2_3_both
abbrev RecoveredLeftMetricNeedNotBeComplete := problem_12_2_106 -- 278:54-58
end Identification

end Wilansky.TopologyForAnalysis.Chapter12
