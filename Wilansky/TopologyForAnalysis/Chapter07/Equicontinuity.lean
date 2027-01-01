import Wilansky.TopologyForAnalysis.Chapter07.TotalBoundedness
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Instances.EReal.Lemmas

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Set Filter Topology
variable {X Y ι : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
  {family : ι → X → Y} {point : X}

theorem problem_7_2_103_def : EquicontinuousAt family point ↔
    ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 point, ∀ i, Metric.ediam (family i '' U) < ENNReal.ofReal ε := by
  rw [Metric.equicontinuousAt_iff_pair]
  constructor
  · intro equi ε positive
    obtain ⟨U, near, controls⟩ := equi _ (half_pos positive)
    refine ⟨U, near, fun i => lt_of_le_of_lt (Metric.ediam_le_of_forall_dist_le ?_)
      ((ENNReal.ofReal_lt_ofReal_iff positive).2 (half_lt_self positive))⟩
    rintro _ ⟨x, left, rfl⟩ _ ⟨y, right, rfl⟩
    exact (controls x left y right i).le
  · intro diameters ε positive
    obtain ⟨U, near, tiny⟩ := diameters ε positive
    refine ⟨U, near, fun x left y right i => ?_⟩
    have close := (Metric.edist_le_ediam_of_mem (mem_image_of_mem (family i) left)
      (mem_image_of_mem (family i) right)).trans_lt (tiny i)
    rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff positive] at close
abbrev EquicontinuityByImageDiameters := @problem_7_2_103_def

abbrev p149_l28 (family : ι → X → Y) := Equicontinuous family
abbrev EquicontinuousEverywhere := @p149_l28

theorem problem_7_2_103_a (equi : Equicontinuous family) (i : ι) :
    Continuous (family i) := equi.continuous i
abbrev FamilyMembersContinuous := @problem_7_2_103_a

theorem problem_7_2_103_b [Finite ι] (regular : ∀ i, ContinuousAt (family i) point) :
    EquicontinuousAt family point := equicontinuousAt_finite.2 regular
abbrev FiniteFamilyEquicontinuity := @problem_7_2_103_b

theorem problem_7_2_104 {A B : Set (X → Y)} (equi : A.Equicontinuous) (inside : B ⊆ A) :
    B.Equicontinuous := equi.mono inside
abbrev EquicontinuousSubfamily := @problem_7_2_104

theorem problem_7_2_105 [Finite ι] (families : ι → Set (X → Y))
    (equi : ∀ i, (families i).Equicontinuous) : (⋃ i, families i).Equicontinuous := by
  intro x
  apply Metric.equicontinuousAt_iff_right.2
  intro ε positive
  have common := eventually_all.2 fun i =>
    Metric.equicontinuousAt_iff_right.1 (equi i x) ε positive
  filter_upwards [common] with y controls member
  obtain ⟨i, belongs⟩ := mem_iUnion.1 member.property
  exact controls i ⟨_, belongs⟩
abbrev EquicontinuousFiniteUnion := @problem_7_2_105

variable {D : Type*} [Preorder D] [IsDirectedOrder D] [Nonempty D]
  {maps : D → X → Y} {limit : X → Y}

theorem problem_7_2_201 (equi : EquicontinuousAt maps point)
    (pointwise : ∀ x, Tendsto (fun i => maps i x) atTop (𝓝 (limit x))) :
    ContinuousAt limit point :=
  (tendsto_pi_nhds.2 pointwise).continuousAt_of_equicontinuousAt equi
abbrev EquicontinuityAtPointPassesToLimit := @problem_7_2_201

def problem_7_2_202_def {Z : Type*} [TopologicalSpace Z] (maps : D → X → Z) (limit : X → Z) :=
  ∀ (inputs : D → X) (x : X), Tendsto inputs atTop (𝓝 x) →
    Tendsto (fun i => maps i (inputs i)) atTop (𝓝 (limit x))
abbrev ContinuousConvergence := @problem_7_2_202_def

theorem problem_7_2_202_a (equi : Equicontinuous maps)
    (pointwise : ∀ x, Tendsto (fun i => maps i x) atTop (𝓝 (limit x))) :
    ContinuousConvergence maps limit := by
  intro inputs x converges
  apply Metric.tendsto_nhds.2
  intro ε positive
  filter_upwards [converges.eventually (Metric.equicontinuousAt_iff_right.1
    (equi x) _ (half_pos positive)), Metric.tendsto_nhds.1 (pointwise x) _ (half_pos positive)]
    with i localBound estimate
  linarith [localBound i, dist_triangle_left (maps i (inputs i)) (limit x) (maps i x)]
abbrev EquicontinuousDiagonalLimit := @problem_7_2_202_a

-- `Continuous limit` added because of Errata Wilansky-033.
theorem problem_7_2_202_b_corrected (uniform : TendstoUniformly maps limit atTop)
    (regular : Continuous limit) : ContinuousConvergence maps limit :=
  fun _ _ converges => uniform.tendsto_comp regular.continuousAt converges
abbrev UniformDiagonalLimitWithContinuousLimit := @problem_7_2_202_b_corrected

theorem problem_7_2_202_b_counterexample : ∃ (maps : ℕ → ℝ → ℝ) (limit : ℝ → ℝ),
    TendstoUniformly maps limit atTop ∧ (∀ x, Tendsto (fun n => maps n x) atTop (𝓝 (limit x))) ∧
      ¬ ContinuousConvergence maps limit := by
  let spike := fun x : ℝ => if x = 0 then (1 : ℝ) else 0
  refine ⟨fun _ => spike, spike, Metric.tendstoUniformly_iff.2
    (fun ε positive => .of_forall fun x y => by simpa using positive),
    fun _ => tendsto_const_nhds, fun diagonal => ?_⟩
  have limit := diagonal _ _ tendsto_one_div_add_atTop_nhds_zero_nat
  have zero : Tendsto (fun n : ℕ => spike (1 / (n+1 : ℝ))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' (.of_forall fun n => ?_)
    exact (if_neg (ne_of_gt (show 0 < 1 / (n+1 : ℝ) by positivity))).symm
  have impossible : (0 : ℝ) = spike 0 := tendsto_nhds_unique zero limit
  simpa [spike] using impossible
abbrev ConstantDiscontinuousFamilyFailsDiagonalTest := problem_7_2_202_b_counterexample

theorem problem_7_2_203_hint {M : Type*} [PseudoMetricSpace M] [CompactSpace M]
    {maps : D → M → Y} (equi : Equicontinuous maps) : UniformEquicontinuous maps :=
  CompactSpace.uniformEquicontinuous_of_equicontinuous equi
abbrev CompactDomainMakesEquicontinuityUniform := @problem_7_2_203_hint

theorem problem_7_2_203 {M : Type*} [PseudoMetricSpace M] [CompactSpace M]
    {maps : D → M → Y} {limit : M → Y} (equi : Equicontinuous maps)
    (pointwise : ∀ x, Tendsto (fun i => maps i x) atTop (𝓝 (limit x))) :
    UniformEquicontinuous maps ∧ TendstoUniformly maps limit atTop :=
  ⟨problem_7_2_203_hint equi,
    UniformFun.tendsto_iff_tendstoUniformly.1
      ((equi.tendsto_uniformFun_iff_pi atTop limit).2 (tendsto_pi_nhds.2 pointwise))⟩
abbrev CompactEquicontinuousConvergenceUniform := @problem_7_2_203

def dilations (n : ℕ) (x : ℝ) := x / (n+1 : ℝ)

theorem problem_7_2_204 : UniformEquicontinuous dilations ∧
    (∀ x, Tendsto (fun n => dilations n x) atTop (𝓝 0)) ∧
    ¬ TendstoUniformly dilations (fun _ => 0) atTop := by
  refine ⟨Metric.uniformEquicontinuous_iff.2 ?_, fun x => ?_, fun uniform => ?_⟩
  · intro ε positive
    refine ⟨ε, positive, fun x y close n => ?_⟩
    have denominator : 0 < (n : ℝ) + 1 := by positivity
    rw [dilations, dilations, Real.dist_eq, ← sub_div, abs_div, abs_of_pos denominator,
      div_lt_iff₀ denominator]
    rw [Real.dist_eq] at close
    exact close.trans_le (le_mul_of_one_le_right positive.le (by simp))
  · simpa [dilations, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul x
  obtain ⟨n, small⟩ := (Metric.tendstoUniformly_iff.1 uniform 1 one_pos).exists
  simpa [dilations, ne_of_gt (show (0 : ℝ) < n+1 by positivity)] using small (n+1)
abbrev UniformEquicontinuityOnLineNotEnough := problem_7_2_204

theorem problem_7_2_205 (functions : ι → X → ℝ) (equi : Equicontinuous functions) :
    Continuous (fun x => ⨆ i, (functions i x : EReal)) := by
  apply continuous_iff_continuousAt.2
  intro x
  apply tendsto_order.2
  constructor
  · intro lower below
    obtain ⟨i, less⟩ := lt_iSup_iff.1 below
    have regular : Continuous (fun y => (functions i y : EReal)) :=
      continuous_coe_real_ereal.comp (equi.continuous i)
    filter_upwards [(regular.tendsto x).eventually (lt_mem_nhds less)] with y above
    exact above.trans_le (le_iSup (fun j => (functions j y : EReal)) i)
  intro upper above
  obtain ⟨a, bound, gap⟩ := EReal.exists_between_coe_real above
  obtain ⟨b, larger, below⟩ := EReal.exists_between_coe_real gap
  have positive : 0 < b-a := sub_pos.2 (EReal.coe_lt_coe_iff.1 larger)
  filter_upwards [Metric.equicontinuousAt_iff_right.1 (equi x) _ positive] with y small
  apply lt_of_le_of_lt _ below
  apply iSup_le
  intro i
  apply EReal.coe_le_coe_iff.2
  have left := EReal.coe_lt_coe_iff.1 ((le_iSup (fun j => (functions j x : EReal)) i).trans_lt bound)
  have right := small i
  rw [Real.dist_eq] at right
  linarith [(abs_lt.1 right).1]
abbrev EquicontinuousExtendedSupremum := @problem_7_2_205

theorem problem_7_2_206 {M : Type*} [PseudoMetricSpace M] :
    Equicontinuous (fun center x : M => dist center x) := by
  apply UniformEquicontinuous.equicontinuous
  exact Metric.uniformEquicontinuous_iff.2 fun ε positive =>
    ⟨ε, positive, fun x y close center =>
      (dist_dist_dist_le_right center x y).trans_lt close⟩
abbrev DistanceFamilyEquicontinuous := @problem_7_2_206

theorem problem_7_2_207 {M : Type*} [PseudoMetricSpace M] (S : Set M) :
    Continuous (fun x => Metric.infDist x S) := by
  rcases S.eq_empty_or_nonempty with rfl | inhabited
  · simp only [Metric.infDist_empty]; exact continuous_const
  let negative := fun (center : S) (x : M) => -dist center.val x
  have equi : Equicontinuous negative := by
    intro x
    apply Metric.equicontinuousAt_iff_right.2
    intro ε positive
    filter_upwards [Metric.equicontinuousAt_iff_right.1
      (problem_7_2_206 (M := M) x) ε positive] with y close center
    simpa [negative] using close center.val
  have identify (x : M) : (⨆ center, (negative center x : EReal)) = ↑(-Metric.infDist x S) := by
    apply le_antisymm
    · apply iSup_le
      intro center
      rw [EReal.coe_le_coe_iff]
      change -dist center.val x ≤ -Metric.infDist x S
      rw [neg_le_neg_iff, dist_comm]
      exact Metric.infDist_le_dist_of_mem center.property
    by_contra! smaller
    obtain ⟨cut, above, below⟩ := EReal.exists_between_coe_real smaller
    have bound : Metric.infDist x S < -cut := by
      linarith [EReal.coe_lt_coe_iff.1 below]
    obtain ⟨y, member, near⟩ := (Metric.infDist_lt_iff inhabited).1 bound
    have less := EReal.coe_lt_coe_iff.1
      ((le_iSup (fun center => (negative center x : EReal)) ⟨y, member⟩).trans_lt above)
    change -dist y x < cut at less
    linarith [dist_comm x y]
  have regular := problem_7_2_205 negative equi
  simp_rw [identify] at regular
  have negativeContinuous : Continuous (fun x => -Metric.infDist x S) :=
    EReal.continuous_coe_iff.1 regular
  simpa only [neg_neg] using
    (show Continuous (fun x => - -Metric.infDist x S) from negativeContinuous.neg)
abbrev DistanceToSubsetContinuous := @problem_7_2_207

end Wilansky.TopologyForAnalysis.Chapter07
