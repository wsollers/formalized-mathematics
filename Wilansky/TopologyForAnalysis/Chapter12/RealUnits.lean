import Wilansky.TopologyForAnalysis.Chapter12.CompleteQuotients
import Wilansky.TopologyForAnalysis.Chapter12.RealEndomorphisms
import Mathlib.Topology.Algebra.GroupWithZero

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Topology Filter
open scoped Uniformity

theorem example_12_3_1 : IsTopologicalGroup ℝˣ ∧
    LeftStructure ℝˣ = RightStructure ℝˣ ∧ LeftStructure ℝˣ = BilateralStructure ℝˣ :=
  ⟨inferInstance,p272_l51⟩
abbrev NonzeroRealsHaveOneGroupUniformity := example_12_3_1 -- 283:28-38

def p283_l32 : Subgroup ℝˣ where
  carrier := {x | 0 < x.val}
  one_mem' := by
    change (0 : ℝ) < (1 : ℝˣ).val
    exact zero_lt_one
  mul_mem' := fun {x y} first second =>
    show 0 < x.val * y.val from mul_pos first second
  inv_mem' := fun {x} pos => by
    change 0 < (x⁻¹).val
    simpa using inv_pos.mpr (show 0 < x.val from pos)
abbrev PositiveRealUnits := p283_l32 -- 283:32-33

theorem example_12_3_1_clopen :
    IsClopen (PositiveRealUnits : Set ℝˣ) ∧ ¬ ConnectedSpace ℝˣ := by
  have opened : IsOpen (PositiveRealUnits : Set ℝˣ) :=
    (isOpen_Ioi (a := (0:ℝ))).preimage Units.isEmbedding_val₀.continuous
  have clopen := And.intro (PositiveRealUnits.isClosed_of_isOpen opened) opened
  refine ⟨clopen,fun connected => ?_⟩
  have full := IsClopen.eq_univ clopen ⟨1,PositiveRealUnits.one_mem⟩
  have contrary : (-1 : ℝˣ) ∈ (PositiveRealUnits : Set ℝˣ) := by rw [full]; trivial
  exact (not_lt.mpr (by norm_num : (-1 : ℝ) ≤ 0)) contrary
abbrev PositiveUnitsSeparateTheRealMultiplicativeGroup := example_12_3_1_clopen -- 283:32-34

theorem example_12_3_1_two :
    let q := QuotientGroup.mk' PositiveRealUnits
    DiscreteTopology (ℝˣ ⧸ PositiveRealUnits) ∧ q 1 ≠ q (-1) ∧
      ∀ z, z = q 1 ∨ z = q (-1) := by
  have opened := example_12_3_1_clopen.1.2
  refine ⟨QuotientGroup.discreteTopology_iff.mpr opened,fun same => ?_,fun z => ?_⟩
  · have wrong : (0 : ℝ) < ((1 : ℝˣ)⁻¹ * (-1)).val := QuotientGroup.eq.mp same
    norm_num at wrong
  obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective z
  rcases lt_or_gt_of_ne x.ne_zero with negative | positive
  · right
    apply Eq.symm
    apply QuotientGroup.eq.mpr
    change 0 < (((-1 : ℝˣ)⁻¹ * x).val)
    simpa using negative
  left
  apply Eq.symm
  apply QuotientGroup.eq.mpr
  simpa using (show x ∈ PositiveRealUnits from positive)
abbrev PositiveUnitsGiveDiscreteTwoCosetQuotient := example_12_3_1_two -- 283:34-36

theorem example_12_3_1_inclusion :
    IsOpenMap PositiveRealUnits.subtype ∧ ¬ IsQuotientMap PositiveRealUnits.subtype := by
  refine ⟨example_12_3_1_clopen.1.2.isOpenMap_subtype_val,fun quotient => ?_⟩
  obtain ⟨x,equal⟩ := quotient.surjective (-1)
  have positive : (0 : ℝ) < (PositiveRealUnits.subtype x).val := x.property
  rw [equal] at positive
  norm_num at positive
abbrev OpenSubgroupInclusionNeedNotBeQuotient := example_12_3_1_inclusion -- 283:36-37

theorem example_12_3_1_basis :
    (𝓤[LeftStructure ℝˣ]).HasBasis (fun r : ℝ => 0 < r)
      (fun r => {p : ℝˣ × ℝˣ | |p.2.val / p.1.val - 1| < r}) := by
  have basis : (𝓝 (1 : ℝˣ)).HasBasis (fun r : ℝ => 0 < r)
      (fun r => {x : ℝˣ | |x.val - 1| < r}) := by
    rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap]
    simpa [Metric.ball,Real.dist_eq,Set.preimage] using
      (Metric.nhds_basis_ball (x := (1 : ℝ))).comap (Units.val : ℝˣ → ℝ)
  simpa [LeftConnector,p262_l13,div_eq_mul_inv,mul_comm] using problem_12_1_13 basis
abbrev RatioEntouragesForRealUnits := example_12_3_1_basis -- 283:38-39

theorem p283_l39 :
    (𝓤[LeftStructure ℝˣ]).HasBasis (fun r : ℝ => 0 < r)
      (fun r => {p : ℝˣ × ℝˣ | |p.1.val / p.2.val - 1| < r}) := by
  have swapped := example_12_3_1_basis.comap Prod.swap
  rw [@comap_swap_uniformity ℝˣ (LeftStructure ℝˣ)] at swapped
  exact swapped
abbrev RatioBasisInSourceOrder := p283_l39 -- 283:38-39 comap_swap_uniformity

theorem example_12_3_1_metric : ∃ m : MetricSpace ℝˣ, m.toUniformSpace = LeftStructure ℝˣ := by
  letI := LeftStructure ℝˣ
  haveI : IsCountablyGenerated (𝓤 ℝˣ) := by
    change IsCountablyGenerated (comap (fun p : ℝˣ × ℝˣ => p.1⁻¹*p.2) (𝓝 1))
    rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap]
    infer_instance
  exact ⟨UniformSpace.metricSpace ℝˣ,rfl⟩
abbrev RealMultiplicativeUniformityIsMetrizable := example_12_3_1_metric -- 283:40-44

theorem problem_12_3_8_topology :
    (𝓝 (1 : ℝˣ)).HasBasis (fun r : ℝ => 0 < r) (fun r => {x | signLog x.val < r}) := by
  constructor
  intro U
  constructor
  · intro near
    rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap] at near
    obtain ⟨V,around,inside⟩ := mem_comap.mp near
    have preimage : Real.exp ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
      Real.continuous_exp.continuousAt.preimage_mem_nhds (by simpa using around)
    obtain ⟨r,positive,small⟩ := Metric.nhds_basis_ball.mem_iff.mp preimage
    refine ⟨min r 1,lt_min positive zero_lt_one,fun x hit => inside ?_⟩
    change signLog x.val < min r 1 at hit
    have pos : 0 < x.val := by
      by_contra nonpositive
      exact (not_lt.mpr (min_le_right r 1)) (by simpa [signLog,nonpositive] using hit)
    have short : |Real.log x.val| < r := by
      simpa [signLog,pos] using (lt_min_iff.mp hit).1
    have inV : Real.exp (Real.log x.val) ∈ V :=
      small (by simpa [Metric.mem_ball,Real.dist_eq] using short)
    rwa [Real.exp_log pos] at inV
  rintro ⟨r,positive,inside⟩
  have tends : Tendsto (fun x : ℝˣ => Real.log x.val) (𝓝 1) (𝓝 0) := by
    simpa using (Units.isEmbedding_val₀.continuous.tendsto (1 : ℝˣ)).log
      (show (1 : ℝˣ).val ≠ 0 from one_ne_zero)
  filter_upwards [example_12_3_1_clopen.1.2.mem_nhds PositiveRealUnits.one_mem,
    tends.eventually_mem (Metric.ball_mem_nhds _ positive)] with x pos small
  apply inside
  simpa [Metric.mem_ball,Real.dist_eq,signLog,show 0 < x.val from pos] using small
abbrev PrintedLogRadiusStillGivesOrdinaryUnitNeighborhoods := problem_12_3_8_topology -- 285:34-37

-- The logarithm is capped at 1 because of Errata Wilansky-075.
theorem problem_12_3_8_corrected :
    let p := fun x : ℝˣ => min (signLog x.val) 1
    AbsoluteValueFunction p ∧
      (𝓝 (1 : ℝˣ)).HasBasis (fun r : ℝ => 0 < r) (fun r => {x | p x < r}) := by
  intro p
  have nonnegative (x : ℝˣ) : 0 ≤ p x := by
    unfold p signLog
    split <;> positivity
  have negative (x : ℝˣ) (sign : ¬ 0 < x.val) : p x = 1 := by
    simp [p,signLog,sign]
  refine ⟨p258_l43 ⟨nonnegative,by simp [p,signLog],?_,?_⟩,?_⟩
  · intro x
    simp [p,signLog,Real.log_inv]
  · intro x y
    have cap : p (x*y) ≤ 1 := min_le_right _ _
    by_cases first : 0 < x.val
    · by_cases second : 0 < y.val
      · have triangle : signLog (x*y).val ≤ signLog x.val + signLog y.val := by
          simpa [signLog,first,second,mul_pos first second,Real.log_mul x.ne_zero y.ne_zero]
            using abs_add_le (Real.log x.val) (Real.log y.val)
        by_cases shortX : signLog x.val ≤ 1
        · by_cases shortY : signLog y.val ≤ 1
          · simpa only [p,min_eq_left shortX,min_eq_left shortY] using
              (show p (x*y) ≤ signLog x.val + signLog y.val from
                (min_le_left _ _).trans triangle)
          have full : p y = 1 := min_eq_right (le_of_not_ge shortY)
          linarith [nonnegative x]
        have full : p x = 1 := min_eq_right (le_of_not_ge shortX)
        linarith [nonnegative y]
      linarith [negative y second,nonnegative x]
    linarith [negative x first,nonnegative y]
  constructor
  intro U
  rw [problem_12_3_8_topology.mem_iff]
  constructor
  · rintro ⟨r,positive,inside⟩
    refine ⟨min r 1,lt_min positive zero_lt_one,fun x hit => inside ?_⟩
    change min (signLog x.val) 1 < min r 1 at hit
    change signLog x.val < r
    exact lt_of_not_ge fun large => (not_le_of_gt hit) (min_le_min large le_rfl)
  rintro ⟨r,positive,inside⟩
  refine ⟨r,positive,fun x hit => inside ?_⟩
  change min (signLog x.val) 1 < r
  exact (min_le_left _ _).trans_lt (show signLog x.val < r from hit)
abbrev CappedLogRadiusRestoresLengthWithoutChangingTopology := problem_12_3_8_corrected -- 285:35-37

abbrev additiveTrace := UniformSpace.comap (Units.val : ℝˣ → ℝ) inferInstance

private theorem additiveBasis :
    (𝓤[additiveTrace]).HasBasis (fun r : ℝ => 0 < r)
      (fun r => {p : ℝˣ × ℝˣ | dist p.1.val p.2.val < r}) :=
  Metric.uniformity_basis_dist.comap (Prod.map Units.val Units.val)

theorem problem_12_3_106_a : ¬ additiveTrace ≤ LeftStructure ℝˣ := by
  intro finer
  obtain ⟨ε,pos,small⟩ := additiveBasis.mem_iff.mp
    (UniformSpace.le_def.mp finer (example_12_3_1_basis.mem_of_mem zero_lt_one))
  let x := Units.mk0 (ε/2) (half_pos pos).ne'
  let y := Units.mk0 ε pos.ne'
  have close : dist x.val y.val < ε := by
    change dist (ε/2) ε < ε
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  have wrong : |ε / (ε/2) - 1| < 1 := small (a := (x,y)) close
  rw [show ε / (ε/2) = 2 by field_simp] at wrong
  norm_num at wrong
abbrev AdditiveClosenessDoesNotControlRatios := problem_12_3_106_a -- 286:38-40

theorem problem_12_3_106_b : ¬ LeftStructure ℝˣ ≤ additiveTrace := by
  intro finer
  obtain ⟨ε,pos,small⟩ := example_12_3_1_basis.mem_iff.mp
    (UniformSpace.le_def.mp finer (additiveBasis.mem_of_mem zero_lt_one))
  let x := Units.mk0 (2/ε) (by positivity)
  let y := Units.mk0 (2/ε + 1) (by positivity)
  have close : |y.val / x.val - 1| < ε := by
    change |(2/ε + 1)/(2/ε) - 1| < ε
    rw [show (2/ε + 1)/(2/ε) - 1 = ε/2 by field_simp; ring,abs_of_pos (half_pos pos)]
    exact half_lt_self pos
  have wrong : dist (2/ε) (2/ε+1) < 1 := small (a := (x,y)) close
  simp [Real.dist_eq] at wrong
abbrev RatioClosenessDoesNotControlDifferences := problem_12_3_106_b -- 286:38-40

end Wilansky.TopologyForAnalysis.Chapter12
