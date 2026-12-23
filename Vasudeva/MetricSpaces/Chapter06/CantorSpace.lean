import Vasudeva.MetricSpaces.Chapter06.CantorLevels
import Vasudeva.MetricSpaces.Chapter06.ProductCompactness
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Perfect

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter06
open Set Filter Topology Chapter01 Chapter02 Cardinal
open scoped Uniformity

def bitMetric : MetricSpace Bool :=
  (example_1_2_2_v Bool).space.replaceUniformity (by
    let digitMetric := (example_1_2_2_v Bool).space
    have discreteStructure : digitMetric.toUniformSpace = ⊥ := by
      apply (@Metric.uniformSpace_eq_bot Bool digitMetric.toPseudoMetricSpace).mpr
      refine ⟨1, one_pos, fun a b distinct => ?_⟩
      change (1:ℝ) ≤ discrete a b
      simp [discrete, distinct]
    exact congrArg (@uniformity Bool) discreteStructure.symm)

lemma bitBound :
    letI := bitMetric
    UnitDiameters (fun _ => Bool) := by
  intro i a b
  change discrete a b ≤ 1
  unfold discrete
  split <;> norm_num

theorem proposition_6_4_1 :
    letI := bitMetric
    letI := productMetric (X := fun _ => Bool) bitBound
    CompactSpace (ℕ → Bool) := by
  letI := bitMetric
  exact (theorem_6_3_7 (X := fun _ => Bool) bitBound).mpr fun _ => inferInstance
abbrev CompactDigitSpace := proposition_6_4_1

theorem p220_l58 : DiscreteTopology Bool ∧ CompactSpace Bool := ⟨inferInstance, inferInstance⟩
abbrev CompactDiscreteDigitFactor := p220_l58

theorem proposition_6_4_2 :
    Continuous ternary ∧ ∃ decode : (ℕ → Bool) ≃ₜ cantorSet,
      ∀ bits, (decode bits).val = ternary bits := by
  let decode := cantorSetHomeomorphNatToBool.symm
  have equal : (fun bits => (decode bits).val) = ternary :=
    funext fun bits => (ternary_eq bits).symm
  exact ⟨equal ▸ (continuous_subtype_val.comp decode.continuous : Continuous
    (fun bits => (decode bits).val)), decode, congrFun equal⟩
abbrev TernarySeriesHomeomorphism := proposition_6_4_2

def tailMajorant (n : ℕ) := ∑' k : ℕ, (2/3 : ℝ) ^ (n+1+k)

private lemma majorantFormula (n : ℕ) :
    tailMajorant n = 2 * (2/3 : ℝ)^n := by
  unfold tailMajorant
  simp_rw [pow_add _ (n+1)]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), pow_succ]
  ring

theorem p221_l08 : Summable (fun n : ℕ => (2/3 : ℝ)^(n+1)) ∧
    Tendsto tailMajorant atTop (𝓝 0) := by
  refine ⟨(summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one
    (by norm_num) (by norm_num)), ?_⟩
  rw [show tailMajorant = fun n => 2 * (2/3 : ℝ)^n from funext majorantFormula]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).const_mul 2
abbrev VanishingDigitTailMajorant := p221_l08

def matching (bits : ℕ → Bool) (n : ℕ) := {other : ℕ → Bool | ∀ i < n, other i = bits i}

theorem p221_l12 (bits : ℕ → Bool) (m : ℕ) :
    letI := bitMetric
    bits ∈ matching bits (m+1) ∧ IsOpen (matching bits (m+1)) ∧
      matching bits (m+1) = p216_l68 bits m 1 := by
  letI := bitMetric
  have same : matching bits (m+1) = p216_l68 bits m 1 := by
    ext other
    change (∀ i < m+1, other i = bits i) ↔
      (∀ i ∈ Iic m, discrete (other i) (bits i) < 1)
    simp only [Nat.lt_succ_iff, mem_Iic]
    refine forall_congr' fun i => forall_congr' fun _ => ?_
    by_cases equal : other i = bits i <;> simp [discrete, equal]
  exact ⟨fun _ _ => rfl, same.symm ▸ prefixOpen bits m 1, same⟩
abbrev FixedPrefixOpenCylinder := p221_l12

theorem p221_l19 {bits other : ℕ → Bool} {n : ℕ} (samePrefix : other ∈ matching bits n) :
    |ternary other - ternary bits| ≤ (3 ^ n : ℝ)⁻¹ ∧
      (3 ^ n : ℝ)⁻¹ ≤ tailMajorant n := by
  constructor
  · have digitFormula (sequence : ℕ → Bool) : ternary sequence = Real.ofDigits (digit ∘ sequence) :=
      ternary_eq sequence
    rw [digitFormula, digitFormula]
    simpa only [Nat.cast_ofNat] using Real.abs_ofDigits_sub_ofDigits_le
      (x := digit ∘ other) (y := digit ∘ bits) (n := n)
      (fun i used => congrArg digit (samePrefix i used))
  rw [majorantFormula, ← inv_pow]
  have compare := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3⁻¹)
    (by norm_num : (3:ℝ)⁻¹ ≤ 2/3) n
  linarith [show 0 ≤ (2/3 : ℝ)^n by positivity]
abbrev MatchingDigitSeriesEstimate := @p221_l19

theorem proposition_6_4_3 : #cantorSet = 𝔠 := by
  rw [Cardinal.mk_congr cantorSetEquivNatToBool, Cardinal.mk_arrow]
  simp [Cardinal.two_power_aleph0]
abbrev CantorContinuumCardinality := proposition_6_4_3

abbrev definition_6_4_4 {Y : Type*} [MetricSpace Y] (A : Set Y) := Perfect A
abbrev PerfectSubset := @definition_6_4_4

def flipBit (bits : ℕ → Bool) (n : ℕ) := Function.update bits n (!(bits n))

theorem p221_l43 (bits : ℕ → Bool) :
    (∀ n, ternary (flipBit bits n) ∈ cantorSet ∧ ternary (flipBit bits n) ≠ ternary bits) ∧
    Function.Injective (fun n => ternary (flipBit bits n)) ∧
    Tendsto (fun n => ternary (flipBit bits n)) atTop (𝓝 (ternary bits)) := by
  have different (n : ℕ) : flipBit bits n n ≠ bits n := by
    simp [flipBit]
  have unchanged (n i : ℕ) (distinct : i ≠ n) : flipBit bits n i = bits i :=
    Function.update_of_ne distinct _ _
  have limit : Tendsto (flipBit bits) atTop (𝓝 bits) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_const_nhds.congr' ?_
    exact (eventually_gt_atTop i).mono fun n later => (unchanged n i later.ne).symm
  refine ⟨fun n => ⟨?_, fun equal => different n
      (congrFun (example_6_1_2_iii.2.1 equal) n)⟩, ?_,
    (proposition_6_4_2.1.tendsto bits).comp limit⟩
  · rw [← example_6_1_2_iii.2.2]
    exact mem_range_self _
  · intro i j equal
    by_contra distinct
    exact different i ((congrFun (example_6_1_2_iii.2.1 equal) i).trans (unchanged j i distinct))
abbrev DistinctSingleDigitPerturbations := p221_l43

theorem proposition_6_4_5 : Perfect cantorSet := by
  refine ⟨isClosed_cantorSet, fun x inside => ?_⟩
  rw [← example_6_1_2_iii.2.2] at inside
  obtain ⟨bits, rfl⟩ := inside
  obtain ⟨members, _, limit⟩ := p221_l43 bits
  apply accPt_iff_nhds.mpr
  intro U neighborhood
  obtain ⟨n, near⟩ := (limit.eventually neighborhood).exists
  exact ⟨_, ⟨near, (members n).1⟩, (members n).2⟩
abbrev CantorSetIsPerfect := proposition_6_4_5

end Vasudeva.MetricSpaces.Chapter06
