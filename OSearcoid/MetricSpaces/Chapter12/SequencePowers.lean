import OSearcoid.MetricSpaces.Chapter12.Dimension
import OSearcoid.MetricSpaces.Chapter12.PowerNorms
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter12

open Set Filter Chapter01 Chapter07
open scoped ENNReal Topology

abbrev definition_12_11_4 (p : ℝ≥0∞) := lp (fun _ : ℕ => ℝ) p
abbrev RealPowerSequences := definition_12_11_4

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem example_12_11_4_membership (finite : p ≠ ∞) (a : ℕ → ℝ) :
    Memℓp a p ↔ Summable (fun i => |a i| ^ p.toReal) := by
  simpa [Real.norm_eq_abs] using (memℓp_gen_iff (f := a)
    (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' finite))
abbrev FinitePowerMembershipByAbsolutePowerSeries := @example_12_11_4_membership

theorem example_12_11_4_bounded {a : ℕ → ℝ} (member : Memℓp a p) : Memℓp a ∞ :=
  member.of_exponent_ge le_top
abbrev PowerSummabilityImpliesBoundedness := @example_12_11_4_bounded

theorem example_12_11_4_norm (finite : p ≠ ∞) (a : RealPowerSequences p) :
    ‖a‖ = (∑' i, |a i| ^ p.toReal) ^ (1 / p.toReal) := by
  simpa [Real.norm_eq_abs] using lp.norm_eq_tsum_rpow
    (ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' finite) a
abbrev SequenceNormByTheSumOfAbsolutePowers := @example_12_11_4_norm

theorem p240_l51 (p : ℝ≥0∞) [Fact (1 ≤ p)] : ¬ FiniteDimensional ℝ (RealPowerSequences p) :=
  fun finite => noRelativeCompactness p ((theorem_12_10_2_ii ℝ).mp finite)
abbrev EveryRealPowerSequenceSpaceIsInfiniteDimensional := p240_l51

theorem p240_l52 (p : ℝ≥0∞) [Fact (1 ≤ p)] : CompleteSpace (RealPowerSequences p) :=
  inferInstance
abbrev RealPowerSequenceSpacesAreComplete := p240_l52

theorem p240_l56 (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsNorm ℂ (fun a : lp (fun _ : ℕ => ℂ) p => ‖a‖) ∧
      CompleteSpace (lp (fun _ : ℕ => ℂ) p) := ⟨standardNorm ℂ _, inferInstance⟩
abbrev ComplexPowerSequencesAreBanachIncludingTheSupremumCase := p240_l56

theorem p306_l60 (finite : p ≠ ∞) (a : RealPowerSequences p) :
    HasSum (fun i => |a i| ^ p.toReal) (‖a‖ ^ p.toReal) := by
  have positive := ENNReal.toReal_pos (zero_lt_one.trans_le
    (show 1 ≤ p from Fact.out)).ne' finite
  rw [lp.norm_rpow_eq_tsum positive]
  simpa [Real.norm_eq_abs] using ((lp.memℓp a).summable positive).hasSum
abbrev ThePowerSeriesSumsToTheCorrespondingPowerOfTheNorm := @p306_l60

theorem p306_l66 (finite : p ≠ ∞) (a b : RealPowerSequences p) (s : Finset ℕ) :
    (∑ i ∈ s, ‖a i + b i‖ ^ p.toReal) ^ (1 / p.toReal) ≤
      (∑ i ∈ s, ‖a i‖ ^ p.toReal) ^ (1 / p.toReal) +
      (∑ i ∈ s, ‖b i‖ ^ p.toReal) ^ (1 / p.toReal) ∧
    (∑ i ∈ s, ‖a i‖ ^ p.toReal) ^ (1 / p.toReal) +
      (∑ i ∈ s, ‖b i‖ ^ p.toReal) ^ (1 / p.toReal) ≤ ‖a‖ + ‖b‖ := by
  have lower : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono finite (show 1 ≤ p from Fact.out)
  have positive := zero_lt_one.trans_le lower
  let index := (Fintype.equivFin s).symm
  have reindex (f : ℕ → ℝ) :
      (∑ i, ‖f (index i).val‖ ^ p.toReal) = ∑ i ∈ s, ‖f i‖ ^ p.toReal := by
    rw [index.sum_comp (fun j : s => ‖f j.val‖ ^ p.toReal)]
    exact Finset.sum_attach s (fun i => ‖f i‖ ^ p.toReal)
  have bound (f : RealPowerSequences p) :
      (∑ i ∈ s, ‖f i‖ ^ p.toReal) ^ (1/p.toReal) ≤ ‖f‖ := by
    rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (norm_nonneg _) positive]
    exact lp.sum_rpow_le_norm_rpow positive f s
  refine ⟨?_, add_le_add (bound a) (bound b)⟩
  rw [← reindex (fun i => a i + b i), ← reindex a, ← reindex b]
  simp only [Real.norm_eq_abs]
  exact (theorem_12_11_3_finite _ lower).triangle
    (fun i => a (index i).val) (fun i => b (index i).val)
abbrev FiniteMinkowskiControlsEveryTruncatedSumByTheFullNorms := @p306_l66

theorem truncatedBound (finite : p ≠ ∞) (a b : RealPowerSequences p) (s : Finset ℕ) :
    ∑ i ∈ s, ‖a i + b i‖ ^ p.toReal ≤ (‖a‖ + ‖b‖) ^ p.toReal := by
  have positive := ENNReal.toReal_pos (zero_lt_one.trans_le
    (show 1 ≤ p from Fact.out)).ne' finite
  obtain ⟨triangle, controls⟩ := p306_l66 finite a b s
  have estimate := triangle.trans controls
  rw [one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) positive] at estimate
  exact estimate

theorem p306_l70 (finite : p ≠ ∞) (a b : RealPowerSequences p) :
    Summable (fun i => ‖a i + b i‖ ^ p.toReal) ∧ ‖a + b‖ ≤ ‖a‖ + ‖b‖ := by
  have positive := ENNReal.toReal_pos (zero_lt_one.trans_le
    (show 1 ≤ p from Fact.out)).ne' finite
  exact ⟨(memℓp_gen' (f := fun i => a i + b i) (truncatedBound finite a b)).summable positive,
    lp.norm_le_of_forall_sum_le positive (by positivity) (truncatedBound finite a b)⟩
abbrev UniformTruncationBoundsGiveSummabilityAndMinkowskiInTheLimit := @p306_l70

theorem exercise_12_25_linear (finite : p ≠ ∞) :
    ∃ S : Submodule ℝ (ℕ → ℝ), ∀ a, a ∈ S ↔ Memℓp a p := by
  have closed {a b : ℕ → ℝ} (ha : Memℓp a p) (hb : Memℓp b p) : Memℓp (a + b) p :=
    memℓp_gen (p306_l70 finite ⟨a, ha⟩ ⟨b, hb⟩).1
  exact ⟨{ carrier := {a | Memℓp a p}, zero_mem' := zero_memℓp,
           add_mem' := fun ha hb => closed ha hb, smul_mem' := fun c _ ha => ha.const_smul c },
    fun _ => Iff.rfl⟩
abbrev RealPowerSummableSequencesFormALinearSubspace := @exercise_12_25_linear

theorem exercise_12_25_norm (finite : p ≠ ∞) :
    IsNorm ℝ (fun a : RealPowerSequences p => (∑' i, |a i| ^ p.toReal) ^ (1 / p.toReal)) := by
  simp_rw [← example_12_11_4_norm finite]
  exact ⟨norm_nonneg, fun _ => norm_eq_zero, norm_smul, fun a b => (p306_l70 finite a b).2⟩
abbrev TheSeriesFormulaDefinesANormByFiniteMinkowski := @exercise_12_25_norm

theorem exercise_12_23 :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ p : ℝ, 1 ≤ p → ¬ Memℓp a (ENNReal.ofReal p) := by
  let a (i : ℕ) := (Real.log i)⁻¹
  have grows := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨a, grows.inv_tendsto_atTop, ?_⟩
  intro r lower member
  have positive : 0 < r := by linarith
  have sum := member.summable (by rw [ENNReal.toReal_ofReal positive.le]; exact positive)
  rw [ENNReal.toReal_ofReal positive.le] at sum
  apply Real.not_summable_one_div_natCast
  apply sum.of_norm_bounded_eventually_nat
  have slow := (isLittleO_log_rpow_rpow_atTop r (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [grows.eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually slow] with i logPositive estimate
  change 0 < Real.log i at logPositive
  have compare : Real.log i ^ r ≤ (i : ℝ) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg logPositive.le r)] using estimate
  simp only [a, Real.norm_eq_abs, one_div, abs_inv, abs_of_pos logPositive,
    Nat.abs_cast, Real.inv_rpow logPositive.le]
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos logPositive _) compare |>
    fun result => by simpa only [one_div] using result
abbrev ReciprocalLogarithmsVanishWithoutAnyFinitePowerSummability := exercise_12_23

def harmonicRoot (r : ℝ) (i : ℕ) := ((i : ℝ)⁻¹) ^ (1/r)

theorem harmonicThreshold {s : ℝ} (positive : 0 < s) (r : ℝ) :
    Memℓp (harmonicRoot r) (ENNReal.ofReal s) ↔ 1 < (1/r)*s := by
  rw [memℓp_gen_iff (by rw [ENNReal.toReal_ofReal positive.le]; exact positive),
    ENNReal.toReal_ofReal positive.le, ← Real.summable_one_div_nat_rpow]
  apply summable_congr
  intro i
  rw [harmonicRoot, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.rpow_mul
    (by positivity : 0 ≤ (i : ℝ)⁻¹), Real.inv_rpow (by positivity), one_div ((i : ℝ)^_)]

theorem exercise_12_26_example :
    (∀ p : ℝ, 1 < p → Memℓp (harmonicRoot 1) (ENNReal.ofReal p)) ∧
      ¬ Memℓp (harmonicRoot 1) 1 := by
  constructor
  · intro r lower
    simpa using (harmonicThreshold (zero_lt_one.trans lower) 1).mpr (by simpa using lower)
  simpa using mt (harmonicThreshold (s := 1) zero_lt_one 1).mp (by norm_num)
abbrev HarmonicSequenceBelongsToAllHigherPowersButNotTheFirst := exercise_12_26_example

theorem exercise_12_26_strict {r s : ℝ} (lower : 1 ≤ r) (order : r < s) :
    {a : ℕ → ℝ | Memℓp a (ENNReal.ofReal r)} ⊂ {a | Memℓp a (ENNReal.ofReal s)} := by
  have positive := zero_lt_one.trans_le lower
  refine ⟨fun _ member => Memℓp.of_exponent_ge member (ENNReal.ofReal_le_ofReal order.le),
    fun reverse => ?_⟩
  have witness := (harmonicThreshold (positive.trans order) r).mpr (by
    rw [one_div, inv_mul_eq_div, one_lt_div positive]; exact order)
  have impossible := (harmonicThreshold positive r).mp (reverse witness)
  rw [one_div, inv_mul_cancel₀ positive.ne'] at impossible
  exact lt_irrefl _ impossible
abbrev FractionalRootsOfTheHarmonicSequenceSeparateEveryOrderedPairOfExponents :=
  @exercise_12_26_strict

end OSearcoid.MetricSpaces.Chapter12
