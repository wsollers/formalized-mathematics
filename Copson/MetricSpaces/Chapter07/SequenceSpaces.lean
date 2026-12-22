import Copson.MetricSpaces.Chapter04.SequenceExercises
import Copson.MetricSpaces.Chapter04.WeightedProducts
import Copson.MetricSpaces.Chapter02.PowerSequences
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

noncomputable section
open Filter Set Topology
open scoped ENNReal
namespace Copson.MetricSpaces.Chapter07
open Chapter02 Chapter04

variable {K : Type*} [RCLike K]

abbrev p092_l14 (K : Type*) [RCLike K] := Set (ℕ → K)
abbrev SequenceSpace := p092_l14

abbrev p092_l18 := @Chapter02.p032_l21
abbrev GeneralSequenceMetric := @p092_l18

abbrev p092_l21 := @Chapter02.p032_l26
abbrev BoundedSequencesSupDistance := @p092_l21

def p092_l24 (K : Type*) [RCLike K] : Set (BoundedSequences K) :=
  {terms | ∃ value, Tendsto terms atTop (𝓝 value)}
abbrev Converging := p092_l24

def p092_l25 (K : Type*) [RCLike K] : Set (BoundedSequences K) :=
  {terms | Tendsto terms atTop (𝓝 0)}
abbrev Vanishing := p092_l25

theorem p092_l25_b : Vanishing K ⊆ Converging K := fun _ limit => ⟨0, limit⟩
abbrev VanishingSequencesConverge := @p092_l25_b

theorem p092_l26 (K : Type*) [RCLike K] (weight : ℕ → ℝ)
    (positive : ∀ i, 0 < weight i) (finite : Summable weight) :
    CompleteFor (WeightedDistance (K := K) weight) := by
  intro terms cauchy
  have coordinates (i : ℕ) : CauchySeq (fun n => terms n i) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε small
    have valid := positive i
    obtain ⟨start, bound⟩ := cauchy (weight i * (ε / (1 + ε))) (by positivity)
    refine ⟨start, fun m lateM n lateN => ?_⟩
    have short := ((Chapter02.p032_l20 positive finite (terms m) (terms n)).le_tsum i
      (fun j _ => by have := positive j; positivity)).trans_lt (bound m lateM n lateN)
    have comparison := (mul_lt_mul_iff_right₀ valid).mp short
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at comparison
    rw [dist_eq_norm]
    nlinarith
  choose limit converges using fun i => cauchySeq_tendsto_of_complete (coordinates i)
  refine ⟨limit, ?_⟩
  let cost := fun n i => weight i * (‖terms n i - limit i‖ / (1 + ‖terms n i - limit i‖))
  have vanishes (i : ℕ) : Tendsto (fun n => cost n i) atTop (𝓝 0) := by
    have individual := tendsto_iff_dist_tendsto_zero.mp (converges i)
    simpa [cost, dist_eq_norm] using (tendsto_const_nhds (x := weight i)).mul
      (individual.div ((tendsto_const_nhds (x := (1 : ℝ))).add individual) (by norm_num))
  have result := tendsto_tsum_of_dominated_convergence (f := cost) (g := fun _ => 0)
    finite vanishes (Eventually.of_forall fun n i => by
      have := positive i
      unfold cost
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right this.le (div_le_one_of_le₀ (by linarith) (by positivity)))
  rw [tsum_zero] at result
  exact result
abbrev CompleteGeneralSequenceSpace := @p092_l26

theorem p092_l26_b (K : Type*) [RCLike K] : CompleteSpace (BoundedSequences K) :=
  inferInstance
abbrev CompleteBoundedSequenceSpace := p092_l26_b

private lemma coordinateBound (x y : BoundedSequences K) (i : ℕ) :
    dist (x i) (y i) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  exact lp.norm_apply_le_norm (by simp) (x - y) i

theorem p092_l26_c (K : Type*) [RCLike K] : CompleteSpace (Converging K) := by
  apply Chapter04.exercise_4_1_ii
  apply isClosed_of_closure_subset
  intro x adherent
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε positive
  obtain ⟨y, ⟨value, limit⟩, near⟩ := Metric.mem_closure_iff.mp adherent (ε / 3) (by positivity)
  obtain ⟨start, bound⟩ := Metric.cauchySeq_iff.mp limit.cauchySeq (ε / 3) (by positivity)
  refine ⟨start, fun m lateM n lateN => ?_⟩
  apply lt_of_le_of_lt (dist_triangle4 _ (y m) (y n) _)
  rw [dist_comm (y n) (x n)]
  linarith [coordinateBound x y m, coordinateBound x y n, bound m lateM n lateN]
abbrev CompleteConvergingSequenceSpace := p092_l26_c

theorem p092_l26_d (K : Type*) [RCLike K] : CompleteSpace (Vanishing K) := by
  apply Chapter04.exercise_4_1_ii
  apply isClosed_of_closure_subset
  intro x adherent
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  obtain ⟨y, vanishes, near⟩ := Metric.mem_closure_iff.mp adherent (ε / 2) (by positivity)
  filter_upwards [Metric.tendsto_nhds.mp vanishes (ε / 2) (by positivity)] with i small
  exact (dist_triangle _ (y i) _).trans_lt (by linarith [coordinateBound x y i])
abbrev CompleteNullSequenceSpace := p092_l26_d

theorem p092_l27 (p : ℝ) (exponent : 1 ≤ p) (x : ℕ → K) :
    Memℓp x (ENNReal.ofReal p) ↔ Summable (fun i => ‖x i‖ ^ p) := by
  have realPower := ENNReal.toReal_ofReal (zero_le_one.trans exponent)
  rw [memℓp_gen_iff (by rw [realPower]; linarith : 0 < (ENNReal.ofReal p).toReal), realPower]
abbrev PowerMembershipIncludingOne := @p092_l27

theorem p092_l29 (K : Type*) [RCLike K] (p : ℝ) (exponent : 1 ≤ p) :
    IsMetric (PowerDistance (K := K) p) ∧ CompleteFor (PowerDistance (K := K) p) := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal exponent⟩
  have realPower := ENNReal.toReal_ofReal (zero_le_one.trans exponent)
  have same : PowerDistance (K := K) p = dist := by
    funext x y
    rw [dist_eq_norm, lp.norm_eq_tsum_rpow (by rw [realPower]; linarith :
      0 < (ENNReal.ofReal p).toReal), realPower]
    rfl
  rw [same]
  exact ⟨Chapter02.p025_l13, completeFor_iff.mpr inferInstance⟩
abbrev CompletePowerMetricIncludingOne := p092_l29

def p092_l31 (matrix : ℕ → ℕ → K) (input output : ℕ → K) :=
  ∀ row, Tendsto (fun n => ∑ j ∈ Finset.range n, matrix row j * input j) atTop (𝓝 (output row))
abbrev MatrixTransform := @p092_l31

theorem p093_l05 {matrix : ℕ → ℕ → K} {input : ℕ → K}
    (defined : ∀ row, ∃ value, Tendsto
      (fun n => ∑ j ∈ Finset.range n, matrix row j * input j) atTop (𝓝 value)) :
    ∃! output, MatrixTransform matrix input output := by
  choose output limits using defined
  exact ⟨output, limits, fun other satisfies =>
    funext fun row => tendsto_nhds_unique (satisfies row) (limits row)⟩
abbrev ConvergentRowsDefineMapping := @p093_l05

def p093_l06 (matrix : ℕ → ℕ → K) := ∀ row, (Function.support (matrix row)).Finite
abbrev RowFinite := @p093_l06

theorem p093_l07 {matrix : ℕ → ℕ → K} (finite : RowFinite matrix) (input : ℕ → K) :
    ∃! output, MatrixTransform matrix input output := by
  apply p093_l05
  intro row
  have summable : Summable (fun i => matrix row i * input i) :=
    summable_of_ne_finset_zero (s := (finite row).toFinset) fun i outside => by
      simp [Set.Finite.mem_toFinset, Function.mem_support] at outside
      rw [outside, zero_mul]
  exact ⟨_, summable.hasSum.tendsto_sum_nat⟩
abbrev RowFiniteActsOnEverySequence := @p093_l07

def p093_l11 (K : Type*) [RCLike K] (row column : ℕ) : K :=
  if column ≤ row then ((row : K) + 1)⁻¹ else 0
abbrev MeanMatrix := p093_l11

def means (input : ℕ → K) (row : ℕ) :=
  (((row : ℝ) + 1)⁻¹) • ∑ j ∈ Finset.range (row + 1), input j

theorem p093_l13 (input : ℕ → K) : MatrixTransform (MeanMatrix K) input (means input) := by
  intro row
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (row + 1)] with n late
  unfold means
  rw [Finset.smul_sum]
  refine Eq.trans ?_ (Finset.sum_subset (Finset.range_mono late) (f :=
    fun i => MeanMatrix K row i * input i) ?_)
  · apply Finset.sum_congr rfl
    intro i member
    simp [MeanMatrix, p093_l11, Nat.le_of_lt_succ (Finset.mem_range.mp member),
      RCLike.real_smul_eq_coe_mul]
  · intro i _ outside
    simp [Finset.mem_range] at outside
    simp [MeanMatrix, p093_l11, show ¬ i ≤ row by omega]
abbrev TriangularMatrixTakesMeans := @p093_l13

theorem p093_l14 {input : ℕ → K} {value : K} (limit : Tendsto input atTop (𝓝 value)) :
    Tendsto (means input) atTop (𝓝 value) := by
  change Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ • ∑ i ∈ Finset.range (n + 1), input i)
    atTop (𝓝 value)
  simpa using (tendsto_add_atTop_iff_nat 1).mpr limit.cesaro_smul
abbrev MeansPreserveLimits := @p093_l14

abbrev p093_l15 (input : ℕ → K) (value : K) := Tendsto (means input) atTop (𝓝 value)
abbrev CesaroLimit := @p093_l15

theorem p093_l14_b : ∃ input : ℕ → ℝ, CesaroLimit input 0 ∧
    ¬ ∃ value, Tendsto input atTop (𝓝 value) := by
  let input := fun n : ℕ => (-1 : ℝ) ^ n
  refine ⟨input, ?_, ?_⟩
  · have partialSum (n : ℕ) : 2 * (∑ i ∈ Finset.range n, input i) = 1 - (-1 : ℝ) ^ n := by
      induction n with
      | zero => simp
      | succ n previous => rw [Finset.sum_range_succ, mul_add, previous, pow_succ]; unfold input; ring
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [means, smul_eq_mul, norm_mul, Real.norm_of_nonneg (by positivity), one_div]
    apply mul_le_of_le_one_right (by positivity)
    rw [Real.norm_eq_abs, abs_le]
    have bounded := abs_le.mp (le_of_eq (show |(-1 : ℝ) ^ (n + 1)| = 1 by simp [abs_pow]))
    constructor <;> linarith [partialSum (n + 1)]
  · rintro ⟨value, converges⟩
    have evenIndices : StrictMono (fun n : ℕ => 2 * n) :=
      fun _ _ less => mul_lt_mul_of_pos_left less (by decide)
    have oddIndices : StrictMono (fun n : ℕ => 2 * n + 1) :=
      fun _ _ less => Nat.succ_lt_succ (evenIndices less)
    have even := converges.comp evenIndices.tendsto_atTop
    have odd := converges.comp oddIndices.tendsto_atTop
    have atEven : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 value) := by
      simpa only [Function.comp_def, input, pow_mul, neg_one_sq, one_pow] using even
    have atOdd : Tendsto (fun _ : ℕ => (-1 : ℝ)) atTop (𝓝 value) := by
      have oddValue (n : ℕ) : input (2 * n + 1) = -1 := by
        unfold input
        rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      simpa only [Function.comp_def, oddValue] using odd
    have positive := tendsto_nhds_unique atEven tendsto_const_nhds
    have negative := tendsto_nhds_unique atOdd tendsto_const_nhds
    linarith
abbrev AlternatingCesaroExample := p093_l14_b

end Copson.MetricSpaces.Chapter07
