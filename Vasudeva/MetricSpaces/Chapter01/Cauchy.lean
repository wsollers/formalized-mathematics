import Vasudeva.MetricSpaces.Chapter01.Sequences
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Instances.Rat

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter01
open Set Filter Topology
open scoped ENNReal
variable {X E : Type*}

def definition_1_4_1 (d : X → X → ℝ) (u : ℕ → X) :=
  ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, d (u m) (u n) < ε
abbrev CauchyIn {X : Type*} := @definition_1_4_1 X

def definition_1_4_5 (d : X → X → ℝ) := ∀ u, CauchyIn d u → ConvergentIn d u
abbrev CompleteFor {X : Type*} := @definition_1_4_5 X

theorem p054_l25 [MetricSpace X] :
    CompleteFor (dist : X → X → ℝ) ↔ CompleteSpace X := by
  constructor
  · intro allLimits
    apply Metric.complete_of_cauchySeq_tendsto
    intro u cauchy
    obtain ⟨x, tends⟩ := allLimits u (Metric.cauchySeq_iff.mp cauchy)
    exact ⟨x, approaches_dist.mp tends⟩
  · intro complete u cauchy
    letI := complete
    obtain ⟨x, tends⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr cauchy)
    exact ⟨x, approaches_dist.mpr tends⟩
abbrev SequentialCompleteness := @p054_l25

theorem p052_l26 [NormedAddCommGroup E] (u : ℕ → E) :
    CauchySeq u ↔ ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, ‖u m - u n‖ < ε := by
  simp only [Metric.cauchySeq_iff, dist_eq_norm]
abbrev NormCauchyCriterion := @p052_l26

theorem proposition_1_4_3 [MetricSpace X] {u : ℕ → X} {x : X}
    (converges : Tendsto u atTop (𝓝 x)) : CauchySeq u := converges.cauchySeq
abbrev ConvergenceImpliesCauchy := @proposition_1_4_3

theorem p051_l33 [MetricSpace X] [CompleteSpace X] (u : ℕ → X) :
    CauchySeq u ↔ ∃ x, Tendsto u atTop (𝓝 x) :=
  ⟨cauchySeq_tendsto_of_complete, fun ⟨_, tends⟩ => tends.cauchySeq⟩
abbrev CompleteCauchyCriterion := @p051_l33

def dyadic (n : ℕ) := 1 - (1/2 : ℝ)^(n+1)

theorem p051_l40 :
    (∀ m n : ℕ, n ≤ m → dist (dyadic n) (dyadic m) =
      (1/2 : ℝ)^(n+1) - (1/2 : ℝ)^(m+1)) ∧ CauchySeq dyadic ∧
      Tendsto dyadic atTop (𝓝 1) := by
  have tends : Tendsto dyadic atTop (𝓝 1) := by
    have zero := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).comp (tendsto_add_atTop_nat 1)
    change Tendsto (fun n : ℕ => 1 - (1/2 : ℝ)^(n+1)) atTop (𝓝 1)
    simpa only [Function.comp_def, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub zero
  refine ⟨fun m n order => ?_, tends.cauchySeq, tends⟩
  have smaller := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num) (Nat.add_le_add_right order 1)
  rw [Real.dist_eq, dyadic, dyadic, abs_of_nonpos (by linarith)]
  ring
abbrev DyadicCauchy := p051_l40

def harmonicSum (n : ℕ) := ∑ i ∈ Finset.range (n+1), 1 / ((i : ℝ) + 1)

theorem p052_l35 (n : ℕ) : 1/2 ≤ harmonicSum (2*n+1) - harmonicSum n := by
  unfold harmonicSum
  rw [show 2*n+1+1 = (n+1)+(n+1) by omega, Finset.sum_range_add, add_sub_cancel_left]
  calc
    (1 : ℝ)/2 = ∑ _i ∈ Finset.range (n+1), 1 / (2*((n : ℝ)+1)) := by
      simp; field_simp
    _ ≤ _ := Finset.sum_le_sum fun i member => by
      have below : (i : ℝ) ≤ n := by
        exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp member)
      push_cast
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
abbrev DoubledHarmonicGap := p052_l35

theorem example_1_4_2_i : ¬CauchySeq harmonicSum := by
  intro cauchy
  obtain ⟨N, near⟩ := Metric.cauchySeq_iff.mp cauchy (1/2) (by norm_num)
  have small := near (2*N+1) (by omega) N le_rfl
  rw [Real.dist_eq] at small
  exact (p052_l35 N).not_gt ((le_abs_self _).trans_lt small)
abbrev HarmonicNotCauchy := example_1_4_2_i

abbrev UnitSegment := Icc (0 : ℝ) 1
def rationalCurve (n : ℕ) : C(UnitSegment, ℝ) :=
  ⟨fun t => ((n : ℝ)+1)*t.val / ((n : ℝ)+1+t.val),
    (continuous_const.mul continuous_subtype_val).div
      (continuous_const.add continuous_subtype_val)
      (fun t => ne_of_gt (add_pos_of_pos_of_nonneg (by positivity) t.property.1))⟩

theorem p053_l03 (n : ℕ) (t : UnitSegment) :
    dist (rationalCurve n t) t.val = t.val^2 / ((n : ℝ)+1+t.val) ∧
    dist (rationalCurve n t) t.val ≤ 1 / ((n : ℝ)+1) := by
  have nonneg := t.property.1
  have denominator : 0 < (n : ℝ)+1+t.val := by positivity
  have formula : dist (rationalCurve n t) t.val = t.val^2 / ((n : ℝ)+1+t.val) := by
    rw [dist_comm, Real.dist_eq]
    change |t.val - ((n : ℝ)+1)*t.val / ((n : ℝ)+1+t.val)| = _
    rw [show t.val - ((n : ℝ)+1)*t.val / ((n : ℝ)+1+t.val) =
      t.val^2 / ((n : ℝ)+1+t.val) by field_simp; ring, abs_of_nonneg (by positivity)]
  refine ⟨formula, formula.le.trans ?_⟩
  exact div_le_div₀ zero_le_one (pow_le_one₀ nonneg t.property.2) (by positivity)
    (le_add_of_nonneg_right nonneg)
abbrev UniformRationalError := p053_l03

theorem example_1_4_2_ii : CauchySeq rationalCurve ∧
    Tendsto rationalCurve atTop (𝓝 (⟨Subtype.val, continuous_subtype_val⟩ : C(UnitSegment, ℝ))) := by
  suffices tends : Tendsto rationalCurve atTop
      (𝓝 (⟨Subtype.val, continuous_subtype_val⟩ : C(UnitSegment, ℝ))) from ⟨tends.cauchySeq, tends⟩
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (gt_mem_nhds positive)] with n small
  exact (ContinuousMap.dist_le (by positivity : (0 : ℝ) ≤ 1/(n+1 : ℝ))).mpr
    (fun t => (p053_l03 n t).2) |>.trans_lt small
abbrev RationalCurveUniformLimit := example_1_4_2_ii

def definition_1_4_6 [MetricSpace X] (u : ℕ → X) (x : X) :=
  ∃ index : ℕ → ℕ, StrictMono index ∧ Tendsto (u ∘ index) atTop (𝓝 x)
abbrev SubsequentialLimit := @definition_1_4_6

theorem p055_l11 [MetricSpace X] (u : ℕ → X) (x : X) :
    Tendsto u atTop (𝓝 x) ↔ ∀ index : ℕ → ℕ,
      StrictMono index → Tendsto (u ∘ index) atTop (𝓝 x) :=
  ⟨fun tends _ increasing => tends.comp increasing.tendsto_atTop,
    fun all => all id strictMono_id⟩
abbrev AllSubsequenceCriterion := @p055_l11

theorem proposition_1_4_7 [MetricSpace X] {u : ℕ → X} {x : X}
    (cauchy : CauchySeq u) (subsequence : definition_1_4_6 u x) :
    Tendsto u atTop (𝓝 x) := by
  obtain ⟨_, increasing, tends⟩ := subsequence
  exact tendsto_nhds_of_cauchySeq_of_subseq cauchy increasing.tendsto_atTop tends
abbrev CauchySubsequenceLimit := @proposition_1_4_7

theorem p054_l27 (n : ℕ) : CompleteSpace ℝ ∧ CompleteSpace ℂ ∧ CompleteSpace (Tuple 2 n) :=
  ⟨inferInstance, inferInstance, inferInstance⟩
abbrev StandardCompleteSpaces := p054_l27

theorem proposition_1_4_8 (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (Tuple p n) := inferInstance
abbrev CompleteFinitePowerSpace := @proposition_1_4_8

theorem corollary_1_4_9 (n : ℕ) : CompleteSpace (Tuple ∞ n) := proposition_1_4_8 n ∞
abbrev CompleteMaximumSpace := corollary_1_4_9

theorem p056_l46 {n : ℕ} [NeZero n] (u : Fin n → ℝ) :
    Real.sqrt (∑ i, (u i)^2) ≤ ∑ i, |u i| ∧
    (∑ i, |u i|) ≤ n * (⨆ i, |u i|) ∧
    (⨆ i, |u i|) ≤ Real.sqrt (∑ i, (u i)^2) := by
  have below (i : Fin n) : |u i| ≤ ∑ j, |u j| :=
    Finset.single_le_sum (f := fun j => |u j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  refine ⟨Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩, ?_,
    ciSup_le fun i => ?_⟩
  · rw [sq, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by
      simpa [← sq] using mul_le_mul_of_nonneg_left (below i) (abs_nonneg (u i))
  · simpa using Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin n)) (fun i => |u i|)
      (⨆ i, |u i|) (fun i _ => le_ciSup (finite_range (fun j => |u j|)).bddAbove i)
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => u i ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
abbrev ThreeNormBounds := @p056_l46

theorem equation_1_14 {n : ℕ} [NeZero n] (x y : Fin n → ℝ) :
    let euclidean := Real.sqrt (∑ i, (x i-y i)^2)
    let largest := ⨆ i, |x i-y i|
    euclidean ≤ n * largest ∧ n * largest ≤ n * euclidean := by
  obtain ⟨lower, upper, maximum⟩ := p056_l46 (fun i => x i-y i)
  exact ⟨lower.trans upper, mul_le_mul_of_nonneg_left maximum (Nat.cast_nonneg _)⟩
abbrev CompareEuclideanMaximum := @equation_1_14

theorem p056_l94 {n : ℕ} (u : ℕ → Fin n → ℝ) (x : Fin n → ℝ) :
    (CauchySeq (WithLp.toLp 2 ∘ u) ↔ CauchySeq (WithLp.toLp ∞ ∘ u)) ∧
    (Tendsto (WithLp.toLp 2 ∘ u) atTop (𝓝 (WithLp.toLp 2 x)) ↔
      Tendsto (WithLp.toLp ∞ ∘ u) atTop (𝓝 (WithLp.toLp ∞ x))) := by
  have limit (v : Fin n → ℝ) :
      Tendsto (WithLp.toLp 2 ∘ u) atTop (𝓝 (WithLp.toLp 2 v)) ↔
      Tendsto (WithLp.toLp ∞ ∘ u) atTop (𝓝 (WithLp.toLp ∞ v)) :=
    (example_1_3_3_ii (WithLp.toLp 2 ∘ u) (WithLp.toLp 2 v)).trans
      (example_1_3_3_iii (WithLp.toLp ∞ ∘ u) (WithLp.toLp ∞ v)).symm
  refine ⟨?_, limit x⟩
  rw [p051_l33, p051_l33]
  exact ⟨fun ⟨v, tends⟩ => ⟨_, (limit v.ofLp).mp tends⟩,
    fun ⟨v, tends⟩ => ⟨_, (limit v.ofLp).mpr tends⟩⟩
abbrev EquivalentTupleCauchyTests := @p056_l94

theorem proposition_1_4_10 (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (PowerSpace ℝ p) := inferInstance
abbrev CompletePowerSequenceSpace := @proposition_1_4_10

theorem proposition_1_4_11 (E : Type*) [NormedAddCommGroup E] [CompleteSpace E] :
    CompleteSpace (BoundedMaps ℕ E) := inferInstance
abbrev CompleteBoundedSequences := @proposition_1_4_11

theorem proposition_1_4_12 (S E : Type*) [Nonempty S] [NormedAddCommGroup E] [CompleteSpace E] :
    CompleteSpace (BoundedMaps S E) := inferInstance
abbrev CompleteBoundedMaps := @proposition_1_4_12

theorem proposition_1_4_13 (a b : ℝ) (E : Type*) [NormedAddCommGroup E] [CompleteSpace E] :
    CompleteSpace C(Icc a b, E) := inferInstance
abbrev CompleteContinuousMaps := @proposition_1_4_13

theorem example_1_4_14_i (X : Type*) [Nonempty X] :
    CompleteFor (discrete : X → X → ℝ) ∧
      ∀ u : ℕ → X, CauchyIn discrete u → ∃ N, ∀ n ≥ N, u n = u N := by
  classical
  have fixed (u : ℕ → X) (cauchy : CauchyIn discrete u) : ∃ N, ∀ n ≥ N, u n = u N := by
    obtain ⟨N, near⟩ := cauchy 1 zero_lt_one
    exact ⟨N, fun n large => eq_of_discrete_lt_one (near n large N le_rfl)⟩
  refine ⟨fun u cauchy => ?_, fixed⟩
  obtain ⟨N, same⟩ := fixed u cauchy
  exact ⟨u N, (example_1_3_3_iv u _).mpr (eventually_atTop.mpr ⟨N, same⟩)⟩
abbrev CompleteDiscreteSpace := @example_1_4_14_i

def reciprocal (n : ℕ) := (1 : ℝ) / (n+1 : ℝ)

theorem example_1_4_14_ii :
    let d := fun m n => dist (reciprocal m) (reciprocal n)
    definition_1_2_1 d ∧ CauchyIn d id ∧ DivergentIn d id ∧ ¬CompleteFor d := by
  intro d
  have tends : Tendsto reciprocal atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have cauchy : CauchyIn d id := Metric.cauchySeq_iff.mp tends.cauchySeq
  have diverges : DivergentIn d id := by
    rintro ⟨n, limit⟩
    have positive : 0 < reciprocal n := by unfold reciprocal; positivity
    exact positive.ne (tendsto_nhds_unique tends (Metric.tendsto_atTop.mpr limit))
  refine ⟨pullMetric (f := reciprocal) ?_, cauchy, diverges, fun all => diverges (all id cauchy)⟩
  intro m n equal
  simpa [reciprocal, one_div] using equal
abbrev IncompleteReciprocalNaturals := example_1_4_14_ii

end Vasudeva.MetricSpaces.Chapter01
