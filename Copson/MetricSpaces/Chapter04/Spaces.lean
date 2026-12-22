import Copson.MetricSpaces.Chapter04.Sequences
import Copson.MetricSpaces.Chapter02.PowerSequences
import Copson.MetricSpaces.Chapter02.ComplexSpaces
import Copson.MetricSpaces.Chapter02.Exercises

noncomputable section
open Set Filter Topology
open scoped ENNReal
namespace Copson.MetricSpaces.Chapter04
open Chapter02

theorem p061_l19 : CompleteSpace ℝ := Chapter01.p022_l20
abbrev CompleteRealLine := p061_l19

theorem p061_l19_b : CompleteSpace ℂ := inferInstance
abbrev CompleteComplexPlane := p061_l19_b

theorem p061_l23 {z : ℕ → ℂ} (cauchy : CauchySeq z) :
    CauchySeq (fun n => (z n).re) ∧ CauchySeq (fun n => (z n).im) ∧
    ∃ x y : ℝ, Tendsto (fun n => (z n).re) atTop (𝓝 x) ∧
      Tendsto (fun n => (z n).im) atTop (𝓝 y) ∧ Tendsto z atTop (𝓝 (x + y * Complex.I)) := by
  obtain ⟨limit, converges⟩ := cauchySeq_tendsto_of_complete cauchy
  have realPart := Complex.continuous_re.continuousAt.tendsto.comp converges
  have imaginaryPart := Complex.continuous_im.continuousAt.tendsto.comp converges
  exact ⟨realPart.cauchySeq, imaginaryPart.cauchySeq, limit.re, limit.im, realPart,
    imaginaryPart, by rwa [Complex.re_add_im]⟩
abbrev ComplexCoordinateLimits := @p061_l23

theorem p061_l29 (X Y : Type*) [MetricSpace X] [MetricSpace Y] [CompleteSpace X]
    [CompleteSpace Y] : CompleteSpace (WithLp 2 (X × Y)) ∧
      ∀ x y : X × Y, dist (WithLp.toLp 2 x) (WithLp.toLp 2 y) =
        Real.sqrt (dist x.1 y.1 ^ 2 + dist x.2 y.2 ^ 2) := by
  refine ⟨inferInstance, fun x y => ?_⟩
  rw [WithLp.prod_dist_eq_add (by norm_num : 0 < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow] <;> rfl
abbrev CompleteQuadraticProduct := p061_l29

theorem p061_l33 (n : ℕ) : CompleteSpace (EuclideanSpace ℝ (Fin n)) := inferInstance
abbrev CompleteFiniteEuclideanSpace := p061_l33

abbrev p062_l02 (K : Type*) [RCLike K] := lp (fun _ : ℕ => K) 2
abbrev SquareSequences := p062_l02

variable {K : Type*} [RCLike K]

lemma squareSum (x : SquareSequences K) : HasSum (fun i => ‖x i‖ ^ 2) (‖x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) x

theorem p062_l04 (x y : SquareSequences K) :
    dist x y = Real.sqrt (∑' i, ‖x i - y i‖ ^ 2) := by
  change dist x y = Real.sqrt (∑' i, ‖(x - y) i‖ ^ 2)
  rw [(squareSum (x - y)).tsum_eq, Real.sqrt_sq (norm_nonneg _), dist_eq_norm]
abbrev SquareSummableDistance := @p062_l04

theorem p062_l06 : CompleteSpace (SquareSequences ℂ) := inferInstance
abbrev CompleteComplexSquareSequences := p062_l06

theorem p062_l10 (x y : SquareSequences K) (i : ℕ) : ‖x i - y i‖ ≤ dist x y := by
  rw [dist_eq_norm]
  exact lp.norm_apply_le_norm (by norm_num) (x - y) i
abbrev CoordinateDistanceBound := @p062_l10

theorem p062_l12 {terms : ℕ → SquareSequences ℂ} (cauchy : CauchySeq terms) :
    ∃ limit : SquareSequences ℂ, (∀ i, Tendsto (fun n => terms n i) atTop (𝓝 (limit i))) ∧
      Tendsto terms atTop (𝓝 limit) := by
  obtain ⟨limit, converges⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨limit, fun i => Metric.tendsto_nhds.mpr fun ε positive => ?_, converges⟩
  filter_upwards [Metric.tendsto_nhds.mp converges ε positive] with n near
  rw [dist_eq_norm]
  exact (p062_l10 _ _ _).trans_lt near
abbrev SquareSequenceCoordinateLimits := @p062_l12

lemma partialSquareBound (x : SquareSequences K) (count : ℕ) :
    ∑ i ∈ Finset.range count, ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [← (squareSum x).tsum_eq]
  exact (squareSum x).summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)

theorem p062_l14 {x y : SquareSequences ℂ} {ε : ℝ} (near : dist x y < ε) (count : ℕ) :
    ∑ i ∈ Finset.range count, ‖x i - y i‖ ^ 2 < ε ^ 2 := by
  rw [dist_eq_norm] at near
  exact (partialSquareBound (x - y) count).trans_lt
    (pow_lt_pow_left₀ near (norm_nonneg _) (by norm_num))
abbrev StrictPartialSquareBound := @p062_l14

theorem p062_l16 {terms : ℕ → SquareSequences ℂ} {limit : SquareSequences ℂ}
    (converges : Tendsto terms atTop (𝓝 limit)) {start : ℕ} {ε : ℝ}
    (bound : ∀ n ≥ start, ∀ m > n, dist (terms m) (terms n) < ε)
    {n : ℕ} (late : n ≥ start) :
    dist limit (terms n) ≤ ε ∧
    (∀ count, ∑ i ∈ Finset.range count, ‖limit i - terms n i‖ ^ 2 ≤ ε ^ 2) ∧
    ∃ total ≤ ε ^ 2, HasSum (fun i => ‖limit i - terms n i‖ ^ 2) total := by
  have near : dist limit (terms n) ≤ ε :=
    le_of_tendsto (converges.dist tendsto_const_nhds)
      ((eventually_gt_atTop n).mono fun m later => (bound n late m later).le)
  refine ⟨near, ?_⟩
  rw [dist_eq_norm] at near
  have squared := pow_le_pow_left₀ (norm_nonneg _) near 2
  exact ⟨fun count => (partialSquareBound (limit - terms n) count).trans squared,
    _, squared, squareSum (limit - terms n)⟩
abbrev WeakLimitAndSeriesBounds := @p062_l16

theorem p062_l22 {x y : SquareSequences ℂ} {ε : ℝ} (near : dist x y ≤ ε) (count : ℕ) :
    Real.sqrt (∑ i ∈ Finset.range count, ‖x i‖ ^ 2) ≤
      Real.sqrt (∑ i ∈ Finset.range count, ‖x i - y i‖ ^ 2) +
      Real.sqrt (∑ i ∈ Finset.range count, ‖y i‖ ^ 2) ∧
    Real.sqrt (∑ i ∈ Finset.range count, ‖x i - y i‖ ^ 2) +
      Real.sqrt (∑ i ∈ Finset.range count, ‖y i‖ ^ 2) ≤ ε + ‖y‖ := by
  let partialNorm := fun z : SquareSequences ℂ => Real.sqrt (∑ i ∈ Finset.range count, ‖z i‖ ^ 2)
  have smaller (z : SquareSequences ℂ) : partialNorm z ≤ ‖z‖ :=
    (Real.sqrt_le_sqrt (partialSquareBound z count)).trans_eq (Real.sqrt_sq (norm_nonneg _))
  rw [dist_eq_norm] at near
  refine ⟨?_, add_le_add ((smaller (x - y)).trans near) (smaller y)⟩
  have minkowski := Real.Lp_add_le_of_nonneg (Finset.range count) (by norm_num : (1 : ℝ) ≤ 2)
    (fun i _ => norm_nonneg (x i - y i)) (fun i _ => norm_nonneg (y i))
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at minkowski
  apply le_trans _ minkowski
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  exact pow_le_pow_left₀ (norm_nonneg _) (by
    simpa using norm_add_le (x i - y i) (y i)) _
abbrev SquarePartialMinkowski := @p062_l22

theorem p063_l06 (p : ℝ) (exponent : 1 < p) :
    letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal exponent.le⟩
    CompleteSpace (PowerSequences ℂ p) ∧
      ∀ x y : PowerSequences ℂ p, dist x y = PowerDistance p x y := by
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal exponent.le⟩
  refine ⟨inferInstance, fun x y => ?_⟩
  have positive := zero_lt_one.trans exponent
  rw [dist_eq_norm, lp.norm_eq_tsum_rpow (by rw [ENNReal.toReal_ofReal positive.le]; exact positive),
    ENNReal.toReal_ofReal positive.le]
  rfl
abbrev CompleteComplexPowerSequences := p063_l06

end Copson.MetricSpaces.Chapter04
