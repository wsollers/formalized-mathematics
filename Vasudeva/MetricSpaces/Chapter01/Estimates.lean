import Vasudeva.MetricSpaces.Chapter01.Sphere
import Vasudeva.MetricSpaces.Chapter01.Completion

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter01
open Set Filter Topology
open scoped ENNReal

theorem p034_l39 (u : ℕ → ℝ) (x : ℝ) : Tendsto u atTop (𝓝 x) ↔
    ∀ ε > 0, ∃ N, ∀ n ≥ N, |u n - x| < ε := by
  simp only [Metric.tendsto_atTop, Real.dist_eq]
abbrev RealEpsilonTest := p034_l39

theorem p036_l69 {n : ℕ} (x y : Tuple 2 n) :
    (∑ i, |x i - y i| ^ (2:ℝ)) ^ (1/(2:ℝ)) = dist x y := by
  simp only [PiLp.dist_eq_of_L2, Real.dist_eq, Real.rpow_two, Real.sqrt_eq_rpow]
abbrev PowerTwoIsEuclidean := @p036_l69

theorem p042_l47_counterexample : compress 0 ≠ 1 / (1 + 1 / (0:ℝ)) := by
  norm_num [compress]
abbrev ReciprocalAtZero := p042_l47_counterexample

-- `positive` added because of Errata Vasudeva-010.
theorem p042_l47_corrected {t : ℝ} (positive : 0 < t) : compress t = 1 / (1 + 1/t) := by
  unfold compress; field_simp; ring
abbrev PositiveReciprocalCompression := @p042_l47_corrected

theorem p045_l16 : ∃ u : ℕ → ℝ, Approaches dist u 0 ∧ ¬Approaches discrete u 0 := by
  refine ⟨reciprocal, approaches_dist.mpr tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  intro fixed
  obtain ⟨n, zero⟩ := ((example_1_3_3_iv _ _).mp fixed).exists
  exact (show 0 < reciprocal n by unfold reciprocal; positivity).ne' zero
abbrev MetricDependentConvergence := p045_l16

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem equation_1_11 {E : Type*} [NormedAddCommGroup E] (finite : p ≠ ∞)
    (u : ℕ → PowerSpace E p) (x : PowerSpace E p)
    (coordinates : ∀ i, Tendsto (fun k => u k i) atTop (𝓝 (x i)))
    (tails : ∀ ε > 0, ∃ M, ∀ m ≥ M, ∀ k, ‖u k - cutoff m (u k)‖ < ε)
    (m : ℕ) (ε : ℝ) (bound : ∀ k, ‖u k - cutoff m (u k)‖ < ε/4) :
    ‖x - cutoff m x‖ ≤ ε/4 := by
  have heads : Tendsto (fun k => cutoff m (u k)) atTop (𝓝 (cutoff m x)) := by
    unfold cutoff
    exact tendsto_finsetSum _ fun i _ =>
      ((lp.isometry_single i).continuous.tendsto _).comp (coordinates i)
  exact le_of_tendsto ((theorem_1_3_4 finite u x coordinates tails).sub heads).norm
    (Eventually.of_forall fun k => (bound k).le)
abbrev LimitTailEstimate := @equation_1_11

theorem p052_l53 {m n : ℕ} (order : n ≤ m) (t : UnitSegment) :
    rationalCurve m t - rationalCurve n t =
      ((m:ℝ)-n)*t.val^2 / (((m:ℝ)+1+t.val)*((n:ℝ)+1+t.val)) ∧
    dist (rationalCurve m t) (rationalCurve n t) ≤ 1 / ((n:ℝ)+1) := by
  have nonnegative := t.property.1
  have larger : (n:ℝ) ≤ m := by exact_mod_cast order
  have formula : rationalCurve m t - rationalCurve n t =
      ((m:ℝ)-n)*t.val^2 / (((m:ℝ)+1+t.val)*((n:ℝ)+1+t.val)) := by
    simp only [rationalCurve, ContinuousMap.coe_mk]; field_simp; ring
  refine ⟨formula, ?_⟩
  rw [Real.dist_eq, formula, abs_of_nonneg (by positivity)]
  apply le_trans _ (p053_l03 n t).2
  rw [(p053_l03 n t).1, ← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg t.val)
    (add_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) n) zero_le_one) nonnegative)]
abbrev PairwiseRationalCurveError := @p052_l53

theorem equation_1_13 {n : ℕ} (positive : 0 < p.toReal) (x y : Tuple p n)
    {ε : ℝ} (close : dist x y < ε) :
    (∀ i, |x i-y i| < ε) ∧ (∑ i, |x i-y i|^p.toReal) < ε^p.toReal := by
  refine ⟨fun i => by simpa [Real.dist_eq] using (PiLp.dist_apply_le x y i).trans_lt close, ?_⟩
  have raised := Real.rpow_lt_rpow dist_nonneg close positive
  rw [PiLp.dist_eq_sum positive, ← Real.rpow_mul (by positivity), one_div,
    inv_mul_cancel₀ positive.ne', Real.rpow_one] at raised
  simpa only [Real.dist_eq] using raised
abbrev FinitePowerError := @equation_1_13

theorem equation_1_16 (positive : 0 < p.toReal) (x y : PowerSpace ℝ p)
    {ε : ℝ} (close : dist x y < ε) (N : ℕ) :
    ∑ i ∈ Finset.range N, |x i-y i|^p.toReal < ε^p.toReal := by
  rw [dist_eq_norm] at close
  simpa only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] using
    (lp.sum_rpow_le_norm_rpow positive (x-y) (Finset.range N)).trans_lt
      (Real.rpow_lt_rpow (norm_nonneg _) close positive)
abbrev PartialPowerError := @equation_1_16

theorem equation_1_17 {X : Type*} [MetricSpace X] {u : ℕ → X} {x : X}
    (tends : Tendsto u atTop (𝓝 x)) {ε : ℝ} {N : ℕ}
    (tail : ∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < ε) (m : ℕ) (large : N ≤ m) :
    dist (u m) x ≤ ε :=
  le_of_tendsto ((tendsto_const_nhds (x := u m)).dist tends)
    ((eventually_ge_atTop N).mono fun n hn => (tail m large n hn).le)
abbrev LimitOfTailDistances := @equation_1_17

theorem equation_1_18 {a b : ℝ} {u : ℕ → C(Icc a b, ℝ)} {f : C(Icc a b, ℝ)}
    (tends : Tendsto u atTop (𝓝 f)) {ε : ℝ} {N : ℕ}
    (tail : ∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < ε) (m : ℕ) (large : N ≤ m)
    (t : Icc a b) : |u m t - f t| ≤ ε := by
  rw [← Real.dist_eq]
  exact (ContinuousMap.dist_apply_le_dist _).trans (equation_1_17 tends tail m large)
abbrev UniformLimitError := @equation_1_18

theorem p059_l11 {a b : ℝ} {u : ℕ → C(Icc a b, ℝ)} {f : C(Icc a b, ℝ)}
    (tends : Tendsto u atTop (𝓝 f)) {η : ℝ} (positive : 0 < η) :
    ∃ N, ∀ m ≥ N, ∀ t, |u m t - f t| < η/3 := by
  obtain ⟨N, near⟩ := Metric.tendsto_atTop.mp tends (η/3) (by positivity)
  refine ⟨N, fun m large t => ?_⟩
  rw [← Real.dist_eq]
  exact (ContinuousMap.dist_apply_le_dist _).trans_lt (near m large)
abbrev ThirdToleranceApproximation := @p059_l11

theorem p060_l58 (u : ℕ → Option ℂ) (cauchy : CauchyIn chord u)
    (repeats : ∃ᶠ n in atTop, u n = none) : Approaches chord u none := by
  intro ε positive
  obtain ⟨N, tail⟩ := cauchy ε positive
  obtain ⟨m, large, pole⟩ := frequently_atTop.mp repeats N
  exact ⟨N, fun n hn => by rw [← pole]; exact tail n hn m large⟩
abbrev RepeatedPoleLimit := p060_l58

theorem p060_l65 (u : ℕ → ℂ) (cauchy : CauchyIn chord (some ∘ u))
    (unbounded : ¬BddAbove (range fun n => ‖u n‖)) : Approaches chord (some ∘ u) none := by
  have arbitrarilyLarge (N : ℕ) (M : ℝ) : ∃ n ≥ N, M < ‖u n‖ := by
    by_contra! bounded
    obtain ⟨B, before⟩ := ((finite_Iio N).image (fun n => ‖u n‖)).bddAbove
    apply unbounded
    refine ⟨max B M, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases lt_or_ge n N with early | late
    · exact (before (mem_image_of_mem _ (show n ∈ Iio N from early))).trans (le_max_left _ _)
    exact (bounded n late).trans (le_max_right _ _)
  intro ε positive
  obtain ⟨N, close⟩ := cauchy _ (half_pos positive)
  obtain ⟨m, later, far⟩ := arbitrarilyLarge N (2/(ε/2))
  have near : chord (some (u m)) none < ε/2 := by
    rw [(p041_l12 (u m) 0).2, div_lt_iff₀ (Real.sqrt_pos.mpr (scale_pos _))]
    have size : ‖u m‖ ≤ Real.sqrt (scale (u m)) := by
      have sq := Real.sq_sqrt (scale_pos (u m)).le
      unfold scale at *
      nlinarith [Real.sqrt_nonneg (1 + ‖u m‖^2)]
    exact (div_lt_iff₀' (half_pos positive)).mp (far.trans_le size)
  exact ⟨N, fun n large => (example_1_2_2_xiii.triangle _ (some (u m)) none).trans_lt
    (by simpa only [Function.comp_apply, add_halves] using add_lt_add (close n large m later) near)⟩
abbrev UnboundedChordalCauchyLimit := p060_l65

theorem p060_l92 {z w : ℂ} {M ε : ℝ} (first : ‖z‖ < M) (second : ‖w‖ < M)
    (small : chord (some z) (some w) < ε) :
    ‖z-w‖ < ε/2*(1+M^2) ∧ chord (some z) (some w) ≤ 2*‖z-w‖ := by
  have positive := (example_1_2_2_xiii.nonneg _ _).trans_lt small
  have lower (x : ℂ) : 1 ≤ Real.sqrt (scale x) := by
    have sq := Real.sq_sqrt (scale_pos x).le
    unfold scale at *
    nlinarith [Real.sqrt_nonneg (1 + ‖x‖^2)]
  have high (x : ℂ) (bound : ‖x‖ < M) : Real.sqrt (scale x) ≤ Real.sqrt (1+M^2) :=
    Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) bound.le 2) _)
  have upper := mul_le_mul (high z first) (high w second) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [← sq, Real.sq_sqrt (by positivity)] at upper
  have bottom := one_le_mul_of_one_le_of_one_le (lower z) (lower w)
  rw [(p041_l12 z w).1] at small ⊢
  have scaled := ((div_lt_iff₀ (zero_lt_one.trans_le bottom)).mp small).trans_le
    (mul_le_mul_of_nonneg_left upper positive.le)
  exact ⟨by linarith only [scaled], div_le_self (by positivity) bottom⟩
abbrev BoundedChordComparison := @p060_l92

theorem p063_l18 {X : Type*} [MetricSpace X] (u v : Paths X) (m n : ℕ) :
    |dist (u.val n) (v.val n) - dist (u.val m) (v.val m)| ≤
    dist (u.val n) (u.val m) + dist (v.val m) (v.val n) := by
  rw [abs_le]
  constructor <;> linarith [dist_triangle4 (u.val n) (u.val m) (v.val m) (v.val n),
    dist_triangle4 (u.val m) (u.val n) (v.val n) (v.val m),
    dist_comm (u.val m) (u.val n), dist_comm (v.val n) (v.val m)]
abbrev FourPointPathEstimate := @p063_l18

end Vasudeva.MetricSpaces.Chapter01
