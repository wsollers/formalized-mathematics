import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # §2.8 · Order and real sequence limits (PDF 82–88)

Position one has index zero. In particular the ratio of consecutive terms starts
at `s 1 / s 0`, whereas division by the position starts at `s 0 / (0 + 1)`.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Topology

theorem theorem_2_18 (s t : ℕ → ℝ) (S T : ℝ) (hs : Tendsto s atTop (𝓝 S))
    (ht : Tendsto t atTop (𝓝 T)) (hst : ∀ n, s n ≤ t n) : S ≤ T := by
  exact le_of_tendsto_of_tendsto' hs ht hst

abbrev TermwiseOrderPassesToLimits := theorem_2_18

theorem p083_l18 (S T : ℝ) : (∀ ε : ℝ, 0 < ε → -ε < T - S) ↔ S ≤ T := by
  constructor
  · intro h
    by_contra! hlt
    linarith [h (S - T) (sub_pos.mpr hlt)]
  · intro h ε hε
    linarith

abbrev ArbitrarilySmallNegativeLowerBounds := p083_l18

theorem note_2_8_1 :
    ∃ s t : ℕ → ℝ, (∀ n, s n < 0 ∧ 0 < t n) ∧
      Tendsto s atTop (𝓝 0) ∧ Tendsto t atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n => -(1 / ((n : ℝ) + 1)), fun n => 1 / ((n : ℝ) + 1), ?_, ?_, h⟩
  · intro n
    exact ⟨neg_lt_zero.mpr (by positivity), by positivity⟩
  · simpa only [neg_zero] using h.neg

abbrev OppositeSignsAndSameZeroLimit := note_2_8_1

theorem p083_l22 :
    ∃ (s t : ℕ → ℝ) (L : ℝ), (∀ n, s n < t n) ∧
      Tendsto s atTop (𝓝 L) ∧ Tendsto t atTop (𝓝 L) := by
  obtain ⟨s, t, h, hs, ht⟩ := note_2_8_1
  exact ⟨s, t, 0, fun n => (h n).1.trans (h n).2, hs, ht⟩

abbrev StrictTermwiseOrderCanCollapse := p083_l22

theorem corollary_2_19 (s : ℕ → ℝ) (S a b : ℝ) (hs : Tendsto s atTop (𝓝 S))
    (h : ∀ n, a ≤ s n ∧ s n ≤ b) : a ≤ S ∧ S ≤ b := by
  exact ⟨theorem_2_18 (fun _ => a) s a S tendsto_const_nhds hs (fun n => (h n).1),
    theorem_2_18 s (fun _ => b) S b hs tendsto_const_nhds (fun n => (h n).2)⟩

abbrev ClosedBoundsSurviveLimits := corollary_2_19

theorem p084_l13 (s : ℕ → ℝ) (S a b : ℝ) (hs : Tendsto s atTop (𝓝 S))
    (h : ∀ n, a < s n ∧ s n < b) : a ≤ S ∧ S ≤ b := by
  exact corollary_2_19 s S a b hs fun n => ⟨(h n).1.le, (h n).2.le⟩

abbrev StrictBoundsGiveClosedBounds := p084_l13

theorem p084_l16 :
    ∃ s t : ℕ → ℝ, (∀ n, s n ∈ Set.Ioo (0 : ℝ) 2 ∧ t n ∈ Set.Ioo (0 : ℝ) 2) ∧
      Tendsto s atTop (𝓝 0) ∧ Tendsto t atTop (𝓝 2) := by
  let s (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨s, fun n => 2 - s n, ?_, hs, ?_⟩
  · intro n
    have h₁ : 0 < s n := by unfold s; positivity
    have h₂ : s n < 2 := by
      unfold s
      apply (div_lt_iff₀ (show 0 < (n : ℝ) + 1 by positivity)).mpr
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨⟨h₁, h₂⟩, ⟨sub_pos.mpr h₂, sub_lt_self _ h₁⟩⟩
  · simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub hs

abbrev EitherEndpointCanBeAttainedInTheLimit := p084_l16

theorem p084_l20 :
    ∃ x : ℕ → ℝ, (∀ n, -1 ≤ x n ∧ x n ≤ 1) ∧ ¬ ∃ L, Tendsto x atTop (𝓝 L) := by
  refine ⟨fun n => (-1 : ℝ) ^ n, fun n => abs_le.mp (abs_neg_one_pow (α := ℝ) n).le, ?_⟩
  rintro ⟨L, h⟩
  simp only [Metric.tendsto_atTop, Real.dist_eq] at h
  obtain ⟨N, hN⟩ := h 1 zero_lt_one
  have h₁ := abs_lt.mp (hN N le_rfl)
  have h₂ := abs_lt.mp (hN (N + 1) (Nat.le_succ N))
  rw [pow_succ, mul_neg_one] at h₂
  rcases neg_one_pow_eq_or ℝ N with he | he <;> rw [he] at h₁ h₂ <;> linarith

abbrev DifferentConstantBoundsDoNotForceConvergence := p084_l20

theorem theorem_2_20 (s x t : ℕ → ℝ) (L : ℝ) (hs : Tendsto s atTop (𝓝 L))
    (ht : Tendsto t atTop (𝓝 L)) (h : ∀ n, s n ≤ x n ∧ x n ≤ t n) :
    Tendsto x atTop (𝓝 L) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hs ht (fun n => (h n).1) (fun n => (h n).2)

abbrev SqueezeRealSequence := theorem_2_20

theorem p085_l26 (θ : ℝ) (n : ℕ) :
    -1 / ((n : ℝ) + 1) ≤ Real.sin (((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) ∧
    Real.sin (((n : ℝ) + 1) * θ) / ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
  exact ⟨div_le_div_of_nonneg_right (Real.neg_one_le_sin _) (by positivity),
    div_le_div_of_nonneg_right (Real.sin_le_one _) (by positivity)⟩

abbrev SineQuotientBounds := p085_l26

private theorem constant_over_positions (c : ℝ) :
    Tendsto (fun n : ℕ => c / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  simpa using (tendsto_add_atTop_iff_nat 1).mpr (tendsto_const_div_atTop_nhds_zero_nat c)

theorem example_2_21 (θ : ℝ) :
    Tendsto (fun n : ℕ => Real.sin (((n : ℝ) + 1) * θ) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  exact theorem_2_20 _ _ _ 0 (constant_over_positions (-1)) (constant_over_positions 1)
    (p085_l26 θ)

abbrev SineOverPositionVanishes := example_2_21

theorem p086_l06 (x : ℝ) : |x| = max x (-x) := by
  exact abs_eq_max_neg

abbrev AbsoluteValueInTermsOfOrder := p086_l06

theorem p086_l26 (x S : ℝ) : abs (|x| - |S|) ≤ |x - S| := by
  exact abs_abs_sub_abs_le_abs_sub _ _

abbrev AbsoluteValueErrorBound := p086_l26

theorem theorem_2_22 (s : ℕ → ℝ) (S : ℝ) (hs : Tendsto s atTop (𝓝 S)) :
    Tendsto (fun n => |s n|) atTop (𝓝 |S|) := by
  exact hs.abs

abbrev LimitOfAbsoluteValues := theorem_2_22

theorem p087_l06 (x y : ℝ) :
    max x y = (x + y) / 2 + |x - y| / 2 ∧
    min x y = (x + y) / 2 - |x - y| / 2 := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    constructor <;> linarith
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    constructor <;> linarith

abbrev TwoExtremaFromAbsoluteDifference := p087_l06

theorem corollary_2_23 (s t : ℕ → ℝ) (S T : ℝ)
    (hs : Tendsto s atTop (𝓝 S)) (ht : Tendsto t atTop (𝓝 T)) :
    Tendsto (fun n => max (s n) (t n)) atTop (𝓝 (max S T)) ∧
    Tendsto (fun n => min (s n) (t n)) atTop (𝓝 (min S T)) := by
  exact ⟨hs.max ht, hs.min ht⟩

abbrev LimitsOfTermwiseExtrema := corollary_2_23

theorem exercise_2_8_1 :
    ∃ (s t : ℕ → ℝ) (S T : ℝ), (∀ n, s n < t n) ∧
      Tendsto s atTop (𝓝 S) ∧ Tendsto t atTop (𝓝 T) ∧
      (∀ ε : ℝ, 0 < ε → -ε < T - S) ∧ ¬ S < T := by
  obtain ⟨s, t, L, h, hs, ht⟩ := p083_l22
  exact ⟨s, t, L, L, h, hs, ht, (p083_l18 L L).mpr le_rfl, lt_irrefl L⟩

abbrev StrictComparisonOnlyGivesNonnegativeGap := exercise_2_8_1

theorem exercise_2_8_2 (s : ℕ → ℝ) (a b : ℝ) (h : ∀ n, s n ∈ Set.Icc a b) :
    Tendsto (fun n : ℕ => s n / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  refine theorem_2_20 _ _ _ 0 (constant_over_positions a) (constant_over_positions b) ?_
  intro n
  exact ⟨div_le_div_of_nonneg_right (h n).1 (by positivity),
    div_le_div_of_nonneg_right (h n).2 (by positivity)⟩

abbrev BoundedTermsOverPositionsVanish := exercise_2_8_2

/- Comparing limits can identify a candidate only after convergence is supplied.
   The second conjunct establishes existence independently by squeezing. -/
theorem exercise_2_8_3 (s x t : ℕ → ℝ) (L : ℝ) (hs : Tendsto s atTop (𝓝 L))
    (ht : Tendsto t atTop (𝓝 L)) (h : ∀ n, s n ≤ x n ∧ x n ≤ t n) :
    (∀ X, Tendsto x atTop (𝓝 X) → X = L) ∧ (∃ X, Tendsto x atTop (𝓝 X)) := by
  refine ⟨fun X hx => ?_, L, theorem_2_20 s x t L hs ht h⟩
  exact le_antisymm (theorem_2_18 x t X L hx ht (fun n => (h n).2))
    (theorem_2_18 s x L X hs hx (fun n => (h n).1))

abbrev IdentifyingALimitVersusProvingExistence := exercise_2_8_3

theorem exercise_2_8_4 (s t : ℕ → ℝ) (h : ∀ n, s n ≤ t n) (hs : Tendsto s atTop atTop) :
    Tendsto t atTop atTop := by
  exact tendsto_atTop_mono h hs

abbrev LargerTermsAlsoGrowWithoutBound := exercise_2_8_4

theorem exercise_2_8_5 (s : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (h : Tendsto (fun n : ℕ => s n / ((n : ℝ) + 1)) atTop (𝓝 L)) :
    Tendsto s atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa [Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  exact (h.pos_mul_atTop hL hn).congr fun n => div_mul_cancel₀ _ (by positivity)

abbrev PositiveLinearRateForcesGrowth := exercise_2_8_5

theorem exercise_2_8_6 (s t : ℕ → ℝ) (α : ℝ) (hs : ∀ n, 0 < s n) (ht : ∀ n, 0 < t n)
    (h : Tendsto (fun n => s n / t n) atTop (𝓝 α)) (hsTop : Tendsto s atTop atTop) :
    0 ≤ α ∧ Tendsto t atTop atTop := by
  have hα : 0 ≤ α :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds h (fun n => (div_pos (hs n) (ht n)).le)
  have hc : 0 < α + 1 := by positivity
  refine ⟨hα, tendsto_atTop_mono' atTop ?_ (hsTop.atTop_div_const hc)⟩
  filter_upwards [h.eventually (gt_mem_nhds (lt_add_one α))] with n hn
  exact (div_le_iff₀' hc).mpr ((div_lt_iff₀ (ht n)).mp hn).le

abbrev FinitePositiveTermRatioTransfersGrowth := exercise_2_8_6

theorem exercise_2_8_7 (s t : ℕ → ℝ) (_hs : ∀ n, 0 < s n) (ht : ∀ n, 0 < t n)
    (h : Tendsto (fun n => s n / t n) atTop atTop) (htTop : Tendsto t atTop atTop) :
    Tendsto s atTop atTop := by
  exact (h.atTop_mul_atTop₀ htTop).congr fun n => div_mul_cancel₀ _ (ht n).ne'

abbrev GrowingRatioAndDenominatorForceGrowth := exercise_2_8_7

theorem exercise_2_8_8 (s t : ℕ → ℝ) (hs : ∀ n, 0 < s n) (ht : ∀ n, 0 < t n)
    (h : Tendsto (fun n => s n / t n) atTop atTop) (hb : BddAbove (Set.range s)) :
    Tendsto t atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_const_nhds (x := M)).div_atTop h) (fun n => (ht n).le) ?_
  intro n
  calc
    t n = s n / (s n / t n) := (div_div_cancel₀ (hs n).ne').symm
    _ ≤ M / (s n / t n) :=
      div_le_div_of_nonneg_right (hM (Set.mem_range_self n)) (div_pos (hs n) (ht n)).le

abbrev GrowingRatioAndBoundedNumeratorForceDecay := exercise_2_8_8

theorem note_2_8_9 (s : ℕ → ℝ) (L r : ℝ) (hs : ∀ n, 0 < s n)
    (h : Tendsto (fun n => s (n + 1) / s n) atTop (𝓝 L)) (hL : L < r) (_hr : r < 1) :
    ∃ N : ℕ, (∀ n ≥ N, s (n + 1) < r * s n) ∧
      ∀ k : ℕ, s (N + (k + 1)) < r ^ (k + 1) * s N := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds hL))
  have step (n : ℕ) (hn : N ≤ n) : s (n + 1) < r * s n :=
    (div_lt_iff₀ (hs n)).mp (hN n hn)
  have hr : 0 < r := (div_pos (hs (N + 1)) (hs N)).trans (hN N le_rfl)
  refine ⟨N, step, ?_⟩
  intro k
  induction k with
  | zero => simpa using step N le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ' r (k + 1), mul_assoc]
    exact (step _ (Nat.le_add_right _ _)).trans (mul_lt_mul_of_pos_left ih hr)

abbrev ContractingRatioGeometricUpperBound := note_2_8_9

theorem exercise_2_8_9 (s : ℕ → ℝ) (L : ℝ) (hs : ∀ n, 0 < s n)
    (h : Tendsto (fun n => s (n + 1) / s n) atTop (𝓝 L)) (hL : L < 1) :
    Tendsto s atTop (𝓝 0) := by
  obtain ⟨r, h₁, h₂⟩ := exists_between hL
  obtain ⟨N, step, bound⟩ := note_2_8_9 s L r hs h h₁ h₂
  have hr : 0 < r := (div_pos (hs (N + 1)) (hs N)).trans ((div_lt_iff₀ (hs N)).mpr
    (step N le_rfl))
  have hp : Tendsto (fun k : ℕ => r ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le h₂)
  have hg : Tendsto (fun k : ℕ => r ^ (k + 1) * s N) atTop (𝓝 0) := by
    simpa only [zero_mul] using hp.mul_const (s N)
  apply (tendsto_add_atTop_iff_nat (N + 1)).mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun k => (hs _).le) ?_
  intro k
  dsimp only
  rw [show k + (N + 1) = N + (k + 1) by omega]
  exact (bound k).le

abbrev RatioBelowOneImpliesDecay := exercise_2_8_9

theorem note_2_8_10 (s : ℕ → ℝ) (L r : ℝ) (hs : ∀ n, 0 < s n)
    (h : Tendsto (fun n => s (n + 1) / s n) atTop (𝓝 L)) (hr : 1 < r) (hL : r < L) :
    ∃ N : ℕ, (∀ n ≥ N, r * s n < s (n + 1)) ∧
      ∀ k : ℕ, r ^ (k + 1) * s N < s (N + (k + 1)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually (lt_mem_nhds hL))
  have step (n : ℕ) (hn : N ≤ n) : r * s n < s (n + 1) :=
    (lt_div_iff₀ (hs n)).mp (hN n hn)
  refine ⟨N, step, ?_⟩
  intro k
  induction k with
  | zero => simpa using step N le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ' r (k + 1), mul_assoc]
    exact (mul_lt_mul_of_pos_left ih (zero_lt_one.trans hr)).trans (step _ (Nat.le_add_right _ _))

abbrev ExpandingRatioGeometricLowerBound := note_2_8_10

theorem exercise_2_8_10 (s : ℕ → ℝ) (L : ℝ) (hs : ∀ n, 0 < s n)
    (h : Tendsto (fun n => s (n + 1) / s n) atTop (𝓝 L)) (hL : 1 < L) :
    Tendsto s atTop atTop := by
  obtain ⟨r, h₁, h₂⟩ := exists_between hL
  obtain ⟨N, _, bound⟩ := note_2_8_10 s L r hs h h₁ h₂
  have hp : Tendsto (fun k : ℕ => r ^ (k + 1)) atTop atTop :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_pow_atTop_atTop_of_one_lt h₁)
  apply (tendsto_add_atTop_iff_nat (N + 1)).mp
  refine tendsto_atTop_mono ?_ (hp.atTop_mul_const (hs N))
  intro k
  rw [show k + (N + 1) = N + (k + 1) by omega]
  exact (bound k).le

abbrev RatioAboveOneImpliesGrowth := exercise_2_8_10

end Bruckner.ElementaryRealAnalysis.Chapter02
