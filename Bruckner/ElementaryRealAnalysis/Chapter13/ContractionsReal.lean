import Bruckner.ElementaryRealAnalysis.Chapter13.Contractions
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp

/-! §13.9. Strict distance decrease without a uniform factor, and the
cosine iteration. The decimal in Figure 13.5 is a rounded value. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Function Set Real
open scoped NNReal Topology

def p883_l19 (x : ℝ) := x + x⁻¹

abbrev ReciprocalStep := p883_l19

private theorem factorBounds {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    0 < 1 - (x * y)⁻¹ ∧ 1 - (x * y)⁻¹ < 1 := by
  have h : 1 < x * y := by nlinarith
  exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ h),
    sub_lt_self _ (inv_pos.mpr (zero_lt_one.trans h))⟩

theorem p883_l20 {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt p883_l19 (1 - (x ^ 2)⁻¹) x ∧ 0 < |1 - (x ^ 2)⁻¹| ∧ |1 - (x ^ 2)⁻¹| < 1 := by
  refine ⟨?_, ?_⟩
  · rw [sub_eq_add_neg]
    exact (hasDerivAt_id' x).add (hasDerivAt_inv (by linarith : x ≠ 0))
  · have h := factorBounds hx hx
    rw [pow_two, abs_of_pos h.1]
    exact h

abbrev ReciprocalStepDerivativeStrictlyBetweenZeroAndOne := @p883_l20

theorem p883_l25 {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    dist (p883_l19 x) (p883_l19 y) = (1 - (x * y)⁻¹) * dist x y := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have he : p883_l19 x - p883_l19 y = (1 - (x * y)⁻¹) * (x - y) := by
    unfold p883_l19
    field_simp
    <;> ring
  rw [Real.dist_eq, Real.dist_eq, he, abs_mul, abs_of_pos (factorBounds hx hy).1]

abbrev ExactReciprocalStepDistance := @p883_l25

/-- Both arguments escape to infinity off the diagonal. -/
theorem figure_13_4 {ι : Type*} {l : Filter ι} {x y : ι → ℝ}
    (hx : Tendsto x l atTop) (hy : Tendsto y l atTop) (hne : ∀ᶠ i in l, x i ≠ y i) :
    Tendsto (fun i => dist (p883_l19 (x i)) (p883_l19 (y i)) / dist (x i) (y i)) l (𝓝 1) := by
  have ht : Tendsto (fun i => 1 - (x i * y i)⁻¹) l (𝓝 1) := by
    simpa only [Pi.mul_apply, Pi.inv_apply, sub_zero, mul_zero, mul_inv_rev] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        (hy.inv_tendsto_atTop.mul hx.inv_tendsto_atTop)
  refine ht.congr' ?_
  filter_upwards [hx.eventually_ge_atTop 2, hy.eventually_ge_atTop 2, hne] with i hi hj h
  rw [p883_l25 hi hj, mul_div_cancel_right₀ _ (dist_pos.mpr h).ne']

abbrev ReciprocalStepSecantRatioApproachesOne := @figure_13_4

private theorem stepMaps : MapsTo p883_l19 (Ici 2) (Ici 2) := by
  intro x hx
  change 2 ≤ x at hx
  exact hx.trans (le_add_of_nonneg_right (inv_nonneg.mpr (by linarith : 0 ≤ x)))

private theorem stepNotFixed {x : ℝ} (hx : 2 ≤ x) : ¬ IsFixedPt p883_l19 x :=
  (ne_of_gt (lt_add_of_pos_right x (inv_pos.mpr (by linarith : 0 < x))))

theorem example_13_74 :
    IsComplete (Ici (2 : ℝ)) ∧ MapsTo p883_l19 (Ici 2) (Ici 2) ∧
    (∀ x ∈ Ici 2, ¬ IsFixedPt p883_l19 x) ∧
    (∀ x ∈ Ici 2, ∀ y ∈ Ici 2, x ≠ y → dist (p883_l19 x) (p883_l19 y) < dist x y) ∧
    LipschitzOnWith 1 p883_l19 (Ici 2) ∧
    ¬ ∃ K : ℝ≥0, K < 1 ∧ LipschitzOnWith K p883_l19 (Ici 2) := by
  refine ⟨isClosed_Ici.isComplete, stepMaps, fun _ hx => stepNotFixed hx, ?_, ?_, ?_⟩
  · intro x hx y hy hne
    rw [p883_l25 hx hy]
    exact mul_lt_of_lt_one_left (dist_pos.mpr hne) (factorBounds hx hy).2
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [p883_l25 hx hy, NNReal.coe_one]
    exact mul_le_mul_of_nonneg_right (factorBounds hx hy).2.le dist_nonneg
  · rintro ⟨K, hK, hk⟩
    have hc : ContractingWith K (stepMaps.restrict _ _ _) :=
      ⟨hK, LipschitzWith.of_dist_le_mul fun x y => hk.dist_le_mul x.val x.2 y.val y.2⟩
    obtain ⟨x, hx, hf, _⟩ := ContractingWith.exists_fixedPoint' isClosed_Ici.isComplete
      stepMaps hc (show (2 : ℝ) ∈ Ici 2 from mem_Ici.mpr le_rfl) (edist_ne_top _ _)
    exact stepNotFixed hx hf

abbrev StrictDistanceDecreaseDoesNotEnsureExistence := example_13_74

theorem exercise_13_9_2 {x₀ : ℝ} (hx : 2 ≤ x₀) :
    StrictMono (fun n => p883_l19^[n] x₀) ∧ Tendsto (fun n => p883_l19^[n] x₀) atTop atTop ∧
    ¬ CauchySeq (fun n => p883_l19^[n] x₀) ∧
    ¬ ∃ K : ℝ≥0, K < 1 ∧ LipschitzOnWith K p883_l19 (Ici 2) := by
  have hm : StrictMono (fun n => p883_l19^[n] x₀) := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    rw [iterate_succ_apply']
    have h : 2 ≤ p883_l19^[n] x₀ := stepMaps.iterate n (show x₀ ∈ Ici 2 from hx)
    exact lt_add_of_pos_right _ (inv_pos.mpr (by linarith : 0 < p883_l19^[n] x₀))
  have hn : ¬ ∃ x, Tendsto (fun n => p883_l19^[n] x₀) atTop (𝓝 x) := by
    rintro ⟨x, ht⟩
    have h : x ∈ Ici 2 := isClosed_Ici.mem_of_tendsto ht
      (Eventually.of_forall fun n => stepMaps.iterate n (show x₀ ∈ Ici 2 from hx))
    exact stepNotFixed h (isFixedPt_of_tendsto_iterate ht (p883_l20 h).1.continuousAt)
  refine ⟨hm, tendsto_atTop_atTop_of_monotone' hm.monotone ?_,
    fun hc => hn (cauchySeq_tendsto_of_complete hc), example_13_74.2.2.2.2.2⟩
  exact fun hb => hn ⟨_, tendsto_atTop_ciSup hm.monotone hb⟩

abbrev ReciprocalStepOrbitEscapesWithoutGeometricControl := @exercise_13_9_2

private theorem cosRange (x : ℝ) : cos x ∈ Icc (-1) 1 := abs_le.mp (abs_cos_le_one x)

private theorem cosBounded : LipschitzOnWith ‖sin 1‖₊ cos (Icc (-1) 1) := by
  refine (convex_Icc (-1 : ℝ) 1).lipschitzOnWith_of_nnnorm_deriv_le
    (fun x _ => differentiable_cos x) ?_
  intro x hx
  change ‖deriv cos x‖ ≤ ‖sin 1‖
  have h : |x| ≤ 1 := abs_le.mpr hx
  rw [Real.deriv_cos, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [two_le_pi])]
  exact (sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg x, two_le_pi])
    (by linarith [two_le_pi]) h).trans (le_abs_self _)

private theorem sinOneFactor : ‖sin 1‖₊ < 1 := by
  change ‖sin 1‖ < (1 : ℝ)
  simpa only [Real.norm_eq_abs, abs_one] using abs_sin_lt_abs (one_ne_zero : (1 : ℝ) ≠ 0)

theorem p886_l06 : MapsTo cos (Icc (1 / 2) 1) (Icc (1 / 2) 1) := by
  intro x hx
  exact ⟨by nlinarith [one_sub_sq_div_two_le_cos (x := x), hx.1, hx.2], cos_le_one x⟩

abbrev CosinePreservesHalfToOne := p886_l06

theorem exercise_13_9_3 :
    ContractingWith ‖sin 1‖₊ (p886_l06.restrict _ _ _) ∧
    ¬ ∃ K : ℝ≥0, K < 1 ∧ LipschitzOnWith K cos (Icc 0 π) := by
  have hsub : Icc (1 / 2 : ℝ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc (by norm_num) le_rfl
  refine ⟨⟨sinOneFactor, LipschitzWith.of_dist_le_mul fun x y =>
    cosBounded.dist_le_mul x.val (hsub x.2) y.val (hsub y.2)⟩, ?_⟩
  rintro ⟨K, hk, hl⟩
  have h := (hasDerivAt_cos (π / 2)).le_of_lipschitzOn
    (Icc_mem_nhds pi_div_two_pos (by linarith [pi_pos])) hl
  exact (not_le.mpr (NNReal.coe_lt_one.mpr hk)) (by simpa using h)

abbrev CosineContractsOnSmallButNotLargeInterval := exercise_13_9_3

theorem exercise_13_9_4 :
    (¬ ∃ K, ContractingWith K cos) ∧ ContractingWith ‖sin 1‖₊ cos^[2] ∧
    ∃! x, IsFixedPt cos x := by
  have hc : ContractingWith ‖sin 1‖₊ cos^[2] := by
    refine ⟨sinOneFactor, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have h : dist (cos x) (cos y) ≤ dist x y := abs_cos_sub_cos_le x y
    exact (cosBounded.dist_le_mul _ (cosRange x) _ (cosRange y)).trans
      (mul_le_mul_of_nonneg_left h (NNReal.coe_nonneg _))
  refine ⟨?_, hc, hc.fixedPoint _, hc.isFixedPt_fixedPoint_iterate,
    fun _ hx => hc.fixedPoint_unique (hx.iterate 2)⟩
  rintro ⟨K, hk⟩
  exact exercise_13_9_3.2 ⟨K, hk.1, hk.toLipschitzWith.lipschitzOnWith⟩

abbrev SecondCosineIterateContractsOnTheLine := exercise_13_9_4

private theorem cosSeriesBounds {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    (∑ i ∈ Finset.range 6, (-1 : ℝ) ^ i * (x ^ (2 * i) / (Nat.factorial (2 * i) : ℝ))) ≤ cos x ∧
    cos x ≤ ∑ i ∈ Finset.range 7, (-1 : ℝ) ^ i * (x ^ (2 * i) / (Nat.factorial (2 * i) : ℝ)) := by
  let f := fun i : ℕ => x ^ (2 * i) / (Nat.factorial (2 * i) : ℝ)
  have ha : Antitone f := by
    intro i j hij
    have h : 2 * i ≤ 2 * j := Nat.mul_le_mul_left _ hij
    calc
      f j ≤ x ^ (2 * i) / (Nat.factorial (2 * j) : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_of_le_one hx hx' h) (by positivity)
      _ ≤ f i := div_le_div_of_nonneg_left (by positivity)
        (by exact_mod_cast Nat.factorial_pos (2 * i)) (by exact_mod_cast Nat.factorial_le h)
  have ht : Tendsto (fun n => ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * f i) atTop (𝓝 (cos x)) := by
    simpa only [f, ← mul_div_assoc] using (hasSum_cos x).tendsto_sum_nat
  exact ⟨ha.alternating_series_le_tendsto ht 3, ha.tendsto_le_alternating_series ht 3⟩

set_option maxHeartbeats 800000 in
theorem p886_l11 {x : ℝ} (hx : IsFixedPt cos x) :
    |x - 0.73908513| < 0.000000005 := by
  have h₁ : 0.739085125 < cos 0.739085125 := by
    refine lt_of_lt_of_le ?_ (cosSeriesBounds (x := 0.739085125) (by norm_num) (by norm_num)).1
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h₂ : cos 0.739085135 < 0.739085135 := by
    refine lt_of_le_of_lt (cosSeriesBounds (x := 0.739085135) (by norm_num) (by norm_num)).2 ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h₃ : x ∈ Icc (-1 : ℝ) 1 := hx.eq ▸ cosRange x
  have h₄ := one_sub_sq_div_two_le_cos (x := x)
  have hp : 0 ≤ x := by nlinarith [hx.eq, h₃.1, h₃.2]
  rw [abs_lt]
  constructor
  · by_contra! h
    have h' := cos_le_cos_of_nonneg_of_le_pi hp (by linarith [two_le_pi])
      (by linarith : x ≤ 0.739085125)
    linarith [hx.eq]
  · by_contra! h
    have h' := cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0 : ℝ) ≤ 0.739085135)
      (by linarith [h₃.2, two_le_pi]) (by linarith : 0.739085135 ≤ x)
    linarith [hx.eq]

abbrev CosineSolutionRoundedToEightPlaces := @p886_l11

theorem example_13_76 :
    ∃ x ∈ Icc (1 / 2 : ℝ) 1, IsFixedPt cos x ∧ (∀ y, IsFixedPt cos y → y = x) ∧
      |x - 0.73908513| < 0.000000005 ∧
      ∀ x₀ ∈ Icc (1 / 2 : ℝ) 1, Tendsto (fun n => cos^[n] x₀) atTop (𝓝 x) := by
  obtain ⟨x, hx, hf⟩ := p880_l20 (by norm_num) continuous_cos.continuousOn p886_l06
  have hu := exercise_13_9_4.2.2
  refine ⟨x, hx, hf, fun y hy => hu.unique hy hf, p886_l11 hf, fun x₀ h₀ => ?_⟩
  obtain ⟨y, _, hy, ht, _⟩ := ContractingWith.exists_fixedPoint' isClosed_Icc.isComplete
    p886_l06 exercise_13_9_3.1 h₀ (edist_ne_top _ _)
  rwa [← hu.unique hy hf]

abbrev CosineIterationConvergesToUniqueIntersection := example_13_76

theorem figure_13_5 {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 1) (hf : IsFixedPt cos x)
    (n : ℕ) : cos^[2 * n + 1] 1 ≤ x ∧ x ≤ cos^[2 * n] 1 := by
  have h (k : ℕ) : cos^[k] 1 ∈ Icc 0 π := by
    have hmem := p886_l06.iterate k (show (1 : ℝ) ∈ Icc (1 / 2) 1 by constructor <;> norm_num)
    exact ⟨by linarith [hmem.1], by linarith [hmem.2, two_le_pi]⟩
  have hx' : x ∈ Icc 0 π := ⟨by linarith [hx.1], by linarith [hx.2, two_le_pi]⟩
  have he : x ≤ cos^[2 * n] 1 := by
    induction n with
    | zero => simpa using hx.2
    | succ n ih =>
      have h₁ := antitoneOn_cos hx' (h (2 * n)) ih
      rw [hf.eq, ← iterate_succ_apply' cos (2 * n) 1] at h₁
      have h₂ := antitoneOn_cos (h (2 * n + 1)) hx' h₁
      rw [hf.eq, ← iterate_succ_apply' cos (2 * n + 1) 1] at h₂
      rw [Nat.mul_succ]
      exact h₂
  exact ⟨by rw [iterate_succ_apply']; exact (antitoneOn_cos hx' (h _) he).trans_eq hf.eq, he⟩

abbrev CosineCobwebAlternatesAboutIntersection := @figure_13_5

end Bruckner.ElementaryRealAnalysis.Chapter13
