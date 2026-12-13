import Bruckner.ElementaryRealAnalysis.Chapter12.DirectionalExamplesPartials

/-! Exercise 12.4.15, Note 280 and the hypotheses of Exercise 12.4.17.
The obstruction works for every filling of this strip with the prescribed
crest. For the picture we shear the tent and keep just its positive half. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 DirectionalExamples Filter Set
open scoped Topology

def p747_l07 (F : Rn 2 → ℝ) : Prop :=
  Continuous F ∧
  (∀ z : Rn 2, ¬ (0 < z 0 ∧ z 0 ^ 2 < z 1 ∧ z 1 < 3 * z 0 ^ 2) → F z = 0) ∧
  (∀ x : ℝ, 0 < x → F !₂[x, 2 * x ^ 2] = x) ∧
  ∀ z : Rn 2, 0 < z 0 → 0 ≤ F z ∧ F z ≤ z 0

abbrev IsParabolicRidge := p747_l07

def note_280_function (z : Rn 2) : ℝ :=
  ParabolicTent (max (z 0) 0) (z 1 - 2 * z 0 ^ 2)

abbrev OneSidedParabolicRidge := note_280_function

theorem exercise_12_4_17_a :
    Continuous OneSidedParabolicRidge ∧
    ∀ z : Rn 2, ¬ (0 < z 0 ∧ z 0 ^ 2 < z 1 ∧ z 1 < 3 * z 0 ^ 2) →
      OneSidedParabolicRidge z = 0 := by
  refine ⟨continuous_tent ((coord 0).max continuous_const)
    ((coord 1).sub (continuous_const.mul ((coord 0).pow 2))), ?_⟩
  intro z hz
  unfold OneSidedParabolicRidge note_280_function
  apply tent_outside
  rcases le_or_gt (z 0) 0 with h | h
  · rw [max_eq_right h, zero_pow (by decide : 2 ≠ 0)]
    exact abs_nonneg _
  · rw [max_eq_left h.le]
    by_contra! hlt
    have hy := abs_lt.mp hlt
    exact hz ⟨h, by linarith [hy.1], by linarith [hy.2]⟩

abbrev ContinuousRidgeVanishesOutsideOpenStrip := exercise_12_4_17_a

theorem exercise_12_4_17_b (x : ℝ) (hx : 0 < x) :
    OneSidedParabolicRidge !₂[x, 2 * x ^ 2] = x := by
  change ParabolicTent (max x 0) (2 * x ^ 2 - 2 * x ^ 2) = x
  rw [max_eq_left hx.le, sub_self, tent_axis]

abbrev HeightAlongParabolicCrest := exercise_12_4_17_b

theorem exercise_12_4_17_c (z : Rn 2) (hz : 0 < z 0) :
    0 ≤ OneSidedParabolicRidge z ∧ OneSidedParabolicRidge z ≤ z 0 := by
  unfold OneSidedParabolicRidge note_280_function
  rw [max_eq_left hz.le]
  refine ⟨div_nonneg (le_max_right _ _) hz.le, ?_⟩
  exact (le_abs_self _).trans ((tent_bound _ _).trans (abs_of_pos hz).le)

abbrev HeightBoundsThroughoutRidge := exercise_12_4_17_c

theorem note_280_figure :
    IsParabolicRidge OneSidedParabolicRidge ∧
    ∀ x s : ℝ, 0 < x → |s| ≤ 1 →
      OneSidedParabolicRidge !₂[x, (2 + s) * x ^ 2] = (1 - |s|) * x := by
  refine ⟨⟨exercise_12_4_17_a.1, exercise_12_4_17_a.2,
    exercise_12_4_17_b, exercise_12_4_17_c⟩, ?_⟩
  intro x s hx hs
  change ParabolicTent (max x 0) ((2 + s) * x ^ 2 - 2 * x ^ 2) = _
  rw [max_eq_left hx.le, show (2 + s) * x ^ 2 - 2 * x ^ 2 = s * x ^ 2 by ring]
  have he : |s * x ^ 2| = |s| * x ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg x)]
  rw [tent_inside (he.le.trans (mul_le_of_le_one_left (sq_nonneg _) hs)), he]
  have hx' := hx.ne'
  field_simp <;> ring

abbrev ShearedTentWithAParabolicCrest := note_280_figure

variable {F : Rn 2 → ℝ}

namespace DirectionalExamples

theorem ridge_zero (h : IsParabolicRidge F) : F 0 = 0 :=
  h.2.1 _ (fun hh => (lt_irrefl (0 : ℝ)) hh.1)

theorem ridge_line_zero (h : IsParabolicRidge F) (u : Rn 2) :
    ∀ᶠ t : ℝ in 𝓝 0, F (t • u) = 0 := by
  by_cases hy : u 1 = 0
  · refine Eventually.of_forall fun t => h.2.1 _ ?_
    rintro ⟨_, hlt, _⟩
    rw [p667_l09 t u 1, hy, mul_zero] at hlt
    exact (sq_nonneg _).not_gt hlt
  · filter_upwards [p742_l21 (u 0) (u 1) 3 hy] with t ht
    apply h.2.1
    simp only [p667_l09]
    rintro ⟨_, h₁, h₂⟩
    rw [abs_of_pos ((sq_nonneg _).trans_lt h₁)] at ht
    exact h₂.not_ge ht

theorem ridge_line (h : IsParabolicRidge F) (u : Rn 2) :
    HasLineDerivAt ℝ F 0 0 u := by
  unfold HasLineDerivAt
  simp only [zero_add]
  exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (ridge_line_zero h u)

theorem crest_tendsto :
    Tendsto (fun t : ℝ => (!₂[t, 2 * t ^ 2] : Rn 2)) (𝓝[>] 0) (𝓝 0) :=
  path_zero (a := fun t => t) (b := fun t => 2 * t ^ 2) continuous_id
    (continuous_const.mul (continuous_id.pow 2)) rfl (by norm_num)

theorem crest_norm {t : ℝ} (ht : 0 < t) :
    ‖(!₂[t, 2 * t ^ 2] : Rn 2)‖ ≤ t + 2 * t ^ 2 := by
  have hs := EuclideanSpace.real_norm_sq_eq (!₂[t, 2 * t ^ 2] : Rn 2)
  rw [Fin.sum_univ_two] at hs
  change ‖(!₂[t, 2 * t ^ 2] : Rn 2)‖ ^ 2 = t ^ 2 + (2 * t ^ 2) ^ 2 at hs
  exact le_of_sq_le_sq (by nlinarith [mul_nonneg ht.le (sq_nonneg t)])
    (add_nonneg ht.le (by positivity))

theorem small_positive {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < δ :=
  Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0)
    ((eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds)

end DirectionalExamples

theorem exercise_12_4_17_vanishing (h : IsParabolicRidge F) :
    F 0 = 0 ∧ (∀ i, HasPartialAt F i 0 0) ∧
      ∀ u : Rn 2, ‖u‖ = 1 → HasDirectionalAt F u 0 0 :=
  ⟨ridge_zero h, fun i => ridge_line h (Axis i), fun u hu => ⟨hu, ridge_line h u⟩⟩

abbrev EveryLineMissesTheCrestNearZero := @exercise_12_4_17_vanishing

theorem p814_l09_counterexample (h : IsParabolicRidge F) {t : ℝ} (ht : t < 0) :
    F !₂[t, 2 * t ^ 2] = 0 ∧ F !₂[t, 2 * t ^ 2] ≠ t := by
  have he : F !₂[t, 2 * t ^ 2] = 0 := h.2.1 _ (fun hs => ht.not_ge hs.1.le)
  exact ⟨he, he.trans_ne ht.ne'⟩

abbrev CrestIdentityCannotExtendToNegativeAbscissas := @p814_l09_counterexample

theorem p814_l09_corrected (h : IsParabolicRidge F) {t : ℝ} (ht : 0 < t) :
    F !₂[t, 2 * t ^ 2] - F 0 = t ∧
    ∀ ε : ℝ, (F !₂[t, 2 * t ^ 2] - F 0 =
      Partial F 0 0 * t + Partial F 1 0 * (2 * t ^ 2) + ε * (t + 2 * t ^ 2)) ↔
      ε = t / (t + 2 * t ^ 2) := by
  have hp := (exercise_12_4_17_vanishing h).2.1
  rw [h.2.2.1 t ht, ridge_zero h, sub_zero]
  refine ⟨rfl, fun ε => ?_⟩
  rw [p713_l18 (hp 0), p713_l18 (hp 1), eq_div_iff (by positivity : t + 2 * t ^ 2 ≠ 0)]
  simp only [zero_mul, zero_add]
  exact eq_comm

abbrev PositiveCrestDeterminesTheRemainderCoefficient := @p814_l09_corrected

theorem p814_l12 :
    Tendsto (fun t : ℝ => t / (t + 2 * t ^ 2)) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun t : ℝ => t / (t + 2 * t ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  have hd : Continuous (fun t : ℝ => 1 + 2 * t) :=
    continuous_const.add (continuous_const.mul continuous_id)
  have hl : Tendsto (fun t : ℝ => 1 / (1 + 2 * t)) (𝓝 0) (𝓝 1) := by
    have hc : ContinuousAt (fun t : ℝ => 1 / (1 + 2 * t)) 0 :=
      continuousAt_const.div₀ hd.continuousAt (by norm_num)
    simpa using hc.tendsto
  have h : Tendsto (fun t : ℝ => t / (t + 2 * t ^ 2)) (𝓝[≠] 0) (𝓝 1) := by
    refine (hl.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    rw [show t + 2 * t ^ 2 = t * (1 + 2 * t) by ring, ← div_div, div_self ht]
  exact ⟨h, h.mono_left (nhdsGT_le_nhdsNE _)⟩

abbrev RemainderRatioTendsToOneNotZero := p814_l12

theorem note_280 (h : IsParabolicRidge F) :
    (∀ u : Rn 2, ‖u‖ = 1 → HasDirectionalAt F u 0 0) ∧
    ¬ DifferentiableAt ℝ F 0 := by
  refine ⟨(exercise_12_4_17_vanishing h).2.2, ?_⟩
  intro hf
  have hd := hf.hasFDerivAt
  have hv (z : Rn 2) : fderiv ℝ F 0 z = 0 := (hd.hasLineDerivAt z).unique (ridge_line h z)
  have hb := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd).bound (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨t, ⟨ht, ht'⟩, he⟩ :=
    ((small_positive (by norm_num : (0 : ℝ) < 1 / 2)).and (crest_tendsto.eventually hb)).exists
  rw [zero_add, hv, ridge_zero h, h.2.2.1 t ht, sub_zero, sub_zero,
    Real.norm_eq_abs, abs_of_pos ht] at he
  nlinarith [crest_norm ht, mul_lt_mul_of_pos_left ht' ht]

abbrev FlatLinesDoNotControlTheParabolicRemainder := @note_280

theorem p814_l13 (h : IsParabolicRidge F) :
    (∀ u : Rn 2, ‖u‖ = 1 → HasDirectionalAt F u 0 (∑ i, Partial F i 0 * u i)) ∧
    ¬ DifferentiableAt ℝ F 0 := by
  refine ⟨?_, (note_280 h).2⟩
  intro u hu
  have hz (i : Fin 2) := p713_l18 ((exercise_12_4_17_vanishing h).2.1 i)
  simpa only [hz, zero_mul, Finset.sum_const_zero] using (note_280 h).1 u hu

abbrev FormulaTwentyNineWithoutDifferentiability := @p814_l13

theorem exercise_12_4_15 :
    ∃ G : Rn 2 → ℝ, Continuous G ∧ G 0 = 0 ∧
      (∀ u : Rn 2, ‖u‖ = 1 → HasDirectionalAt G u 0 0) ∧
      ¬ DifferentiableAt ℝ G 0 ∧ ¬ HasFDerivAt G (0 : Rn 2 →L[ℝ] ℝ) 0 := by
  have h := note_280_figure.1
  exact ⟨OneSidedParabolicRidge, h.1, ridge_zero h, (note_280 h).1, (note_280 h).2,
    fun hd => (note_280 h).2 hd.differentiableAt⟩

abbrev CoplanarTangentLinesDoNotGiveATangentPlane := exercise_12_4_15

theorem p744_l36_corrected :
    HasFDerivAt F (0 : Rn 2 →L[ℝ] ℝ) 0 ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ z : Rn 2 in 𝓝 0, |F z - F 0| ≤ ε * ‖z‖ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  simp only [zero_add, ContinuousLinearMap.zero_apply, sub_zero, Real.norm_eq_abs]

abbrev UniformFirstOrderFlatnessGivesHorizontalTangentPlane := @p744_l36_corrected

end Bruckner.ElementaryRealAnalysis.Chapter12
