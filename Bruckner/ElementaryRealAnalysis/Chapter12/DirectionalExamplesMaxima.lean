import Bruckner.ElementaryRealAnalysis.Chapter12.DirectionalExamplesRidge

/-! Exercises 12.4.17–18. Maximizing the derivatives of fixed lines is
different from attaining the first-order upper bound on all nearby rises.
In the latter comparison the direction of a secant may vary with its radius. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 DirectionalExamples Filter Set
open scoped Topology

def p747_l11 (F : Rn 2 → ℝ) : Set ℝ := {d | ∃ u, HasDirectionalAt F u 0 d}

abbrev DirectionalRatesAtOrigin := p747_l11

def p747_l12 (F : Rn 2 → ℝ) (u : Rn 2) : Prop :=
  ∃ d, HasDirectionalAt F u 0 d ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ z : Rn 2 in 𝓝 0, F z - F 0 ≤ (d + ε) * ‖z‖

abbrev AttainsNearbyRate := p747_l12

variable {F : Rn 2 → ℝ} {u : Rn 2}

theorem p747_l12_implies_maximum (h : AttainsNearbyRate F u) :
    ∃ d, HasDirectionalAt F u 0 d ∧ IsGreatest (DirectionalRatesAtOrigin F) d := by
  obtain ⟨d, hd, hb⟩ := h
  refine ⟨d, hd, ⟨u, hd⟩, ?_⟩
  rintro a ⟨v, hv⟩
  by_contra! ha
  have hp : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
    exact (hc.tendsto' 0 0 (zero_smul ℝ v)).mono_left nhdsWithin_le_nhds
  have hl := ((exercise_12_2_6.mp hv).2.mono_left (nhdsGT_le_nhdsNE _))
  have he : a ≤ d + (a - d) / 2 := by
    apply le_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin, hp.eventually (hb ((a - d) / 2) (by linarith))]
      with t ht h₁
    change 0 < t at ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, hv.1, mul_one] at h₁
    rw [zero_add, div_le_iff₀ ht]
    exact h₁
  linarith

abbrev NearbyRateAlwaysMaximizesTheLineDerivatives := @p747_l12_implies_maximum

theorem exercise_12_4_17_counterexample (h : IsParabolicRidge F) :
    DirectionalRatesAtOrigin F = {0} ∧ IsGreatest (DirectionalRatesAtOrigin F) 0 ∧
    ∀ v : Rn 2, ‖v‖ = 1 → HasDirectionalAt F v 0 0 := by
  have hd := (exercise_12_4_17_vanishing h).2.2
  have he : DirectionalRatesAtOrigin F = {0} := by
    ext d
    constructor
    · rintro ⟨v, hv⟩
      exact hv.2.unique (ridge_line h v)
    · intro hd₀
      change d = 0 at hd₀
      subst d
      exact ⟨_, hd _ axes_unit.1⟩
  refine ⟨he, ?_, hd⟩
  rw [he]
  refine ⟨rfl, ?_⟩
  intro a ha
  exact le_of_eq (show a = 0 from ha)

abbrev EveryUnitDirectionMaximizesTheZeroRate := @exercise_12_4_17_counterexample

theorem exercise_12_4_17_corrected (h : IsParabolicRidge F) :
    ¬ ∃ v, AttainsNearbyRate F v := by
  rintro ⟨v, d, hd, hb⟩
  have he := hd.2.unique (ridge_line h v)
  subst d
  obtain ⟨t, ⟨ht, ht'⟩, h₁⟩ :=
    ((small_positive (by norm_num : (0 : ℝ) < 1 / 2)).and
      (crest_tendsto.eventually (hb (1 / 2) (by norm_num)))).exists
  rw [h.2.2.1 t ht, ridge_zero h, sub_zero] at h₁
  nlinarith [crest_norm ht, mul_lt_mul_of_pos_left ht' ht]

abbrev NoFixedDirectionCapturesTheNearbyRise := @exercise_12_4_17_corrected

def p747_l12_tilt (F : Rn 2 → ℝ) (z : Rn 2) : ℝ := F z + (z 0 + z 1)

abbrev TiltedParabolicRidge := p747_l12_tilt

namespace DirectionalExamples

theorem tilt_line (h : IsParabolicRidge F) (v : Rn 2) :
    HasDerivAt (fun t : ℝ => TiltedParabolicRidge F (t • v)) (v 0 + v 1) 0 := by
  have hd : HasDerivAt (fun t : ℝ => t * (v 0 + v 1)) (v 0 + v 1) 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const (v 0 + v 1)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [ridge_line_zero h v] with t ht
  change F (t • v) + (t * v 0 + t * v 1) = t * (v 0 + v 1)
  rw [ht, zero_add, mul_add]

theorem tilt_direction (h : IsParabolicRidge F) (v : Rn 2) (hv : ‖v‖ = 1) :
    HasDirectionalAt (TiltedParabolicRidge F) v 0 (v 0 + v 1) := by
  refine ⟨hv, ?_⟩
  unfold HasLineDerivAt
  simp only [zero_add]
  exact tilt_line h v

theorem tilted_bound {v : Rn 2} (hv : ‖v‖ = 1) : v 0 + v 1 ≤ Real.sqrt 2 :=
  Real.le_sqrt_of_sq_le (by nlinarith [unit_sq hv, sq_nonneg (v 0 - v 1)])

def direction (t : ℝ) : Rn 2 :=
  !₂[1 / Real.sqrt (1 + t ^ 2), t / Real.sqrt (1 + t ^ 2)]

theorem direction_unit (t : ℝ) : ‖direction t‖ = 1 := by
  rw [note_275, Fin.sum_univ_two]
  change (1 / Real.sqrt (1 + t ^ 2)) ^ 2 + (t / Real.sqrt (1 + t ^ 2)) ^ 2 = 1
  rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity), one_pow, div_self (by positivity)]

theorem direction_sum (t : ℝ) :
    direction t 0 + direction t 1 = (1 + t) / Real.sqrt (1 + t ^ 2) :=
  (add_div 1 t (Real.sqrt (1 + t ^ 2))).symm

theorem diagonal_rate : direction 1 0 + direction 1 1 = Real.sqrt 2 := by
  rw [direction_sum, one_pow, show (1 : ℝ) + 1 = 2 by norm_num,
    div_eq_iff (by positivity : Real.sqrt 2 ≠ 0), ← sq, Real.sq_sqrt (by norm_num)]

end DirectionalExamples

theorem p747_l12_tilt_rates (h : IsParabolicRidge F) :
    Continuous (TiltedParabolicRidge F) ∧
    HasPartialAt (TiltedParabolicRidge F) 0 0 1 ∧ HasPartialAt (TiltedParabolicRidge F) 1 0 1 ∧
    IsGreatest (DirectionalRatesAtOrigin (TiltedParabolicRidge F)) (Real.sqrt 2) ∧
    ¬ ∃ v, AttainsNearbyRate (TiltedParabolicRidge F) v := by
  refine ⟨h.1.add ((coord 0).add (coord 1)), (exercise_12_2_7 (v := 0)).1.mpr ?_,
    (exercise_12_2_7 (v := 0)).2.1.mpr ?_, ⟨⟨direction 1, ?_⟩, ?_⟩, ?_⟩
  · simpa using tilt_direction h _ axes_unit.1
  · simpa using tilt_direction h _ axes_unit.2
  · rw [← diagonal_rate]
    exact tilt_direction h _ (direction_unit 1)
  · rintro d ⟨v, hv⟩
    rw [hv.2.unique (tilt_direction h v hv.1).2]
    exact tilted_bound hv.1
  · rintro ⟨v, d, hd, hb⟩
    have hd' : d ≤ 3 / 2 := by
      rw [hd.2.unique (tilt_direction h _ hd.1).2]
      exact (tilted_bound hd.1).trans (le_of_sq_le_sq (by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num) (by norm_num))
    obtain ⟨t, ⟨ht, ht'⟩, he⟩ :=
      ((small_positive (by norm_num : (0 : ℝ) < 1 / 10)).and
        (crest_tendsto.eventually (hb (1 / 4) (by norm_num)))).exists
    change F !₂[t, 2 * t ^ 2] + (t + 2 * t ^ 2) - (F 0 + (0 + 0)) ≤
      (d + 1 / 4) * ‖(!₂[t, 2 * t ^ 2] : Rn 2)‖ at he
    rw [h.2.2.1 t ht, ridge_zero h] at he
    have h₁ := he.trans (mul_le_mul_of_nonneg_right
      (show d + 1 / 4 ≤ 7 / 4 by linarith) (norm_nonneg _))
    nlinarith [crest_norm ht, mul_lt_mul_of_pos_left ht' ht]

abbrev LinearTiltWorksOnlyForTheNearbyInterpretation := @p747_l12_tilt_rates

/- The tilt has an ordinary maximum on the diagonal. Subtract a tent
whose axis is that diagonal, leaving every other line derivative alone. -/
def p747_l13 (F : Rn 2 → ℝ) (z : Rn 2) : ℝ :=
  TiltedParabolicRidge F z - ParabolicTent (z 0 + z 1) (z 0 - z 1)

abbrev NotchedParabolicRidge := p747_l13

theorem p747_l13_direction (h : IsParabolicRidge F) (v : Rn 2) (hv : ‖v‖ = 1) :
    HasDirectionalAt (NotchedParabolicRidge F) v 0 (if v 0 = v 1 then 0 else v 0 + v 1) := by
  refine ⟨hv, ?_⟩
  unfold HasLineDerivAt
  simp only [zero_add]
  have hd := (tilt_line h v).sub (tent_line (v 0 + v 1) (v 0 - v 1))
  have he : v 0 + v 1 - (if v 0 - v 1 = 0 then v 0 + v 1 else 0) =
      (if v 0 = v 1 then 0 else v 0 + v 1) := by
    by_cases h : v 0 = v 1 <;> simp [sub_eq_zero, h]
  refine (hd.congr_deriv he).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  simp only [NotchedParabolicRidge, p747_l13, Pi.sub_apply, p667_l09, mul_add, mul_sub]

abbrev OnlyTheDiagonalLosesItsRate := @p747_l13_direction

theorem p747_l14_supremum (h : IsParabolicRidge F) :
    IsLUB (DirectionalRatesAtOrigin (NotchedParabolicRidge F)) (Real.sqrt 2) ∧
    Real.sqrt 2 ∉ DirectionalRatesAtOrigin (NotchedParabolicRidge F) := by
  have hs : ∀ d ∈ DirectionalRatesAtOrigin (NotchedParabolicRidge F), d < Real.sqrt 2 := by
    rintro d ⟨v, hv⟩
    rw [hv.2.unique (p747_l13_direction h v hv.1).2]
    by_cases hn : v 0 = v 1
    · rw [if_pos hn]
      positivity
    · rw [if_neg hn]
      exact (le_abs_self _).trans_lt (abs_lt_of_sq_lt_sq (by
        rw [Real.sq_sqrt (by norm_num)]
        nlinarith [unit_sq hv.1, sq_pos_of_ne_zero (sub_ne_zero.mpr hn)])
        (Real.sqrt_nonneg _))
  refine ⟨⟨fun ⦃d⦄ hd => (hs d hd).le, ?_⟩, fun hx => (lt_irrefl _) (hs _ hx)⟩
  intro b hb
  have hc : Continuous (fun t : ℝ => (1 + t) / Real.sqrt (1 + t ^ 2)) :=
    (continuous_const.add continuous_id).div₀
      (Real.continuous_sqrt.comp (continuous_const.add (continuous_id.pow 2)))
      (fun t => by change Real.sqrt (1 + t ^ 2) ≠ 0; positivity)
  have hl : Tendsto (fun t : ℝ => (1 + t) / Real.sqrt (1 + t ^ 2)) (𝓝[<] 1) (𝓝 (Real.sqrt 2)) :=
    (hc.tendsto' 1 _ ((direction_sum 1).symm.trans diagonal_rate)).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t < 1 at ht
  have hn : direction t 0 ≠ direction t 1 := by
    change 1 / Real.sqrt (1 + t ^ 2) ≠ t / Real.sqrt (1 + t ^ 2)
    exact ne_of_gt ((div_lt_div_iff_of_pos_right (by positivity)).mpr ht)
  refine hb ⟨direction t, ?_⟩
  rw [← direction_sum]
  simpa only [if_neg hn] using p747_l13_direction h _ (direction_unit t)

abbrev SupremumApproachedButNeverReached := @p747_l14_supremum

theorem exercise_12_4_17_modified (h : IsParabolicRidge F) :
    Continuous (NotchedParabolicRidge F) ∧
    HasPartialAt (NotchedParabolicRidge F) 0 0 1 ∧ HasPartialAt (NotchedParabolicRidge F) 1 0 1 ∧
    (∀ v : Rn 2, ‖v‖ = 1 → ∃ d, HasDirectionalAt (NotchedParabolicRidge F) v 0 d) ∧
    (¬ ∃ d, IsGreatest (DirectionalRatesAtOrigin (NotchedParabolicRidge F)) d) ∧
    ¬ ∃ v, AttainsNearbyRate (NotchedParabolicRidge F) v := by
  have hn : ¬ ∃ d, IsGreatest (DirectionalRatesAtOrigin (NotchedParabolicRidge F)) d := by
    rintro ⟨d, hd⟩
    have he := (p747_l14_supremum h).1.unique hd.isLUB
    exact (p747_l14_supremum h).2 (he.symm ▸ hd.1)
  refine ⟨(p747_l12_tilt_rates h).1.sub
    (continuous_tent ((coord 0).add (coord 1)) ((coord 0).sub (coord 1))),
    (exercise_12_2_7 (v := 0)).1.mpr ?_, (exercise_12_2_7 (v := 0)).2.1.mpr ?_,
    fun v hv => ⟨_, p747_l13_direction h v hv⟩, hn, ?_⟩
  · simpa using p747_l13_direction h _ axes_unit.1
  · simpa using p747_l13_direction h _ axes_unit.2
  · rintro ⟨v, hv⟩
    obtain ⟨d, _, hd⟩ := p747_l12_implies_maximum hv
    exact hn ⟨d, hd⟩

abbrev BothPartialsOneButNoMaximumUnderEitherReading := @exercise_12_4_17_modified

def p747_l15 (z : Rn 2) : ℝ :=
  ParabolicTent (z 0) (z 1) + ParabolicTent (z 1) (z 0)

abbrev CrossedParabolicTents := p747_l15

theorem p747_l17 (v : Rn 2) (hv : ‖v‖ = 1) :
    HasDirectionalAt CrossedParabolicTents v 0
      ((if v 1 = 0 then v 0 else 0) + (if v 0 = 0 then v 1 else 0)) := by
  refine ⟨hv, ?_⟩
  unfold HasLineDerivAt
  simp only [zero_add]
  exact (tent_line (v 0) (v 1)).add (tent_line (v 1) (v 0))

abbrev CrossedTentSlopesAreZeroOffBothAxes := p747_l17

theorem p747_l18 :
    AttainsNearbyRate CrossedParabolicTents !₂[1, 0] ∧
    IsGreatest (DirectionalRatesAtOrigin CrossedParabolicTents) 1 := by
  have hd : HasDirectionalAt CrossedParabolicTents !₂[1, 0] 0 1 := by
    simpa using p747_l17 _ axes_unit.1
  have hm : AttainsNearbyRate CrossedParabolicTents !₂[1, 0] := by
    refine ⟨1, hd, ?_⟩
    intro ε hε
    filter_upwards [(continuous_norm.tendsto (0 : Rn 2)).eventually_lt_const
      (show ‖(0 : Rn 2)‖ < 1 by simp)] with z hz
    have hc (i : Fin 2) : |z i| ≤ ‖z‖ := by simpa using PiLp.norm_apply_le z i
    have hs (i : Fin 2) : z i ^ 2 ≤ |z i| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_right (abs_nonneg _) ((hc i).trans hz.le)
    have h₀ : CrossedParabolicTents 0 = 0 := by
      change ParabolicTent 0 0 + ParabolicTent 0 0 = 0
      rw [tent_axis, zero_add]
    rw [h₀, sub_zero]
    apply le_trans (b := ‖z‖)
    · unfold CrossedParabolicTents p747_l15
      rcases le_total |z 0| |z 1| with h | h
      · rw [tent_outside ((hs 0).trans h), zero_add]
        exact (le_abs_self _).trans ((tent_bound _ _).trans (hc 1))
      · rw [tent_outside ((hs 1).trans h), add_zero]
        exact (le_abs_self _).trans ((tent_bound _ _).trans (hc 0))
    · nlinarith [mul_nonneg hε.le (norm_nonneg z)]
  obtain ⟨d, hd', hg⟩ := p747_l12_implies_maximum hm
  exact ⟨hm, hd'.2.unique hd.2 ▸ hg⟩

abbrev AnAxisRealizesBothKindsOfMaximum := p747_l18

theorem exercise_12_4_18 :
    Continuous CrossedParabolicTents ∧
    HasPartialAt CrossedParabolicTents 0 0 1 ∧ HasPartialAt CrossedParabolicTents 1 0 1 ∧
    IsGreatest (DirectionalRatesAtOrigin CrossedParabolicTents) 1 ∧
    ∀ c : ℝ, 0 < c → ∀ v : Rn 2, ‖v‖ = 1 →
      v = c • !₂[Partial CrossedParabolicTents 0 0, Partial CrossedParabolicTents 1 0] →
      HasDirectionalAt CrossedParabolicTents v 0 0 ∧
      ¬ HasDirectionalAt CrossedParabolicTents v 0 1 ∧ ¬ AttainsNearbyRate CrossedParabolicTents v := by
  have hx : HasPartialAt CrossedParabolicTents 0 0 1 :=
    (exercise_12_2_7 (v := 0)).1.mpr (by simpa using p747_l17 _ axes_unit.1)
  have hy : HasPartialAt CrossedParabolicTents 1 0 1 :=
    (exercise_12_2_7 (v := 0)).2.1.mpr (by simpa using p747_l17 _ axes_unit.2)
  refine ⟨(continuous_tent (coord 0) (coord 1)).add (continuous_tent (coord 1) (coord 0)),
    hx, hy, p747_l18.2, ?_⟩
  intro c hc v hv he
  rw [p713_l18 hx, p713_l18 hy] at he
  have h₀ : v 0 ≠ 0 := by rw [he]; change c * 1 ≠ 0; simpa using hc.ne'
  have h₁ : v 1 ≠ 0 := by rw [he]; change c * 1 ≠ 0; simpa using hc.ne'
  have hd : HasDirectionalAt CrossedParabolicTents v 0 0 := by
    simpa only [if_neg h₀, if_neg h₁, zero_add] using p747_l17 v hv
  refine ⟨hd, fun h => zero_ne_one (hd.2.unique h.2), ?_⟩
  intro hm
  obtain ⟨d, hd', hg⟩ := p747_l12_implies_maximum hm
  exact zero_ne_one ((hd.2.unique hd'.2).trans (hg.unique p747_l18.2))

abbrev NonzeroPartialsButTheGradientMissesTheMaximum := exercise_12_4_18

end Bruckner.ElementaryRealAnalysis.Chapter12
