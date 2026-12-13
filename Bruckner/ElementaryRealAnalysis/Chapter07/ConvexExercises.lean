import Bruckner.ElementaryRealAnalysis.Chapter07.ConvexityExercises
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! §7.10, Exercises 7–10. At a closed endpoint a derivative is taken
from inside the interval. The two numbers in Exercise 7 need absolute values. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter
open scoped Topology

variable {I : Set ℝ} {a b x y : ℝ} {f : ℝ → ℝ}

theorem exercise_7_10_7_counterexample :
    ∃ g : ℝ → ℝ, ConvexOn ℝ univ g ∧
      HasDerivWithinAt g (-1) (Ioi 0) 0 ∧ HasDerivWithinAt g (-1) (Iio 1) 1 ∧
      ¬ |g 0 - g 1| ≤ max (-1) (-1) * |(0 : ℝ) - 1| := by
  refine ⟨fun t => -t, (concaveOn_id convex_univ).neg,
    (hasDerivAt_neg _).hasDerivWithinAt, (hasDerivAt_neg _).hasDerivWithinAt, ?_⟩
  norm_num

abbrev DecreasingLineRefutesUnsignedEndpointBound := exercise_7_10_7_counterexample

theorem exercise_7_10_7_corrected (ho : IsOpen I) (hf : ConvexOn ℝ I f)
    (hs : Icc a b ⊆ I) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |f x - f y| ≤ max |derivWithin f (Ioi a) a| |derivWithin f (Iio b) b| * |x - y| := by
  let M := max |derivWithin f (Ioi a) a| |derivWithin f (Iio b) b|
  have hi : Icc a b ⊆ interior I := by rwa [ho.interior_eq]
  have hab := hx.1.trans hx.2
  have ordered : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u < v →
      |f v - f u| ≤ M * |v - u| := by
    intro u hu v hv huv
    have hlo : -M ≤ slope f u v := calc
      -M ≤ -|derivWithin f (Ioi a) a| := neg_le_neg (le_max_left _ _)
      _ ≤ derivWithin f (Ioi a) a := neg_abs_le _
      _ ≤ derivWithin f (Ioi u) u :=
        hf.monotoneOn_rightDeriv (hi (left_mem_Icc.mpr hab)) (hi hu) hu.1
      _ ≤ slope f u v := hf.rightDeriv_le_slope_of_mem_interior (hi hu) (hs hv) huv
    have hhi : slope f u v ≤ M := calc
      _ ≤ derivWithin f (Iio v) v := hf.slope_le_leftDeriv_of_mem_interior (hs hu) (hi hv) huv
      _ ≤ derivWithin f (Iio b) b :=
        hf.monotoneOn_leftDeriv (hi hv) (hi (right_mem_Icc.mpr hab)) hv.2
      _ ≤ |derivWithin f (Iio b) b| := le_abs_self _
      _ ≤ M := le_max_right _ _
    have h := abs_le.mpr ⟨hlo, hhi⟩
    rw [slope_def_field, abs_div] at h
    exact (div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr huv.ne'))).mp h
  rcases lt_trichotomy x y with h | rfl | h
  · rw [abs_sub_comm, abs_sub_comm x]
    exact ordered x hx y hy h
  · simp
  · exact ordered y hy x hx h

abbrev ConvexLipschitzByAbsoluteEndpointDerivatives := @exercise_7_10_7_corrected

theorem exercise_7_10_8_interior (hf : ConvexOn ℝ (Icc a b) f) :
    ContinuousOn f (Ioo a b) ∧
    MonotoneOn (fun t => derivWithin f (Iio t) t) (Ioo a b) ∧
    MonotoneOn (fun t => derivWithin f (Ioi t) t) (Ioo a b) ∧
    ∀ t ∈ Ioo a b, HasDerivWithinAt f (derivWithin f (Iio t) t) (Iio t) t ∧
      HasDerivWithinAt f (derivWithin f (Ioi t) t) (Ioi t) t ∧
      derivWithin f (Iio t) t ≤ derivWithin f (Ioi t) t := by
  rw [← interior_Icc]
  exact ⟨hf.continuousOn_interior, hf.monotoneOn_leftDeriv, hf.monotoneOn_rightDeriv,
    fun _ ht => ⟨hf.hasDerivWithinAt_leftDeriv_of_mem_interior ht,
      hf.hasDerivWithinAt_rightDeriv_of_mem_interior ht,
      hf.leftDeriv_le_rightDeriv_of_mem_interior ht⟩⟩

abbrev ClosedIntervalConvexRegularityInside := @exercise_7_10_8_interior

theorem exercise_7_10_8_endpoints (hab : a < b) :
    ∃ g : ℝ → ℝ, ConvexOn ℝ (Icc a b) g ∧
      ¬ ContinuousWithinAt g (Icc a b) a ∧ ¬ ContinuousWithinAt g (Icc a b) b ∧
      (¬ ∃ d, HasDerivWithinAt g d (Ioi a) a) ∧
      (¬ ∃ d, HasDerivWithinAt g d (Iio b) b) := by
  let g : ℝ → ℝ := fun t => if t ∈ Ioo a b then 0 else 1
  have hnn (t : ℝ) : 0 ≤ g t := by unfold g; split <;> norm_num
  have ha : ¬ ContinuousWithinAt g (Ioi a) a := by
    intro h
    have ht : Tendsto g (𝓝[>] a) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hab] with t ht using (if_pos ht).symm
    have he := tendsto_nhds_unique h ht
    simp [g] at he
  have hb : ¬ ContinuousWithinAt g (Iio b) b := by
    intro h
    have ht : Tendsto g (𝓝[<] b) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hab] with t ht using (if_pos ht).symm
    have he := tendsto_nhds_unique h ht
    simp [g] at he
  refine ⟨g, convexOn_of_slope_mono_adjacent (convex_Icc _ _) ?_,
    fun h => ha (h.mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsGT hab)
      Ioo_subset_Icc_self)),
    fun h => hb (h.mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsLT hab)
      Ioo_subset_Icc_self)), fun ⟨_, h⟩ => ha h.continuousWithinAt,
    fun ⟨_, h⟩ => hb h.continuousWithinAt⟩
  intro u v w hu hw huv hvw
  have hv : g v = 0 := if_pos (show v ∈ Ioo a b from
    ⟨hu.1.trans_lt huv, hvw.trans_le hw.2⟩)
  rw [hv, sub_zero]
  exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hnn u)) (sub_nonneg.mpr huv.le)).trans
    (div_nonneg (hnn w) (sub_nonneg.mpr hvw.le))

abbrev RaisedEndpointsBreakContinuityAndFiniteDerivatives := @exercise_7_10_8_endpoints

theorem exercise_7_10_9_i (hI : Convex ℝ I) (ho : IsOpen I) (hd : DifferentiableOn ℝ f I) :
    ConvexOn ℝ I f ↔ MonotoneOn (deriv f) I :=
  corollary_7_35_i hI.ordConnected ho hd

abbrev ConvexExactlyWhenFirstDerivativeNondecreasing := @exercise_7_10_9_i

theorem exercise_7_10_9_ii (hI : Convex ℝ I) (ho : IsOpen I)
    (hd : DifferentiableOn ℝ f I) (hd' : DifferentiableOn ℝ (deriv f) I) :
    ConvexOn ℝ I f ↔ ∀ t ∈ I, 0 ≤ deriv (deriv f) t :=
  corollary_7_35_ii hI.ordConnected ho hd hd'

abbrev ConvexExactlyWhenSecondDerivativeNonnegative := @exercise_7_10_9_ii

theorem exercise_7_10_10_above :
    ConvexOn ℝ (Ioo (0 : ℝ) 1) (fun t => t⁻¹) ∧
      ¬ BddAbove ((fun t : ℝ => t⁻¹) '' Ioo 0 1) := by
  constructor
  · apply convexOn_of_slope_mono_adjacent (convex_Ioo _ _)
    intro u v w hu hw huv hvw
    have hs (p q : ℝ) (hp : 0 < p) (hpq : p < q) :
        (q⁻¹ - p⁻¹) / (q - p) = -(p * q)⁻¹ := by
      have hq := hp.trans hpq
      have hd := sub_pos.mpr hpq
      field_simp
      <;> ring
    have hv := hu.1.trans huv
    rw [hs u v hu.1 huv, hs v w hv hvw]
    apply neg_le_neg
    exact inv_anti₀ (mul_pos hu.1 hv)
      (by rw [mul_comm u]; exact mul_le_mul_of_nonneg_left (huv.trans hvw).le hv.le)
  · rintro ⟨M, hM⟩
    obtain ⟨t, ht, hgt⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))).and
      (tendsto_inv_nhdsGT_zero.eventually (eventually_gt_atTop M))).exists
    exact hgt.not_ge (hM (mem_image_of_mem (fun t : ℝ => t⁻¹) ht))

abbrev ReciprocalConvexAndUnboundedAbove := exercise_7_10_10_above

theorem note_209 (hf : ConvexOn ℝ (Ioo a b) f) :
    MonotoneOn f (Ioo a b) ∨ AntitoneOn f (Ioo a b) ∨ ∃ c ∈ Ioo a b, IsMinOn f (Ioo a b) c := by
  rcases exercise_7_10_4 hf with (ha | hm) | ⟨c, hc, ha, hm⟩
  · exact .inr (.inl ha)
  · exact .inl hm
  · refine .inr (.inr ⟨c, hc, isMinOn_iff.mpr ?_⟩)
    intro t ht
    rcases le_total t c with h | h
    · exact ha ⟨ht.1, h⟩ ⟨hc.1, le_rfl⟩ h
    · exact hm ⟨le_rfl, hc.2⟩ ⟨h, ht.2⟩ h

abbrev ConvexValleyAttainsItsMinimumUnlessMonotone := @note_209

theorem exercise_7_10_10_below (hf : ConvexOn ℝ (Ioo a b) f) : BddBelow (f '' Ioo a b) := by
  rcases le_or_gt b a with h | h
  · simp [Ioo_eq_empty_of_le h]
  obtain ⟨u, hu, hub⟩ := exists_between h
  obtain ⟨v, huv, hv⟩ := exists_between hub
  have hU : u ∈ Ioo a b := ⟨hu, hub⟩
  have hV : v ∈ Ioo a b := ⟨hu.trans huv, hv⟩
  let m := (f v - f u) / (v - u)
  rcases note_209 hf with hm | hm | ⟨_, _, hm⟩
  · have hs : 0 ≤ m := div_nonneg (sub_nonneg.mpr (hm hU hV huv.le)) (sub_nonneg.mpr huv.le)
    refine ⟨f u - m * (u - a), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases lt_or_ge t u with htu | htu
    · have hs' : f u - f t ≤ m * (u - t) :=
        (div_le_iff₀ (sub_pos.mpr htu)).mp (hf.slope_mono_adjacent ht hV htu huv)
      linarith [mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1.le u) hs]
    · exact (sub_le_self _ (mul_nonneg hs (sub_nonneg.mpr hu.le))).trans (hm hU ht htu)
  · have hs : m ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hm hU hV huv.le)) (sub_nonneg.mpr huv.le)
    refine ⟨f v + m * (b - v), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases lt_or_ge v t with hvt | hvt
    · have hs' : m * (t - v) ≤ f t - f v :=
        (le_div_iff₀ (sub_pos.mpr hvt)).mp (hf.slope_mono_adjacent hU ht huv hvt)
      linarith [mul_le_mul_of_nonpos_left (sub_le_sub_right ht.2.le v) hs]
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hs
        (sub_nonneg.mpr hv.le))).trans (hm ht hV hvt)
  · exact hm.bddBelow

abbrev ConvexOnBoundedOpenIntervalHasLowerBound := @exercise_7_10_10_below

end Bruckner.ElementaryRealAnalysis.Chapter07
