import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.PowerSeries
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology

theorem helper_ordered_series_shift_iff {E : Type*} [NormedAddCommGroup E] (a : ℕ → E) (k : ℕ) :
    definition_3_21_converges (fun n => a (n+k)) ↔ definition_3_21_converges a := by
  have he (n : ℕ) : (∑ i ∈ Finset.range (n+k), a i) =
      (∑ i ∈ Finset.range n, a (i+k)) + ∑ i ∈ Finset.range k, a i := by
    rw [Nat.add_comm n k,Finset.sum_range_add]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Nat.add_comm]
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s+∑ i ∈ Finset.range k, a i,(helper_series_limit_iff _ _).mpr ?_⟩
    apply (tendsto_add_atTop_iff_nat k).mp
    simpa only [he] using ((helper_series_limit_iff _ _).mp hs).add_const (∑ i ∈ Finset.range k, a i)
  · rintro ⟨s,hs⟩
    refine ⟨s-∑ i ∈ Finset.range k, a i,(helper_series_limit_iff _ _).mpr ?_⟩
    have ht := (((helper_series_limit_iff _ _).mp hs).comp (tendsto_add_atTop_nat k)).sub_const
      (∑ i ∈ Finset.range k, a i)
    simpa only [Function.comp_def,he,add_sub_cancel_right] using ht
abbrev OrderedSeriesConvergenceIgnoresFinitePrefixes := @helper_ordered_series_shift_iff

theorem helper_complex_real_series_iff (a : ℕ → ℝ) :
    definition_3_21_converges (fun n => (a n:ℂ)) ↔ definition_3_21_converges a := by
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s.re,(helper_series_limit_iff _ _).mpr ?_⟩
    have h := Complex.continuous_re.tendsto s |>.comp ((helper_series_limit_iff _ _).mp hs)
    simpa only [Function.comp_def,Complex.re_sum,Complex.ofReal_re] using h
  · rintro ⟨s,hs⟩
    refine ⟨(s:ℂ),(helper_series_limit_iff _ _).mpr ?_⟩
    have h := Complex.continuous_ofReal.tendsto s |>.comp ((helper_series_limit_iff _ _).mp hs)
    simpa only [Function.comp_def,Complex.ofReal_sum] using h
abbrev RealSeriesConvergenceAgreesWithComplexEmbedding := @helper_complex_real_series_iff

theorem helper_power_series_at_zero (c : ℕ → ℂ) : definition_3_21_converges (definition_3_38 c 0) := by
  apply (helper_ordered_series_shift_iff _ 1).mp
  refine ⟨0,(helper_series_limit_iff _ _).mpr ?_⟩
  simp [definition_3_38]
abbrev EveryPowerSeriesConvergesAtZero := @helper_power_series_at_zero

noncomputable def examples_3_40a_coefficients (n : ℕ) : ℂ := if n=0 then 0 else (n:ℂ)^n
noncomputable abbrev SuperexponentialPowerSeriesCoefficients := @examples_3_40a_coefficients
noncomputable def examples_3_40b_coefficients (n : ℕ) : ℂ := 1/(n.factorial:ℂ)
noncomputable abbrev FactorialPowerSeriesCoefficients := @examples_3_40b_coefficients
noncomputable def examples_3_40d_coefficients (n : ℕ) : ℂ := 1/(n:ℂ)
noncomputable abbrev HarmonicPowerSeriesCoefficients := @examples_3_40d_coefficients
noncomputable def examples_3_40e_coefficients (n : ℕ) : ℂ := 1/(n:ℂ)^2
noncomputable abbrev ReciprocalSquarePowerSeriesCoefficients := @examples_3_40e_coefficients

theorem examples_3_40a_radius : theorem_3_39_radius examples_3_40a_coefficients = 0 := by
  apply (theorem_3_39_radius_conventions _).2.1
  rw [theorem_3_39_alpha,helper_upper_eq_limsup]
  have he (n : ℕ) : theorem_3_33_roots (fun n => examples_3_40a_coefficients (n+1)) n = (n:ℝ)+1 := by
    dsimp only [theorem_3_33_roots,examples_3_40a_coefficients]
    rw [if_neg (Nat.succ_ne_zero n),norm_pow,Complex.norm_natCast]
    have h := Real.pow_rpow_inv_natCast (show (0:ℝ) ≤ (n+1:ℕ) by positivity) (Nat.succ_ne_zero n)
    simpa only [Nat.cast_succ,one_div] using h
  have ht : Tendsto (fun n : ℕ => theorem_3_33_roots (fun n => examples_3_40a_coefficients (n+1)) n) atTop atTop := by
    simp only [he]
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).comp (tendsto_add_atTop_nat 1)
  exact (EReal.tendsto_coe_nhds_top_iff.mpr ht).limsup_eq
abbrev SuperexponentialPowerSeriesRadiusIsZero := @examples_3_40a_radius

theorem examples_3_40a (z : ℂ) : definition_3_21_converges (definition_3_38 examples_3_40a_coefficients z) ↔ z=0 := by
  constructor
  · intro hc
    by_contra hz
    apply theorem_3_39_outside _ z _ hc
    rw [examples_3_40a_radius]
    exact EReal.coe_pos.mpr (norm_pos_iff.mpr hz)
  · rintro rfl
    exact helper_power_series_at_zero _
abbrev SuperexponentialPowerSeriesConvergesOnlyAtZero := @examples_3_40a

theorem examples_3_40b_radius : theorem_3_39_radius examples_3_40b_coefficients = ⊤ := by
  apply (theorem_3_39_radius_conventions _).1
  have hn : ∀ᶠ n in atTop, examples_3_40b_coefficients (n+1) ≠ 0 :=
    Eventually.of_forall (fun n => by
      apply one_div_ne_zero
      exact_mod_cast Nat.factorial_ne_zero (n+1))
  have hb := helper_eventual_nonzero_root_ratio (fun n => examples_3_40b_coefficients (n+1)) hn
  have he (n : ℕ) : ‖examples_3_40b_coefficients (n+1+1)‖/‖examples_3_40b_coefficients (n+1)‖ =
      (1:ℝ)/((n:ℝ)+2) := by
    simp only [examples_3_40b_coefficients,norm_div,norm_one]
    simp only [Complex.norm_natCast]
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  have ht : definition_3_1 (fun n => ‖examples_3_40b_coefficients (n+1+1)‖/‖examples_3_40b_coefficients (n+1)‖) 0 := by
    apply (helper_limit_iff _ _).mpr
    simp only [he]
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using
      (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0)).comp (tendsto_add_atTop_nat 1)
  have hz := ((examples_3_18c _ _).mp ht).1
  rw [hz,EReal.coe_zero] at hb
  exact le_antisymm hb (helper_nonnegative_upper_lower_limits _ (fun n => Real.rpow_nonneg (norm_nonneg _) _)).2
abbrev FactorialPowerSeriesRadiusIsInfinite := @examples_3_40b_radius

theorem examples_3_40b (z : ℂ) : definition_3_21_converges (definition_3_38 examples_3_40b_coefficients z) := by
  apply (theorem_3_39_inside _ z ?_).1
  rw [examples_3_40b_radius]
  exact EReal.coe_lt_top _
abbrev FactorialPowerSeriesConvergesEverywhere := @examples_3_40b


theorem examples_3_40c_radius : theorem_3_39_radius (fun _ => (1:ℂ)) = 1 := by
  have ht : definition_3_1 (theorem_3_33_roots (fun _ : ℕ => (1:ℂ))) 1 := by
    apply (helper_limit_iff _ _).mpr
    change Tendsto (fun n : ℕ => ‖(1:ℂ)‖^(1/((n:ℝ)+1))) atTop (𝓝 1)
    simpa only [norm_one,Real.one_rpow] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
  have h := ((examples_3_18c _ _).mp ht).1
  simp only [theorem_3_39_radius,theorem_3_39_alpha,helper_source_reciprocal,h,EReal.coe_one]
  norm_num
abbrev GeometricPowerSeriesRadiusIsOne := @examples_3_40c_radius

theorem examples_3_40c_boundary (z : ℂ) (hz : ‖z‖=1) :
    definition_3_21_diverges (definition_3_38 (fun _ => 1) z) := by
  intro h
  have ht := ((helper_limit_iff _ _).mp (theorem_3_23_terms _ h)).norm
  simp only [definition_3_38,one_mul,norm_pow,hz,one_pow,norm_zero] at ht
  have he : (1:ℝ)=0 := tendsto_nhds_unique tendsto_const_nhds ht
  norm_num at he
abbrev GeometricPowerSeriesDivergesEverywhereOnBoundary := @examples_3_40c_boundary

theorem helper_reciprocal_power_coefficient_radius (k : ℕ) :
    theorem_3_39_radius (fun n : ℕ => 1/(n:ℂ)^k) = 1 := by
  have ht : definition_3_1 (theorem_3_33_roots (fun n : ℕ => 1/((n+1:ℕ):ℂ)^k)) 1 := by
    have h := helper_p_series_roots (k:ℝ)
    apply (helper_limit_iff _ _).mpr
    have hh := (helper_limit_iff _ _).mp h
    convert hh using 1
    ext n
    dsimp only [theorem_3_33_roots]
    rw [norm_div,norm_one,norm_pow,Complex.norm_natCast]
    simp only [Nat.cast_add,Nat.cast_one,Real.rpow_natCast,Real.norm_eq_abs,abs_of_pos (by positivity : (0:ℝ)<1/((n:ℝ)+1)^k)]
  have h := ((examples_3_18c _ _).mp ht).1
  simp only [theorem_3_39_radius,theorem_3_39_alpha,helper_source_reciprocal,h,EReal.coe_one]
  norm_num
abbrev ReciprocalPowerCoefficientSeriesHaveUnitRadius := @helper_reciprocal_power_coefficient_radius

theorem examples_3_40d_radius : theorem_3_39_radius examples_3_40d_coefficients = 1 := by
  change theorem_3_39_radius (fun n : ℕ => 1/(n:ℂ)) = 1
  simpa only [pow_one] using helper_reciprocal_power_coefficient_radius 1
abbrev HarmonicPowerSeriesRadiusIsOne := @examples_3_40d_radius

theorem examples_3_40e_radius : theorem_3_39_radius examples_3_40e_coefficients = 1 :=
  helper_reciprocal_power_coefficient_radius 2
abbrev ReciprocalSquarePowerSeriesRadiusIsOne := @examples_3_40e_radius

theorem examples_3_40d_at_one : definition_3_21_diverges (definition_3_38 examples_3_40d_coefficients 1) := by
  intro h
  have ht := (helper_ordered_series_shift_iff _ 1).mpr h
  have hr : definition_3_21_converges (fun n : ℕ => ((1/((n:ℝ)+1):ℝ):ℂ)) := by
    simpa only [definition_3_38,examples_3_40d_coefficients,one_pow,mul_one,Nat.cast_add,Nat.cast_one,
      Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_add,Complex.ofReal_natCast] using ht
  exact theorem_3_23_harmonic.2 ((helper_complex_real_series_iff _).mp hr)
abbrev HarmonicPowerSeriesDivergesAtOne := @examples_3_40d_at_one

theorem helper_unit_circle_geometric_bound (z : ℂ) (hz : ‖z‖=1) (hz1 : z ≠ 1) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, z^i‖ ≤ 2/‖z-1‖ := by
  rw [geom_sum_eq hz1,norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  simpa only [norm_pow,hz,one_pow,norm_one,one_add_one_eq_two] using norm_sub_le (z^n) 1
abbrev UnitCircleGeometricPartialSumsBounded := @helper_unit_circle_geometric_bound

theorem examples_3_40d_boundary (z : ℂ) (hz : ‖z‖=1) (hz1 : z ≠ 1) :
    definition_3_21_converges (definition_3_38 examples_3_40d_coefficients z) := by
  apply (helper_ordered_series_shift_iff _ 1).mp
  apply (helper_series_cauchy_iff _).mpr
  have hanti : Antitone (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) := by
    intro m n hmn
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hb (n : ℕ) : ‖∑ i ∈ Finset.range n, z^(i+1)‖ ≤ 2/‖z-1‖ := by
    simp_rw [pow_succ]
    rw [← Finset.sum_mul,norm_mul,hz,mul_one]
    exact helper_unit_circle_geometric_bound z hz hz1 n
  have h := hanti.cauchySeq_series_mul_of_tendsto_zero_of_bounded
    tendsto_one_div_add_atTop_nhds_zero_nat hb
  convert h using 1
  ext n
  apply Finset.sum_congr rfl
  intro i hi
  simp [definition_3_38,examples_3_40d_coefficients,Complex.real_smul,div_eq_mul_inv]
abbrev HarmonicPowerSeriesConvergesAtOtherUnitPoints := @examples_3_40d_boundary

theorem examples_3_40e_boundary (z : ℂ) (hz : ‖z‖=1) :
    definition_3_21_converges (definition_3_38 examples_3_40e_coefficients z) ∧
    Summable (fun n => ‖definition_3_38 examples_3_40e_coefficients z n‖) := by
  have h : Summable (fun n : ℕ => 1/(n:ℝ)^2) := by
    simpa only [Real.rpow_natCast] using (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ)<(2:ℕ)))
  have habs : Summable (fun n => ‖definition_3_38 examples_3_40e_coefficients z n‖) := by
    simpa only [definition_3_38,examples_3_40e_coefficients,norm_mul,norm_div,norm_one,norm_pow,
      Complex.norm_natCast,hz,one_pow,mul_one] using h
  obtain ⟨s,hs⟩ := habs.of_norm
  exact ⟨⟨s,(helper_series_limit_iff _ _).mpr hs.tendsto_sum_nat⟩,habs⟩
abbrev ReciprocalSquarePowerSeriesConvergesOnEntireBoundary := @examples_3_40e_boundary


theorem examples_3_40 :
    (theorem_3_39_radius examples_3_40a_coefficients = 0 ∧
      ∀ z, definition_3_21_converges (definition_3_38 examples_3_40a_coefficients z) ↔ z=0) ∧
    (theorem_3_39_radius examples_3_40b_coefficients = ⊤ ∧
      ∀ z, definition_3_21_converges (definition_3_38 examples_3_40b_coefficients z)) ∧
    (theorem_3_39_radius (fun _ => (1:ℂ)) = 1 ∧
      ∀ z, ‖z‖=1 → definition_3_21_diverges (definition_3_38 (fun _ => 1) z)) ∧
    (theorem_3_39_radius examples_3_40d_coefficients = 1 ∧
      definition_3_21_diverges (definition_3_38 examples_3_40d_coefficients 1) ∧
      ∀ z, ‖z‖=1 → z ≠ 1 → definition_3_21_converges (definition_3_38 examples_3_40d_coefficients z)) ∧
    (theorem_3_39_radius examples_3_40e_coefficients = 1 ∧
      ∀ z, ‖z‖=1 → definition_3_21_converges (definition_3_38 examples_3_40e_coefficients z) ∧
        Summable (fun n => ‖definition_3_38 examples_3_40e_coefficients z n‖)) :=
  ⟨⟨examples_3_40a_radius,examples_3_40a⟩,⟨examples_3_40b_radius,examples_3_40b⟩,
    ⟨examples_3_40c_radius,examples_3_40c_boundary⟩,
    ⟨examples_3_40d_radius,examples_3_40d_at_one,examples_3_40d_boundary⟩,
    ⟨examples_3_40e_radius,examples_3_40e_boundary⟩⟩
abbrev FivePowerSeriesRadiiAndBoundaryBehaviors := @examples_3_40

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
