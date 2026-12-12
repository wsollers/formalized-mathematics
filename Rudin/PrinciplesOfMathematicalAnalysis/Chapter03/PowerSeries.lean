import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.RatioRootInequalities
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology

def definition_3_38 (c : ℕ → ℂ) (z : ℂ) : ℕ → ℂ := fun n => c n*z^n
abbrev ComplexPowerSeries := @definition_3_38

noncomputable def theorem_3_39_alpha (c : ℕ → ℂ) : EReal :=
  definition_3_16_upper (theorem_3_33_roots (fun n => c (n+1)))
noncomputable abbrev PowerSeriesUpperCoefficientRootLimit := @theorem_3_39_alpha

noncomputable def helper_source_reciprocal (α : EReal) : EReal := if α=0 then ⊤ else α⁻¹
noncomputable abbrev NonnegativeExtendedReciprocalWithInfiniteZeroInverse := @helper_source_reciprocal

noncomputable def theorem_3_39_radius (c : ℕ → ℂ) : EReal := helper_source_reciprocal (theorem_3_39_alpha c)
noncomputable abbrev PowerSeriesRadiusOfConvergence := @theorem_3_39_radius

theorem helper_radius_product_criterion (α : EReal) (hα : 0 ≤ α) (r : ℝ) (hr : 0 ≤ r) :
    ((r:EReal) < helper_source_reciprocal α → (r:EReal)*α < 1) ∧
    (helper_source_reciprocal α < (r:EReal) → 1 < (r:EReal)*α) := by
  induction α using EReal.rec with
  | bot => norm_num at hα
  | top =>
    by_cases hr0 : r=0
    · subst r; simp [helper_source_reciprocal]
    · have hrpos : 0<r := lt_of_le_of_ne hr (Ne.symm hr0)
      have he : (0:EReal)<(r:EReal) := EReal.coe_pos.mpr hrpos
      simp [helper_source_reciprocal,EReal.mul_top_of_pos he,he,not_lt_of_ge he.le]
      exact EReal.coe_lt_top 1
  | coe x =>
    have hx : 0 ≤ x := EReal.coe_nonneg.mp hα
    by_cases hx0 : x=0
    · subst x; simp [helper_source_reciprocal]
    · have hxpos : 0<x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hxE : (x:EReal) ≠ 0 := by exact_mod_cast hx0
      simp only [helper_source_reciprocal,if_neg hxE,← EReal.coe_inv,← EReal.coe_mul,
        ← EReal.coe_one,EReal.coe_lt_coe_iff]
      constructor
      · exact fun h => (lt_div_iff₀ hxpos).mp (by simpa only [inv_eq_one_div] using h)
      · exact fun h => (div_lt_iff₀ hxpos).mp (by simpa only [inv_eq_one_div] using h)
abbrev RadiusInequalitiesImplyRootProductTests := @helper_radius_product_criterion

theorem theorem_3_39_radius_conventions (c : ℕ → ℂ) :
    (theorem_3_39_alpha c = 0 → theorem_3_39_radius c = ⊤) ∧
    (theorem_3_39_alpha c = ⊤ → theorem_3_39_radius c = 0) ∧
    (∀ x : ℝ, 0<x → theorem_3_39_alpha c = (x:EReal) → theorem_3_39_radius c = ((1/x:ℝ):EReal)) := by
  refine ⟨fun h => by simp [theorem_3_39_radius,helper_source_reciprocal,h],
    fun h => by simp [theorem_3_39_radius,helper_source_reciprocal,h],?_⟩
  intro x hx h
  have hxE : (x:EReal) ≠ 0 := by exact_mod_cast ne_of_gt hx
  simp [theorem_3_39_radius,helper_source_reciprocal,h,hxE,one_div,EReal.coe_inv]
abbrev PowerSeriesRadiusZeroAndInfinityConventions := @theorem_3_39_radius_conventions

theorem helper_power_series_root_identity (c : ℕ → ℂ) (z : ℂ) (n : ℕ) :
    theorem_3_33_roots (fun n => definition_3_38 c z (n+1)) n =
      ‖z‖*theorem_3_33_roots (fun n => c (n+1)) n := by
  dsimp only [theorem_3_33_roots,definition_3_38]
  rw [norm_mul,norm_pow,Real.mul_rpow (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)]
  have he := Real.pow_rpow_inv_natCast (norm_nonneg z) (Nat.succ_ne_zero n)
  simp only [Nat.cast_succ,← one_div] at he
  rw [he,mul_comm]
abbrev PowerSeriesTermRootFactorization := @helper_power_series_root_identity

theorem helper_power_series_upper_root (c : ℕ → ℂ) (z : ℂ) :
    definition_3_16_upper (theorem_3_33_roots (fun n => definition_3_38 c z (n+1))) =
      (‖z‖:EReal)*theorem_3_39_alpha c := by
  simp only [helper_upper_eq_limsup,theorem_3_39_alpha,helper_power_series_root_identity,EReal.coe_mul]
  exact EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (norm_nonneg _)) (EReal.coe_ne_top _)
abbrev UpperRootLimitOfPowerSeriesTerms := @helper_power_series_upper_root

theorem theorem_3_39_inside (c : ℕ → ℂ) (z : ℂ) (hz : (‖z‖:EReal) < theorem_3_39_radius c) :
    definition_3_21_converges (definition_3_38 c z) ∧ Summable (fun n => ‖definition_3_38 c z n‖) := by
  have hα : 0 ≤ theorem_3_39_alpha c :=
    (helper_nonnegative_upper_lower_limits _ (fun n => Real.rpow_nonneg (norm_nonneg _) _)).2
  have ht : definition_3_16_upper (theorem_3_33_roots (fun n => definition_3_38 c z (n+1))) < 1 := by
    rw [helper_power_series_upper_root]
    exact (helper_radius_product_criterion _ hα ‖z‖ (norm_nonneg _)).1 hz
  have habs := (theorem_3_33_converges _ ht).2
  have hfull : Summable (fun n => ‖definition_3_38 c z n‖) :=
    (summable_nat_add_iff 1 (f := fun n => ‖definition_3_38 c z n‖)).mp habs
  obtain ⟨s,hs⟩ := hfull.of_norm
  exact ⟨⟨s,(helper_series_limit_iff _ _).mpr hs.tendsto_sum_nat⟩,hfull⟩
abbrev PowerSeriesConvergeAbsolutelyInsideRadius := @theorem_3_39_inside

theorem theorem_3_39_outside (c : ℕ → ℂ) (z : ℂ) (hz : theorem_3_39_radius c < (‖z‖:EReal)) :
    definition_3_21_diverges (definition_3_38 c z) := by
  intro hc
  have hα : 0 ≤ theorem_3_39_alpha c :=
    (helper_nonnegative_upper_lower_limits _ (fun n => Real.rpow_nonneg (norm_nonneg _) _)).2
  have ht : 1 < definition_3_16_upper (theorem_3_33_roots (fun n => definition_3_38 c z (n+1))) := by
    rw [helper_power_series_upper_root]
    exact (helper_radius_product_criterion _ hα ‖z‖ (norm_nonneg _)).2 hz
  apply remarks_3_36_root_nonvanishing _ ht
  apply (helper_limit_iff _ _).mpr
  exact ((helper_limit_iff _ _).mp (theorem_3_23_terms _ hc)).comp (tendsto_add_atTop_nat 1)
abbrev PowerSeriesDivergeOutsideRadius := @theorem_3_39_outside

theorem theorem_3_39 (c : ℕ → ℂ) :
    (∀ z, (‖z‖:EReal) < theorem_3_39_radius c →
      definition_3_21_converges (definition_3_38 c z) ∧ Summable (fun n => ‖definition_3_38 c z n‖)) ∧
    (∀ z, theorem_3_39_radius c < (‖z‖:EReal) → definition_3_21_diverges (definition_3_38 c z)) :=
  ⟨theorem_3_39_inside c,theorem_3_39_outside c⟩
abbrev CauchyHadamardRadiusOfConvergence := @theorem_3_39

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
