import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.ExercisesSeries
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology

theorem helper_radius_infinite_iff_alpha_zero (c : ℕ → ℂ) :
    theorem_3_39_radius c=⊤ ↔ theorem_3_39_alpha c=0 := by
  unfold theorem_3_39_radius
  generalize theorem_3_39_alpha c = α
  by_cases h : α=0
  · simp [helper_source_reciprocal,h]
  · have hinv : α⁻¹ ≠ ⊤ := by
      induction α using EReal.rec with
      | bot => norm_num
      | top => norm_num
      | coe x => rw [← EReal.coe_inv]; exact EReal.coe_ne_top _
    simp [helper_source_reciprocal,h,hinv]
abbrev InfiniteRadiusExactlyZeroUpperRootLimit := @helper_radius_infinite_iff_alpha_zero

theorem helper_radius_one_iff_alpha_one (c : ℕ → ℂ) :
    theorem_3_39_radius c=1 ↔ theorem_3_39_alpha c=1 := by
  unfold theorem_3_39_radius
  generalize theorem_3_39_alpha c = α
  induction α using EReal.rec with
  | bot => norm_num [helper_source_reciprocal]; exact EReal.bot_ne_coe 1
  | top => norm_num [helper_source_reciprocal]; exact EReal.top_ne_coe 1
  | coe x =>
    by_cases hx : x=0
    · subst x; norm_num [helper_source_reciprocal]; exact EReal.top_ne_coe 1
    · have hxE : (x:EReal) ≠ 0 := by exact_mod_cast hx
      simp [helper_source_reciprocal,hxE,← EReal.coe_inv,← EReal.coe_one, EReal.coe_eq_coe_iff]
abbrev UnitRadiusExactlyUnitUpperRootLimit := @helper_radius_one_iff_alpha_one

theorem helper_polynomial_coefficient_alpha (k : ℕ) :
    theorem_3_39_alpha (fun n : ℕ => (n:ℂ)^k)=1 := by
  have he (n : ℕ) : theorem_3_33_roots (fun n : ℕ => ((n+1:ℕ):ℂ)^k) n =
      (((n:ℝ)+1)^(1/((n:ℝ)+1)))^k := by
    dsimp only [theorem_3_33_roots]
    rw [norm_pow,Complex.norm_natCast,← Real.rpow_natCast_mul (Nat.cast_nonneg (n+1)),mul_comm,
      Real.rpow_mul_natCast (Nat.cast_nonneg (n+1))]
    simp only [Nat.cast_add,Nat.cast_one]
  have ht : definition_3_1 (theorem_3_33_roots (fun n : ℕ => ((n+1:ℕ):ℂ)^k)) 1 := by
    apply (helper_limit_iff _ _).mpr
    have hf := funext he
    rw [hf]
    simpa only [one_pow] using ((helper_limit_iff _ _).mp theorem_3_20c).pow k
  exact ((examples_3_18c _ _).mp ht).1
abbrev PolynomialCoefficientUpperRootLimitIsOne := @helper_polynomial_coefficient_alpha

theorem exercise_3_9a : theorem_3_39_radius (fun n : ℕ => (n:ℂ)^3)=1 :=
  (helper_radius_one_iff_alpha_one _).mpr (helper_polynomial_coefficient_alpha 3)
abbrev CubicCoefficientPowerSeriesRadius := @exercise_3_9a

theorem exercise_3_9b : theorem_3_39_radius (fun n : ℕ => (2:ℂ)^n/(n.factorial:ℂ))=⊤ := by
  have he : (fun n : ℕ => (2:ℂ)^n/(n.factorial:ℂ)) = definition_3_38 examples_3_40b_coefficients 2 := by
    funext n
    simp only [definition_3_38,examples_3_40b_coefficients]
    ring
  rw [he,helper_radius_infinite_iff_alpha_zero]
  change definition_3_16_upper (theorem_3_33_roots (fun n => definition_3_38 examples_3_40b_coefficients 2 (n+1)))=0
  rw [helper_power_series_upper_root,(helper_radius_infinite_iff_alpha_zero _).mp examples_3_40b_radius,mul_zero]
abbrev ExponentialCoefficientPowerSeriesRadius := @exercise_3_9b

theorem exercise_3_9c : theorem_3_39_radius (fun n : ℕ => (2:ℂ)^n/(n:ℂ)^2)=((1/2:ℝ):EReal) := by
  have he : (fun n : ℕ => (2:ℂ)^n/(n:ℂ)^2) = definition_3_38 examples_3_40e_coefficients 2 := by
    funext n
    simp only [definition_3_38,examples_3_40e_coefficients]
    ring
  rw [he]
  apply (theorem_3_39_radius_conventions _).2.2 2 (by norm_num)
  change definition_3_16_upper (theorem_3_33_roots (fun n => definition_3_38 examples_3_40e_coefficients 2 (n+1)))=2
  rw [helper_power_series_upper_root,(helper_radius_one_iff_alpha_one _).mp examples_3_40e_radius]
  norm_num
  rfl
abbrev ScaledReciprocalSquarePowerSeriesRadius := @exercise_3_9c

theorem exercise_3_9d : theorem_3_39_radius (fun n : ℕ => (n:ℂ)^3/(3:ℂ)^n)=3 := by
  have he : (fun n : ℕ => (n:ℂ)^3/(3:ℂ)^n) = definition_3_38 (fun n : ℕ => (n:ℂ)^3) (1/3) := by
    funext n
    simp only [definition_3_38,div_pow,one_pow]
    ring
  rw [he]
  have ha : theorem_3_39_alpha (definition_3_38 (fun n : ℕ => (n:ℂ)^3) (1/3))=((1/3:ℝ):EReal) := by
    change definition_3_16_upper (theorem_3_33_roots (fun n => definition_3_38 (fun n : ℕ => (n:ℂ)^3) (1/3) (n+1)))=_
    rw [helper_power_series_upper_root,helper_polynomial_coefficient_alpha]
    norm_num [norm_div]
  have h := (theorem_3_39_radius_conventions _).2.2 (1/3) (by norm_num) ha
  norm_num at h ⊢
  exact h
abbrev CubicOverGeometricCoefficientPowerSeriesRadius := @exercise_3_9d

theorem exercise_3_9 :
    theorem_3_39_radius (fun n : ℕ => (n:ℂ)^3)=1 ∧
    theorem_3_39_radius (fun n : ℕ => (2:ℂ)^n/(n.factorial:ℂ))=⊤ ∧
    theorem_3_39_radius (fun n : ℕ => (2:ℂ)^n/(n:ℂ)^2)=((1/2:ℝ):EReal) ∧
    theorem_3_39_radius (fun n : ℕ => (n:ℂ)^3/(3:ℂ)^n)=3 :=
  ⟨exercise_3_9a,exercise_3_9b,exercise_3_9c,exercise_3_9d⟩
abbrev FourPowerSeriesRadii := @exercise_3_9


theorem exercise_3_10 (c : ℕ → ℤ) (hc : ∀ N : ℕ, ∃ n ≥ N, c n ≠ 0) :
    theorem_3_39_radius (fun n => (c n:ℂ)) ≤ 1 := by
  apply le_of_not_gt
  intro hr
  have hconv := (theorem_3_39_inside (fun n => (c n:ℂ)) 1 (by simpa only [norm_one,EReal.coe_one] using hr)).1
  have ht := ((helper_limit_iff _ _).mp (theorem_3_23_terms _ hconv)).norm
  have he : ∀ᶠ n in atTop, ‖(c n:ℂ)‖<1 := by
    simpa only [definition_3_38,one_pow,mul_one] using
      ht.eventually (gt_mem_nhds (show ‖(0:ℂ)‖<1 by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  obtain ⟨n,hn,hcn⟩ := hc N
  have hsmall := hN n hn
  have hlarge : (1:ℝ) ≤ ‖(c n:ℂ)‖ := by
    rw [Complex.norm_intCast]
    have hp : (0:ℤ) < |c n| := abs_pos.mpr hcn
    have hone : (1:ℤ) ≤ |c n| := by omega
    exact_mod_cast hone
  linarith
abbrev InfinitelyManyNonzeroIntegerCoefficientsForceRadiusAtMostOne := @exercise_3_10

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
