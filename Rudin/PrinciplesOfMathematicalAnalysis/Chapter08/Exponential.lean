import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.EulerNumber
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.Exercises01
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Chapter03

theorem exponential_series (z : ℂ) :
    HasSum (fun n : ℕ => z^n / n.factorial) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp z
noncomputable abbrev ComplexExponentialSeries := @exponential_series

theorem exponential_add (z w : ℂ) : Complex.exp (z+w) = Complex.exp z * Complex.exp w :=
  Complex.exp_add z w
noncomputable abbrev ExponentialAddition := @exponential_add

theorem exponential_inverse (z : ℂ) : Complex.exp z * Complex.exp (-z) = 1 ∧ Complex.exp z ≠ 0 :=
  ⟨by rw [← exponential_add,add_neg_cancel,Complex.exp_zero],Complex.exp_ne_zero z⟩
noncomputable abbrev ExponentialInverse := @exponential_inverse

theorem exponential_real :
    (∀ x, 0 < Real.exp x) ∧ StrictMono Real.exp ∧ Tendsto Real.exp atTop atTop ∧
    Tendsto Real.exp atBot (𝓝 0) :=
  ⟨Real.exp_pos,Real.exp_strictMono,Real.tendsto_exp_atTop,Real.tendsto_exp_atBot⟩
noncomputable abbrev ExponentialOrderAndLimits := @exponential_real

theorem exponential_deriv (z : ℂ) : HasDerivAt Complex.exp (Complex.exp z) z :=
  Complex.hasDerivAt_exp z
noncomputable abbrev ExponentialDerivative := @exponential_deriv

theorem exponential_sum {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    Complex.exp (∑ i ∈ s, z i) = ∏ i ∈ s, Complex.exp (z i) :=
  Complex.exp_sum s z
noncomputable abbrev ExponentialFiniteSum := @exponential_sum

theorem exponential_nat (n : ℕ) : Real.exp n = definition_3_30 ^ n := by
  rw [definition_3_30_eq_exp,← Real.exp_nat_mul,mul_one]
noncomputable abbrev ExponentialNaturalPower := @exponential_nat

theorem exponential_fraction {m n : ℕ} (hm : 0 < m) :
    Real.exp ((n:ℝ)/m)^m = definition_3_30^n := by
  rw [← exponential_nat,← Real.exp_nat_mul,mul_div_cancel₀ _ (by positivity)]
noncomputable abbrev ExponentialRationalRoot := @exponential_fraction

theorem exponential_rational (p : ℚ) : Real.exp p = definition_3_30 ^ (p:ℝ) := by
  rw [definition_3_30_eq_exp,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,one_mul]
noncomputable abbrev ExponentialRationalPower := @exponential_rational

theorem power_supremum {b : ℝ} (hb : 1 < b) (x : ℝ) :
    IsLUB {y : ℝ | ∃ t : ℚ, (t:ℝ) < x ∧ y = b^(t:ℝ)} (b^x) := by
  refine ⟨?_,?_⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact Real.rpow_le_rpow_of_exponent_le hb.le ht.le
  intro y hy
  by_contra! h
  by_cases P : 0 < y
  · obtain ⟨t,l,u⟩ := exists_rat_btwn ((Real.logb_lt_iff_lt_rpow hb P).mpr h)
    exact ((Real.logb_lt_iff_lt_rpow hb P).mp l).not_ge (hy ⟨t,u,rfl⟩)
  obtain ⟨t,ht⟩ := exists_rat_lt x
  exact P ((Real.rpow_pos_of_pos (zero_lt_one.trans hb) (t:ℝ)).trans_le (hy ⟨t,ht,rfl⟩))
noncomputable abbrev StrictRationalPowerSupremum := @power_supremum

theorem exponential_power (x : ℝ) :
    Real.exp x = definition_3_30 ^ x ∧
    IsLUB {y : ℝ | ∃ t : ℚ, (t:ℝ) < x ∧ y = definition_3_30^(t:ℝ)} (Real.exp x) := by
  have H : Real.exp x = definition_3_30 ^ x := by
    rw [definition_3_30_eq_exp,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,one_mul]
  exact ⟨H,H.symm ▸ power_supremum (b := definition_3_30)
    (by rw [definition_3_30_eq_exp]; exact Real.one_lt_exp_iff.mpr zero_lt_one) x⟩
noncomputable abbrev EulerPowerSupremum := @exponential_power
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
