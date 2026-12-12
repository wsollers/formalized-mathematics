import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.UpperLowerLimits
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology

theorem theorem_3_20a (p : ℝ) (hp : 0 < p) :
    definition_3_1 (fun n : ℕ => ((n : ℝ) + 1) ^ (-p)) 0 := by
  apply (helper_limit_iff _ _).mpr
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using (tendsto_rpow_neg_atTop hp).comp
    ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).comp (tendsto_add_atTop_nat 1))
abbrev NegativePowersTendToZero := @theorem_3_20a

theorem theorem_3_20b (p : ℝ) (hp : 0 < p) :
    definition_3_1 (fun n : ℕ => p ^ (1 / ((n : ℝ) + 1))) 1 := by
  apply (helper_limit_iff _ _).mpr
  simpa only [Function.comp_def,Real.rpow_zero] using (Real.continuousAt_const_rpow (ne_of_gt hp) (b := (0:ℝ))).tendsto.comp
    (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0))
abbrev RootsOfPositiveConstantsTendToOne := @theorem_3_20b

theorem theorem_3_20c :
    definition_3_1 (fun n : ℕ => ((n : ℝ) + 1) ^ (1 / ((n : ℝ) + 1))) 1 := by
  apply (helper_limit_iff _ _).mpr
  simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using (tendsto_rpow_div.comp
    ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).comp (tendsto_add_atTop_nat 1)))
abbrev NthRootsOfNConvergeToOne := @theorem_3_20c

theorem theorem_3_20d (p α : ℝ) (hp : 0 < p) :
    definition_3_1 (fun n : ℕ => ((n : ℝ) + 1) ^ α / (1+p) ^ (n+1)) 0 := by
  obtain ⟨k,hk⟩ := exists_nat_ge α
  apply (helper_limit_iff _ _).mpr
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt k (by linarith : 1 < 1+p)).comp
    (tendsto_add_atTop_nat 1)
  apply _root_.squeeze_zero (fun n => by positivity) _ hlim
  intro n
  dsimp
  apply div_le_div_of_nonneg_right _ (by positivity)
  push_cast
  simpa only [Nat.cast_add,Nat.cast_one,Real.rpow_natCast] using
    Real.rpow_le_rpow_of_exponent_le (by have h : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith : (1:ℝ) ≤ (n:ℝ)+1) hk
abbrev ExponentialsDominateRealPowers := @theorem_3_20d

theorem theorem_3_20e (x : ℝ) (hx : |x| < 1) :
    definition_3_1 (fun n : ℕ => x ^ n) 0 := by
  exact (helper_limit_iff _ _).mpr (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hx)
abbrev PowersInsideUnitIntervalTendToZero := @theorem_3_20e

theorem theorem_3_20 :
    (∀ p : ℝ, 0 < p → definition_3_1 (fun n : ℕ => ((n:ℝ)+1)^(-p)) 0) ∧
    (∀ p : ℝ, 0 < p → definition_3_1 (fun n : ℕ => p^(1/((n:ℝ)+1))) 1) ∧
    definition_3_1 (fun n : ℕ => ((n:ℝ)+1)^(1/((n:ℝ)+1))) 1 ∧
    (∀ p α : ℝ, 0 < p → definition_3_1 (fun n : ℕ => ((n:ℝ)+1)^α/(1+p)^(n+1)) 0) ∧
    (∀ x : ℝ, |x| < 1 → definition_3_1 (fun n : ℕ => x^n) 0) :=
  ⟨theorem_3_20a,theorem_3_20b,theorem_3_20c,theorem_3_20d,theorem_3_20e⟩
abbrev FiveSpecialSequenceLimits := @theorem_3_20

theorem helper_root_power (p : ℝ) (hp : 0 ≤ p) (n : ℕ) (hn : 0 < n) :
    (p ^ (1/(n:ℝ))) ^ n = p := by
  rw [← Real.rpow_mul_natCast hp]
  have hne : (n:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  rw [one_div_mul_cancel hne,Real.rpow_one]
abbrev PositiveRootPowerIdentity := @helper_root_power

theorem special_sequence_estimates_constant (p : ℝ) (hp : 1 < p) (n : ℕ) (hn : 0 < n) :
    0 < p^(1/(n:ℝ))-1 ∧ p^(1/(n:ℝ))-1 ≤ (p-1)/(n:ℝ) := by
  have hpos : 0 < p^(1/(n:ℝ))-1 := sub_pos.mpr (Real.one_lt_rpow hp (by positivity))
  refine ⟨hpos, (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr ?_⟩
  have h := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ p^(1/(n:ℝ))-1) n
  rw [add_sub_cancel,helper_root_power p (by linarith) n hn] at h
  nlinarith
abbrev ConstantRootBinomialBound := @special_sequence_estimates_constant

theorem helper_binomial_quadratic (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    1 + (n:ℝ)*x + (n:ℝ)*((n:ℝ)-1)/2*x^2 ≤ (1+x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1+x)
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have hnprod : 0 ≤ (n:ℝ)*((n:ℝ)-1) := by
      by_cases hz : n=0
      · simp [hz]
      · have : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
        positivity
    have hc := mul_nonneg hnprod (pow_nonneg hx 3)
    simp only [Nat.cast_succ, pow_succ (1+x)]
    nlinarith
abbrev BinomialQuadraticLowerBound := @helper_binomial_quadratic

theorem special_sequence_estimates_self (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ (n:ℝ)^(1/(n:ℝ))-1 ∧
    (n:ℝ)^(1/(n:ℝ))-1 ≤ Real.sqrt (2/((n:ℝ)-1)) := by
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hx : 0 ≤ (n:ℝ)^(1/(n:ℝ))-1 := sub_nonneg.mpr
    (Real.one_le_rpow (by linarith) (by positivity))
  refine ⟨hx,?_⟩
  have h := helper_binomial_quadratic ((n:ℝ)^(1/(n:ℝ))-1) hx n
  rw [add_sub_cancel,helper_root_power _ (by positivity) _ (by omega)] at h
  have hsq := Real.sq_sqrt (by apply div_nonneg (by norm_num); linarith : 0 ≤ 2/((n:ℝ)-1))
  have hden : (n:ℝ)-1 > 0 := by linarith
  have hdiv : 2/((n:ℝ)-1)*((n:ℝ)-1)=2 := div_mul_cancel₀ _ (ne_of_gt hden)
  have hnx := mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) hx
  have hb : (((n:ℝ)^(1/(n:ℝ))-1)^2) ≤ 2/((n:ℝ)-1) := by
    have hnpos : (0:ℝ) < n := by linarith
    have hsmall : ((n:ℝ)-1)*((n:ℝ)^(1/(n:ℝ))-1)^2 ≤ 2 := by
      apply (mul_le_mul_iff_right₀ hnpos).mp
      nlinarith only [h,hnx]
    exact (le_div_iff₀ hden).mpr (by nlinarith only [hsmall])
  have hs := Real.sqrt_nonneg (2/((n:ℝ)-1))
  nlinarith
abbrev SelfRootBinomialBound := @special_sequence_estimates_self

theorem helper_choose_lower_bound (n k : ℕ) (hk : 0 < k) (hn : 2*k < n) :
    (n:ℝ)^k / 2^k < (k.factorial:ℝ) * (n.choose k:ℝ) := by
  have hnat := Nat.pow_sub_le_descFactorial n k
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hnat
  have hc : ((n+1-k:ℕ):ℝ)^k ≤ (k.factorial:ℝ)*(n.choose k:ℝ) := by
    exact_mod_cast hnat
  have hbase : (n:ℝ)/2 < ((n+1-k:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one]
    have hnk : 2*(k:ℝ) < n := by exact_mod_cast hn
    linarith
  have hp := pow_lt_pow_left₀ hbase (by positivity : (0:ℝ) ≤ (n:ℝ)/2) (Nat.ne_of_gt hk)
  rw [div_pow] at hp
  exact hp.trans_le hc
abbrev BinomialCoefficientPolynomialLowerBound := @helper_choose_lower_bound

theorem special_sequence_estimates_geometric (p : ℝ) (hp : 0 < p)
    (n k : ℕ) (hk : 0 < k) (hn : 2*k < n) :
    p^k*(n:ℝ)^k/(2^k*(k.factorial:ℝ)) < (1+p)^n := by
  have hb := helper_choose_lower_bound n k hk hn
  have hfact : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hsmall : p^k*(n:ℝ)^k/(2^k*(k.factorial:ℝ)) < p^k*(n.choose k:ℝ) := by
    apply (div_lt_iff₀ (mul_pos (by positivity) hfact)).mpr
    have hh := (div_lt_iff₀ (by positivity : (0:ℝ)<2^k)).mp hb
    have hhh := mul_lt_mul_of_pos_left hh (pow_pos hp k)
    nlinarith only [hhh]
  apply hsmall.trans_le
  rw [add_comm 1 p,add_pow]
  simpa using (Finset.single_le_sum (f := fun m => p^m * (1:ℝ)^(n-m) * (n.choose m:ℝ))
    (fun m _ => by positivity) (Finset.mem_range.mpr (by omega : k < n+1)))
abbrev GeometricBinomialPolynomialLowerBound := @special_sequence_estimates_geometric

theorem special_sequence_estimates_ratio (p α : ℝ) (hp : 0 < p)
    (n k : ℕ) (hk : 0 < k) (hn : 2*k < n) (_hα : α < k) :
    (n:ℝ)^α/(1+p)^n < (2/p)^k*(k.factorial:ℝ)*(n:ℝ)^(α-(k:ℝ)) := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hb := special_sequence_estimates_geometric p hp n k hk hn
  have h := div_lt_div_of_pos_left (Real.rpow_pos_of_pos hnpos α) (by positivity) hb
  apply h.trans_eq
  rw [Real.rpow_sub hnpos,Real.rpow_natCast,div_pow]
  field_simp
abbrev PolynomialGeometricRatioEstimate := @special_sequence_estimates_ratio

theorem special_sequence_estimates :
    (∀ p : ℝ, 1 < p → ∀ n : ℕ, 0 < n →
      0 < p^(1/(n:ℝ))-1 ∧ p^(1/(n:ℝ))-1 ≤ (p-1)/(n:ℝ)) ∧
    (∀ n : ℕ, 2 ≤ n → 0 ≤ (n:ℝ)^(1/(n:ℝ))-1 ∧
      (n:ℝ)^(1/(n:ℝ))-1 ≤ Real.sqrt (2/((n:ℝ)-1))) ∧
    (∀ p : ℝ, 0 < p → ∀ n k : ℕ, 0 < k → 2*k < n →
      p^k*(n:ℝ)^k/(2^k*(k.factorial:ℝ)) < (1+p)^n) ∧
    (∀ p α : ℝ, 0 < p → ∀ n k : ℕ, 0 < k → 2*k < n → α < k →
      (n:ℝ)^α/(1+p)^n < (2/p)^k*(k.factorial:ℝ)*(n:ℝ)^(α-(k:ℝ))) :=
  ⟨special_sequence_estimates_constant,special_sequence_estimates_self,
    special_sequence_estimates_geometric,special_sequence_estimates_ratio⟩
abbrev BinomialBoundsForSpecialLimits := @special_sequence_estimates

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03

