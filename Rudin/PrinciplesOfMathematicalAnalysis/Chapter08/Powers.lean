import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Uniform
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {c : ℕ → E} {r s x : ℝ}

def expansion (c : ℕ → E) (a : ℝ) (f : ℝ → E) (R : ℝ) :=
  ∀ x : ℝ, |x-a| < R → HasSum (fun n => (x-a)^n • c n) (f x)
noncomputable abbrev PowerExpansion := @expansion

def helper_sum (c : ℕ → E) (t : ℝ) := ∑' n, t^n • c n
noncomputable abbrev PowerValue := @helper_sum

def helper_diff (c : ℕ → E) (n : ℕ) := (n+1:ℝ) • c (n+1)
noncomputable abbrev DerivedCoefficients := @helper_diff

theorem helper_majorants (h : Summable fun n => r^n • c n) (p : 0 ≤ s) (q : s < r) :
    Summable (fun n => s^n * ‖c n‖) ∧ Summable (fun n => s^n * ‖DerivedCoefficients c n‖) := by
  have R := p.trans_lt q
  obtain ⟨M,B⟩ := exists_norm_le_of_cauchySeq h.hasSum.tendsto_sum_nat.cauchySeq
  have U : ‖s/r‖ < 1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact (div_lt_one R).mpr q
  have G := summable_geometric_of_norm_lt_one U
  have D (n : ℕ) : ‖r^n • c n‖ = r^n * ‖c n‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  constructor
  · apply Summable.of_nonneg_of_le (fun n => by positivity) _ (G.mul_right M)
    intro n
    have hn := B n
    rw [D] at hn
    apply le_trans _ (mul_le_mul_of_nonneg_left hn (pow_nonneg (div_nonneg p R.le) n))
    apply le_of_eq
    rw [div_pow]; field_simp
  have L := (summable_pow_mul_geometric_of_norm_lt_one 1 U).add G
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ (L.mul_right (M/r))
  intro n
  have hn := B (n+1)
  rw [D] at hn
  simp only [DerivedCoefficients,helper_diff,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ (n+1:ℝ) by positivity),pow_one]
  apply le_trans _ (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hn R.le)
    (show 0 ≤ (n:ℝ)*(s/r)^n+(s/r)^n by positivity))
  rw [div_pow,pow_succ]
  apply le_of_eq
  field_simp
noncomputable abbrev InteriorMajorants := @helper_majorants

theorem theorem_8_1_uniform (h : Summable fun n => r^n • c n) (p : 0 ≤ s) (q : s < r) :
    Chapter07.UniformSeries (fun n (t : ℝ) => t^n • c n) (PowerValue c) (Icc (-s) s) :=
  Chapter07.theorem_7_10 (helper_majorants h p q).1 (fun n t ht => by
    rw [norm_smul,norm_pow,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ht) _) (norm_nonneg _))
noncomputable abbrev UniformPowerSeries := @theorem_8_1_uniform

theorem theorem_8_1 (h : Summable fun n => r^n • c n) (hx : |x| < r) :
    HasDerivAt (PowerValue c) (PowerValue (DerivedCoefficients c) x) x := by
  obtain ⟨s,p,q⟩ := exists_between hx
  have P := (abs_nonneg x).trans_lt p
  have A := helper_majorants h P.le q
  let v := fun (n : ℕ) (t : ℝ) => ((n:ℝ)*t^(n-1)) • c n
  let M := fun n : ℕ => ((n:ℝ)*s^(n-1))*‖c n‖
  have S : Summable M := by
    rw [← summable_nat_add_iff 1]
    refine A.2.congr fun n => ?_
    simp [M,DerivedCoefficients,helper_diff,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ (n+1:ℝ) by positivity), mul_left_comm,mul_comm,mul_assoc]
  have B (n) (t : ℝ) (ht : t ∈ Ioo (-s) s) : ‖v n t‖ ≤ M n := by
    simp only [v,M,norm_smul,norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_lt.mpr ht).le _) (by positivity)) (norm_nonneg _)
  have X := abs_lt.mp p
  have Z : Summable (fun n => (0:ℝ)^n • c n) := by
    rw [← summable_nat_add_iff 1]; simp
  have T := hasDerivAt_tsum_of_isPreconnected (g := fun n (t : ℝ) => t^n • c n)
    S isOpen_Ioo isPreconnected_Ioo (fun n y _ => (hasDerivAt_pow n y).smul_const (c n)) B
    (show (0:ℝ) ∈ Ioo (-s) s from ⟨neg_lt_zero.mpr P,P⟩) Z (show x ∈ Ioo (-s) s from X)
  have W := Summable.of_norm_bounded S (fun n => B n x X)
  rw [W.tsum_eq_zero_add] at T
  simpa [PowerValue,helper_sum,v,DerivedCoefficients,helper_diff,smul_smul,mul_comm] using! T
noncomputable abbrev PowerSeriesDerivative := @theorem_8_1
end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
