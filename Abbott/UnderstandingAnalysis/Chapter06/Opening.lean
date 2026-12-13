import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Leibniz
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.NumberTheory.ZetaValues

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
open Real

theorem theorem_P179L021 : (∑' n : ℕ, (1:ℝ)/n^2) < 2 := by
  rw [hasSum_zeta_two.tsum_eq]
  nlinarith [pi_lt_d2,pi_pos]
abbrev BaselBound := @theorem_P179L021

theorem theorem_P179L055 (h : |x| < 1) : HasSum (fun n : ℕ => x^n) (1/(1-x)) := by
  simpa using hasSum_geometric_of_abs_lt_one h
abbrev GeometricSeries := @theorem_P179L055

theorem theorem_P180L006 : HasSum (fun n : ℕ => (1/2:ℝ)^n) 2 ∧ HasSum (fun n : ℕ => (-1/3:ℝ)^n) (3/4) :=
  ⟨hasSum_geometric_two,by convert! theorem_P179L055 (x := -1/3) (by norm_num) using 1; norm_num⟩
abbrev GeometricValues := @theorem_P180L006

theorem scalarSum {u : ℕ → ℝ}
    (h : HasFPowerSeriesOnBall F (.ofScalars ℝ u) 0 1) (p : |x| < 1) :
    HasSum (fun n => u n*x^n) (F x) := by
  have hx : edist x (0:ℝ) < 1 := by
    rw [edist_dist,Real.dist_eq,sub_zero,ENNReal.ofReal_lt_one]
    exact p
  simpa [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,mul_comm] using h.hasSum hx

theorem theorem_P180L017 (h : |x| < 1) : HasSum (fun n : ℕ => (n+1:ℝ)*x^n) (1/(1-x)^2) :=
  scalarSum one_div_one_sub_sq_hasFPowerSeriesOnBall_zero h
abbrev DifferentiatedGeometric := @theorem_P180L017

theorem theorem_P180L025 : HasSum (fun n : ℕ => (n+1:ℝ)*(1/2:ℝ)^n) 4 := by
  convert! theorem_P180L017 (x := 1/2) (by norm_num) using 1; norm_num
abbrev GeometricMoment := @theorem_P180L025

theorem theorem_P180L046 (h : |x| < 1) : HasSum (fun n : ℕ => (-x^2)^n) (1/(1+x^2)) := by
  rw [← sub_neg_eq_add]
  exact theorem_P179L055 (by rw [abs_neg,abs_of_nonneg (sq_nonneg _)]; nlinarith [abs_lt.mp h])
abbrev NegativeSquareSeries := @theorem_P180L046

theorem theorem_P180L055 : HasDerivAt arctan (1/(1+x^2)) x ∧ arctan 0 = 0 :=
  ⟨by simpa using hasDerivAt_arctan x,arctan_zero⟩
abbrev ArctangentDerivative := @theorem_P180L055

theorem theorem_P180L068 (h : |x| < 1) :
    HasSum (fun n : ℕ => (-1)^n*x^(2*n+1)/((2*n+1:ℕ):ℝ)) (arctan x) :=
  Real.hasSum_arctan (by rwa [Real.norm_eq_abs])
abbrev ArctangentSeries := @theorem_P180L068

theorem theorem_P180L080 : Tendsto (fun k => ∑ i ∈ Finset.range k, (-1:ℝ)^i/(2*i+1)) atTop (𝓝 (π/4)) :=
  Real.tendsto_sum_pi_div_four
abbrev LeibnizSeries := @theorem_P180L080

theorem theorem_P181L019 : HasSum (fun n : ℕ => (1:ℝ)/n^2) (π^2/6) := hasSum_zeta_two
abbrev BaselSum := @theorem_P181L019

theorem theorem_P181L040 (n : ℕ) : (1+x)^n = ∑ i ∈ Finset.range (n+1), x^i*(n.choose i:ℝ) := by
  rw [add_comm]; simp [add_pow]
abbrev FiniteBinomial := @theorem_P181L040

theorem theorem_P181L051 (r : ℝ) (h : |x| < 1) :
    HasSum (fun n => Ring.choose r n*x^n) ((1+x)^r) :=
  scalarSum (F := fun y => (1+y)^r) Real.one_add_rpow_hasFPowerSeriesOnBall_zero h
abbrev NewtonBinomial := @theorem_P181L051

theorem theorem_P181L063 (h : |x| < 1) : HasSum (fun n => Ring.choose (1/2:ℝ) n*x^n) (√(1+x)) := by
  rw [sqrt_eq_rpow]; exact theorem_P181L051 _ h
abbrev RootExpansion := @theorem_P181L063

theorem theorem_P182L044 (x : ℝ) :
    HasSum (fun n : ℕ => (-1)^n*x^(2*n+1)/(Nat.factorial (2*n+1):ℝ)) (sin x) :=
  Real.hasSum_sin x
abbrev SineExpansion := @theorem_P182L044

theorem theorem_P182L056 (h : x ≠ 0) : HasSum (fun n : ℕ => (-1)^n*x^(2*n)/(Nat.factorial (2*n+1):ℝ)) (sin x/x) := by
  refine ((theorem_P182L044 x).div_const x).congr_fun ?_
  intro n; rw [pow_succ]; field_simp
abbrev DividedSine := @theorem_P182L056

theorem theorem_P182L096 (x : ℝ) : Tendsto (fun n : ℕ => π*x*∏ j ∈ Finset.range n, (1-x^2/((j:ℝ)+1)^2))
    atTop (𝓝 (sin (π*x))) := Real.tendsto_euler_sin_prod x
abbrev EulerProduct := @theorem_P182L096

theorem theorem_P183L045 : HasSum (fun n : ℕ => (-1:ℝ)/n^2/π^2) (-1/6) := by
  convert! (theorem_P181L019.neg.div_const (π^2)) using 1
  · ext; ring
  · have := pi_pos; field_simp
abbrev QuadraticCoefficient := @theorem_P183L045

end Abbott.UnderstandingAnalysis.Chapter06
