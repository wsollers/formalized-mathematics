import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Tactic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter01
open Complex Filter
open scoped ComplexConjugate Topology Asymptotics

abbrev p007_l07 (f : ℂ → ℂ) := DifferentiableAt ℝ f
abbrev RealDifferentiability := p007_l07

abbrev p007_l08 (f : ℂ → ℂ) := DifferentiableAt ℂ f
abbrev ComplexDifferentiability := p007_l08

theorem p008_l06 : ¬ ∀ f : Polynomial ℂ, ∃ z, f.IsRoot z := by
  intro h
  obtain ⟨z,hz⟩ := h 1
  simpa [Polynomial.IsRoot] using hz
abbrev ConstantPolynomialObstruction := p008_l06

abbrev p008_l11 := ℕ+
abbrev PositiveIntegers := p008_l11

theorem p008_l13 : (¬ ∃ n : ℕ, n + 2 = 1) ∧ ∃ n : ℤ, n + 2 = 1 :=
  ⟨by omega, -1, by norm_num⟩
abbrev IntegerStep := p008_l13

theorem p008_l15 : (¬ ∃ n : ℤ, 2 * n = 1) ∧ ∃ q : ℚ, 2 * q = 1 :=
  ⟨by omega, 1 / 2, by norm_num⟩
abbrev RationalStep := p008_l15

theorem p008_l16 : (¬ ∃ q : ℚ, q ^ 2 = 2) ∧ ∃ x : ℝ, x ^ 2 = 2 := by
  refine ⟨?_, Real.sqrt 2, Real.sq_sqrt (by norm_num)⟩
  rintro ⟨q,hq⟩
  apply irrational_sqrt_two
  refine ⟨|q|, ?_⟩
  rw [Rat.cast_abs, ← Real.sqrt_sq_eq_abs, show (q : ℝ)^2 = 2 by exact_mod_cast hq]
abbrev RealStep := p008_l16

theorem p008_l17 {a b : ℝ} {f : ℝ → ℝ} (h : a ≤ b) (k : ContinuousOn f (Set.Icc a b)) :
    Set.Icc (f a) (f b) ⊆ f '' Set.Icc a b ∧ Set.Icc (f b) (f a) ⊆ f '' Set.Icc a b :=
  ⟨intermediate_value_Icc h k, intermediate_value_Icc' h k⟩
abbrev RealIntermediateValues := @p008_l17

theorem p008_l17_bw {s : Set ℝ} {x : ℕ → ℝ} (h : Bornology.IsBounded s) (hx : ∀ n, x n ∈ s) :
    ∃ a ∈ closure s, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a) :=
  tendsto_subseq_of_bounded h hx
abbrev RealBolzanoWeierstrass := @p008_l17_bw

theorem p008_l18 : (¬ ∃ x : ℝ, x ^ 2 + 1 = 0) ∧ ∃ z : ℂ, z ^ 2 + 1 = 0 :=
  ⟨by rintro ⟨x, h⟩; nlinarith [sq_nonneg x], I, by rw [I_sq, neg_add_cancel]⟩
abbrev ComplexStep := p008_l18

abbrev p009_l05 := Complex.equivRealProd
abbrev PlaneCoordinates := p009_l05

theorem p009_l07 (a b c d : ℝ) :
    (⟨a,b⟩ : ℂ) + ⟨c,d⟩ = ⟨a+c,b+d⟩ ∧
    (⟨a,b⟩ : ℂ) * ⟨c,d⟩ = ⟨a*c-b*d,b*c+d*a⟩ := by
  constructor
  · rfl
  · apply Complex.ext <;> simp [mul_re, mul_im] <;> ring
abbrev PlaneOperations := p009_l07

theorem exercise_1_1_1 (z w v : ℂ) :
    (0 : ℂ) = ⟨0,0⟩ ∧ (1 : ℂ) = ⟨1,0⟩ ∧
    z + w = w + z ∧ z + w + v = z + (w + v) ∧ z + 0 = z ∧ -z + z = 0 ∧
    z * w = w * z ∧ z * w * v = z * (w * v) ∧ z * 1 = z ∧
    (z ≠ 0 → w ≠ 0 → z * w ≠ 0) ∧ (z ≠ 0 → z * z⁻¹ = 1) ∧
    z * (w + v) = z * w + z * v ∧
    z⁻¹ = ⟨z.re / (z.re^2 + z.im^2), -z.im / (z.re^2 + z.im^2)⟩ := by
  refine ⟨rfl, rfl, add_comm _ _, add_assoc _ _ _, add_zero _, neg_add_cancel _,
    mul_comm _ _, mul_assoc _ _ _, mul_one _, mul_ne_zero, mul_inv_cancel₀, mul_add _ _ _, ?_⟩
  apply Complex.ext <;> simp [inv_re, inv_im, normSq_apply, sq]
abbrev FieldLawsAndInverse := exercise_1_1_1

theorem p009_l25 (x : ℝ) : (x : ℂ) = ⟨x,0⟩ ∧ I = ⟨0,1⟩ ∧ I ^ 2 = -1 :=
  ⟨rfl, rfl, I_sq⟩
abbrev RealAxisAndImaginaryUnit := p009_l25

theorem p009_l31 (z : ℂ) : (z.re : ℂ) + I * z.im = z := by
  rw [mul_comm, re_add_im]
abbrev CartesianExpansion := p009_l31

theorem p009_l39 (z : ℂ) : z ^ 2 + 1 = 0 ↔ z = I ∨ z = -I := by
  rw [show z ^ 2 + 1 = (z - I) * (z + I) by linear_combination I_sq,
    mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
abbrev MinusOneRoots := p009_l39

theorem p009_l40 {f : Polynomial ℂ} (hf : 0 < f.degree) : ∃ z, f.IsRoot z :=
  Complex.exists_root hf
abbrev NonconstantPolynomialRoot := @p009_l40

theorem p009_l41 (z : ℂ) : conj z = (z.re : ℂ) - I * z.im := by
  apply Complex.ext <;> simp
abbrev ConjugateExpansion := p009_l41

theorem p009_l45 (z : ℂ) :
    (z + conj z) / 2 = (z.re : ℂ) ∧ (z - conj z) / (2 * I) = (z.im : ℂ) :=
  ⟨(re_eq_add_conj z).symm, (im_eq_sub_conj z).symm⟩
abbrev ExtractBothParts := p009_l45

theorem p009_l52 {X : Type*} (F : ℂ → ℂ → X) (z : ℂ) :
    F z.re z.im = F ((z + conj z)/2) ((z - conj z)/(2*I)) ∧
    F z (conj z) = F (z.re + I * z.im) (z.re - I * z.im) := by
  rw [(p009_l45 z).1, (p009_l45 z).2, p009_l31, ← p009_l41]
  exact ⟨rfl, rfl⟩
abbrev SubstituteCoordinates := @p009_l52

theorem p009_l55 (z : ℂ) :
    (z.re : ℂ)^3 + (z.im : ℂ)^3 + 3 * I * z.re * z.im =
      ((z + conj z)/2)^3 + ((z - conj z)/(2*I))^3 +
        3 * I * ((z + conj z)/2) * ((z - conj z)/(2*I)) :=
  (p009_l52 (fun x y => x^3 + y^3 + 3 * I * x * y) z).1
abbrev CubicInConjugates := p009_l55

theorem p010_l04 (z : ℂ) :
    z^2 - I * (conj z)^2 + z * conj z =
      (z.re + I * z.im)^2 - I * (z.re - I * z.im)^2 +
        (z.re + I * z.im) * (z.re - I * z.im) :=
  (p009_l52 (fun x y => x^2 - I * y^2 + x*y) z).2
abbrev QuadraticInCoordinates := p010_l04

theorem p010_l10 (z : ℂ) :
    dist z 0 = ‖z‖ ∧ ‖z‖ = Real.sqrt (z.re^2 + z.im^2) := by
  simp [norm_def, normSq_apply, sq]
abbrev EuclideanModulus := p010_l10

theorem p010_l19 (z : ℂ) : (↑‖z‖ : ℂ)^2 = z * conj z ∧
    0 ≤ ‖z‖ ∧ (‖z‖ = 0 ↔ z = 0) := by
  refine ⟨?_, norm_nonneg _, norm_eq_zero⟩
  rw [mul_conj, normSq_eq_norm_sq, ofReal_pow]
abbrev SquaredModulus := p010_l19

theorem proposition_1_1_1_i (z w : ℂ) : |(z * conj w).re| ≤ ‖z‖ * ‖w‖ := by
  simpa only [norm_mul, norm_conj] using abs_re_le_norm (z * conj w)
abbrev PlaneCauchySchwarz := proposition_1_1_1_i

theorem p010_l24 (z w : ℂ) : (z * conj w).re = z.re * w.re + z.im * w.im := by
  simp [mul_re]
abbrev PlaneDotProduct := p010_l24

theorem proposition_1_1_1_ii (z w : ℂ) : ‖z + w‖ ≤ ‖z‖ + ‖w‖ := norm_add_le _ _
abbrev PlaneTriangle := proposition_1_1_1_ii

theorem p010_l28 (z w : ℂ) :
    ‖z * conj w - conj z * w‖ ^ 2 =
      (2 * ‖z‖ * ‖w‖)^2 - (2 * (z * conj w).re)^2 := by
  rw [mul_pow, mul_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  simp [normSq_apply, mul_re, mul_im]
  <;> ring
abbrev SchwarzRemainder := p010_l28

theorem p010_l36 (z w : ℂ) :
    ‖z + w‖ ^ 2 = ‖z‖^2 + ‖w‖^2 + 2 * (z * conj w).re := by
  simp [← normSq_eq_norm_sq, normSq_apply, mul_re]
  <;> ring
abbrev ModulusOfSumSquared := p010_l36

theorem exercise_1_1_2 (z w : ℂ) :
    4 * z * conj w = (↑‖z+w‖ : ℂ)^2 - (↑‖z-w‖ : ℂ)^2 +
      I * ((↑‖z+I*w‖ : ℂ)^2 - (↑‖z-I*w‖ : ℂ)^2) := by
  simp only [(p010_l19 _).1, map_add, map_sub, map_mul, conj_I]
  linear_combination (2 * z * conj w - 2 * conj z * w) * I_sq
abbrev PolarizeComplexProduct := exercise_1_1_2

theorem p011_l03 (z w : ℂ) : dist z w = ‖z - w‖ := dist_eq_norm _ _
abbrev DistanceByDifference := p011_l03

theorem p011_l05 {u : ℕ → ℂ} (h : CauchySeq u) : ∃ a, Tendsto u atTop (𝓝 a) :=
  cauchySeq_tendsto_of_complete h
abbrev PlaneCompleteness := @p011_l05

section Limits
variable {u v : ℕ → ℂ} {a b : ℂ}

theorem proposition_1_1_2_i (h : Tendsto u atTop (𝓝 a)) (k : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => u n + v n) atTop (𝓝 (a + b)) := h.add k
abbrev LimitSum := @proposition_1_1_2_i

theorem proposition_1_1_2_ii (h : Tendsto u atTop (𝓝 a)) (k : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => u n * v n) atTop (𝓝 (a * b)) := h.mul k
abbrev LimitProduct := @proposition_1_1_2_ii

theorem proposition_1_1_2_iii (h : Tendsto u atTop (𝓝 a)) (ha : a ≠ 0) :
    Tendsto (fun n => 1 / u n) atTop (𝓝 (1 / a)) := tendsto_const_nhds.div h ha
abbrev LimitReciprocal := @proposition_1_1_2_iii

theorem proposition_1_1_2_iv (h : Tendsto u atTop (𝓝 a)) :
    Tendsto (fun n => conj (u n)) atTop (𝓝 (conj a)) :=
  (Complex.continuous_conj.tendsto a).comp h
abbrev LimitConjugate := @proposition_1_1_2_iv

theorem exercise_1_1_3 (h : Tendsto u atTop (𝓝 a)) (k : Tendsto v atTop (𝓝 b)) :
    Tendsto (fun n => u n + v n) atTop (𝓝 (a + b)) ∧
    Tendsto (fun n => u n * v n) atTop (𝓝 (a * b)) ∧
    (a ≠ 0 → Tendsto (fun n => 1 / u n) atTop (𝓝 (1 / a))) ∧
    Tendsto (fun n => conj (u n)) atTop (𝓝 (conj a)) ∧
    (a ≠ 0 → Tendsto (fun n => v n / u n) atTop (𝓝 (b / a))) :=
  ⟨proposition_1_1_2_i h k, proposition_1_1_2_ii h k, proposition_1_1_2_iii h,
    proposition_1_1_2_iv h, k.div h⟩
abbrev ArithmeticOfLimits := @exercise_1_1_3
end Limits

abbrev p011_l44 (p : ℂ) (r : ℝ) := Metric.ball p r
abbrev Disc := p011_l44

abbrev p011_l53 := Disc 0 1
abbrev UnitDisc := p011_l53

def p011_l63 : Set ℂ := {z | 0 < z.im}
abbrev UpperPlane := p011_l63

def definition_1_1_3 (U : Set ℂ) := IsOpen U ∧ IsConnected U
abbrev PlaneDomain := definition_1_1_3

theorem p008_l34 {f : ℂ → ℂ} {U : Set ℂ} (h : IsOpen U) (d : DifferentiableOn ℂ f U) :
    DifferentiableOn ℂ (deriv f) U := d.deriv h
abbrev HolomorphicDerivative := @p008_l34

theorem p008_l34_linear {f : ℂ → ℂ} {z c : ℂ} (h : HasDerivAt f c z) :
    (fun w => f w - f z - (w-z)*c) =o[𝓝 z] (fun w => w-z) :=
  h.isLittleO
abbrev LinearApproximation := @p008_l34_linear

theorem p008_l35 {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ} (h : PlaneDomain U)
    (d : DifferentiableOn ℂ f U) (hz : z ∈ U)
    (flat : ∀ n : ℕ, 0 < n → iteratedDeriv n f z = 0) :
    Set.EqOn f (fun _ => f z) U := by
  apply (d.analyticOnNhd h.1).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const h.2.isPreconnected hz
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp h.1 z hz
  filter_upwards [Metric.ball_mem_nhds z hr] with w hw
  rw [← Complex.taylorSeries_eq_on_ball' hw (d.mono sub), tsum_eq_single 0]
  · simp
  · intro n hn
    rw [flat n (Nat.pos_of_ne_zero hn), mul_zero, zero_mul]
abbrev FlatHolomorphicFunction := @p008_l35

end Lebl.GuideToCultivatingComplexAnalysis.Chapter01
