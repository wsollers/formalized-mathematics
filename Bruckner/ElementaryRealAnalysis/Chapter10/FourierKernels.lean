import Bruckner.ElementaryRealAnalysis.Chapter10.Fourier
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Set.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! §10.8. Dirichlet and Fejér kernels, in the book's half-mass convention.
The finite sums determine the values at every multiple of `2π`. The bound on
printed page 635 needs `π²/2` in place of `π`; see `p657_l24_counterexample`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Real Set Chapter08
open scoped Topology

private theorem dirichletSucc (n : ℕ) (t : ℝ) :
    DirichletKernel (n + 1) t = DirichletKernel n t + cos (((n : ℝ) + 1) * t) := by
  simp only [DirichletKernel, p659_l09, Finset.sum_range_succ, add_assoc]

theorem exercise_10_8_6_a (n : ℕ) :
    Continuous (DirichletKernel n) ∧ Function.Periodic (DirichletKernel n) (2 * π) := by
  constructor
  · unfold DirichletKernel p659_l09
    exact continuous_const.add (continuous_finsetSum
      (f := fun (k : ℕ) (t : ℝ) => cos (((k : ℝ) + 1) * t)) (Finset.range n) fun k _ =>
      Real.continuous_cos.comp (continuous_const.mul continuous_id))
  · intro t
    unfold DirichletKernel p659_l09
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, ← Nat.cast_succ, cos_add_nat_mul_two_pi]

abbrev DirichletKernelContinuousAndPeriodic := exercise_10_8_6_a

theorem exercise_10_8_6_b (n : ℕ) : Function.Even (DirichletKernel n) := by
  intro t
  simp only [DirichletKernel, p659_l09, mul_neg, cos_neg]

abbrev DirichletKernelEven := exercise_10_8_6_b

private theorem dirichletIntegral (n : ℕ) (a : ℝ) (ha : ∀ k : ℕ, sin (k * a) = 0) :
    (∫ t in a..π, DirichletKernel n t) = (π - a) / 2 := by
  induction n with
  | zero =>
    simp [DirichletKernel, p659_l09, intervalIntegral.integral_const, smul_eq_mul] <;> ring
  | succ n ih =>
    have hc : Continuous (fun t : ℝ => cos (((n : ℝ) + 1) * t)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [show DirichletKernel (n + 1) = fun t =>
      DirichletKernel n t + cos (((n : ℝ) + 1) * t) from funext (dirichletSucc n)]
    rw [intervalIntegral.integral_add ((exercise_10_8_6_a n).1.intervalIntegrable a π)
      (hc.intervalIntegrable a π), ih, intervalIntegral.integral_comp_mul_left cos hn,
      integral_cos, ← Nat.cast_succ, sin_nat_mul_pi, ha, sub_self, smul_zero, add_zero]

private theorem kernelMassPair (g : ℝ → ℝ) (hc : Continuous g)
    (hint : ∀ a : ℝ, (∀ k : ℕ, sin (k * a) = 0) → (∫ t in a..π, g t) = (π - a) / 2) :
    (1 / π) * (∫ t in -π..π, g t) = 1 ∧ (2 / π) * (∫ t in (0 : ℝ)..π, g t) = 1 ∧
      HasRiemannIntegral g (-π) π π ∧ HasRiemannIntegral g 0 π (π / 2) := by
  have hfull : (∫ t in -π..π, g t) = π := by
    rw [hint (-π) (fun k => by rw [mul_neg, sin_neg, sin_nat_mul_pi, neg_zero])]
    ring
  have hhalf : (∫ t in (0 : ℝ)..π, g t) = π / 2 := by
    rw [hint 0 (fun k => by simp), sub_zero]
  refine ⟨?_, ?_, (riemannIntegral_iff (p533_l42 (neg_lt_self pi_pos) hc.continuousOn)).mpr
    hfull.symm, (riemannIntegral_iff (p533_l42 pi_pos hc.continuousOn)).mpr hhalf.symm⟩
  · rw [hfull]
    field_simp [pi_ne_zero] <;> ring
  · rw [hhalf]
    field_simp [pi_ne_zero] <;> ring

theorem exercise_10_8_6_c (n : ℕ) :
    (1 / π) * (∫ t in -π..π, DirichletKernel n t) = 1 ∧
    (2 / π) * (∫ t in (0 : ℝ)..π, DirichletKernel n t) = 1 ∧
    HasRiemannIntegral (DirichletKernel n) (-π) π π ∧
    HasRiemannIntegral (DirichletKernel n) 0 π (π / 2) :=
  kernelMassPair _ (exercise_10_8_6_a n).1 (dirichletIntegral n)

abbrev DirichletKernelNormalizedIntegrals := exercise_10_8_6_c

theorem exercise_10_8_6_e (n : ℕ) : DirichletKernel n 0 = (n : ℝ) + 1 / 2 := by
  simp [DirichletKernel, p659_l09, add_comm]

abbrev DirichletKernelAtZero := exercise_10_8_6_e

private theorem dirichletSine (n : ℕ) (t : ℝ) :
    2 * sin (t / 2) * DirichletKernel n t = sin (((n : ℝ) + 1 / 2) * t) := by
  induction n with
  | zero =>
    rw [show DirichletKernel 0 t = 1 / 2 by simp [DirichletKernel, p659_l09],
      Nat.cast_zero, zero_add, show (1 : ℝ) / 2 * t = t / 2 by ring]
    ring
  | succ n ih =>
    rw [dirichletSucc, Nat.cast_succ, mul_add, ih,
      show ((n : ℝ) + 1 / 2) * t = ((n : ℝ) + 1) * t - t / 2 by ring,
      show ((n : ℝ) + 1 + 1 / 2) * t = ((n : ℝ) + 1) * t + t / 2 by ring,
      sin_sub, sin_add]
    ring

theorem exercise_10_8_6_d (n : ℕ) (t : ℝ) :
    DirichletKernel n t = if sin (t / 2) = 0 then (n : ℝ) + 1 / 2
      else sin (((n : ℝ) + 1 / 2) * t) / (2 * sin (t / 2)) := by
  split_ifs with h
  · obtain ⟨z, hz⟩ := sin_eq_zero_iff.mp h
    rw [show t = (z : ℝ) * (2 * π) by linarith,
      (exercise_10_8_6_a n).2.int_mul_eq, exercise_10_8_6_e]
  · exact (eq_div_iff (mul_ne_zero two_ne_zero h)).mpr
      ((mul_comm _ _).trans (dirichletSine n t))

abbrev DirichletKernelSineQuotient := exercise_10_8_6_d

theorem exercise_10_8_6_f (n : ℕ) (t : ℝ) : |DirichletKernel n t| ≤ (n : ℝ) + 1 / 2 := by
  induction n with
  | zero => norm_num [DirichletKernel, p659_l09]
  | succ n ih =>
    rw [dirichletSucc, Nat.cast_succ]
    exact (abs_add_le _ _).trans ((add_le_add ih (abs_cos_le_one _)).trans_eq (by ring))

abbrev DirichletKernelGlobalBound := exercise_10_8_6_f

private theorem kernelHalfSine {t : ℝ} (ht : 0 < t) (hp : t ≤ π) :
    t / π ≤ sin (t / 2) := by
  calc
    _ = 2 / π * (t / 2) := by ring
    _ ≤ _ := mul_le_sin (by linarith) (by linarith)

private theorem evenKernelAbs {g : ℝ → ℝ} (hg : Function.Even g) (t : ℝ) : g |t| = g t := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, hg t]

theorem exercise_10_8_6_g (n : ℕ) {t : ℝ} (ht : 0 < |t|) (hp : |t| < π) :
    |DirichletKernel n t| ≤ π / (2 * |t|) := by
  have h := kernelHalfSine ht hp.le
  have hs := (div_pos ht pi_pos).trans_le h
  rw [← evenKernelAbs (exercise_10_8_6_b n) t, exercise_10_8_6_d, if_neg hs.ne',
    abs_div, abs_of_pos (mul_pos two_pos hs)]
  calc
    _ ≤ 1 / (2 * (|t| / π)) :=
      div_le_div₀ zero_le_one (abs_sin_le_one _) (by positivity) (by linarith)
    _ = π / (2 * |t|) := by field_simp [pi_ne_zero] <;> ring

abbrev DirichletKernelAwayFromZero := @exercise_10_8_6_g

/- The sine-square differences telescope over j = 0, ..., n. No cancellation
of the half-angle sine is needed until after summation. -/
private theorem dirichletSquareStep (j : ℕ) (t : ℝ) :
    2 * sin (t / 2) ^ 2 * DirichletKernel j t =
      sin (((j + 1 : ℕ) : ℝ) * t / 2) ^ 2 - sin ((j : ℝ) * t / 2) ^ 2 := by
  have h := two_mul_sin_mul_sin (((j : ℝ) + 1 / 2) * t) (t / 2)
  rw [show ((j : ℝ) + 1 / 2) * t - t / 2 = 2 * ((j : ℝ) * t / 2) by ring,
      show ((j : ℝ) + 1 / 2) * t + t / 2 = 2 * (((j : ℝ) + 1) * t / 2) by ring] at h
  rw [Nat.cast_succ, show 2 * sin (t / 2) ^ 2 * DirichletKernel j t =
      (2 * sin (t / 2) * DirichletKernel j t) * sin (t / 2) by ring,
    dirichletSine, sin_sq_eq_half_sub, sin_sq_eq_half_sub]
  linarith only [h]

private theorem dirichletSumIdentity (n : ℕ) (t : ℝ) :
    2 * sin (t / 2) ^ 2 * (∑ j ∈ Finset.range (n + 1), DirichletKernel j t) =
      sin (((n : ℝ) + 1) * t / 2) ^ 2 := by
  rw [Finset.mul_sum]
  simp_rw [dirichletSquareStep]
  rw [Finset.sum_range_sub (fun j : ℕ => sin ((j : ℝ) * t / 2) ^ 2)]
  simp

private theorem dirichletPeakSum (m : ℕ) :
    (∑ j ∈ Finset.range m, ((j : ℝ) + 1 / 2)) = (m : ℝ) ^ 2 / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private theorem fejerSum (n : ℕ) (t : ℝ) :
    FejerKernel n t = (∑ j ∈ Finset.range (n + 1), DirichletKernel j t) / ((n : ℝ) + 1) :=
  rfl

theorem p656_l40 (n : ℕ) (t : ℝ) :
    FejerKernel n t = if sin (t / 2) = 0 then ((n : ℝ) + 1) / 2
      else 1 / (2 * ((n : ℝ) + 1)) * (sin (((n : ℝ) + 1) * t / 2) / sin (t / 2)) ^ 2 := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  rw [fejerSum]
  split_ifs with h
  · simp_rw [exercise_10_8_6_d, if_pos h]
    rw [dirichletPeakSum, Nat.cast_succ]
    field_simp <;> ring
  · rw [div_pow, ← dirichletSumIdentity]
    field_simp <;> ring

abbrev FejerKernelSineSquareQuotient := p656_l40

theorem fejerContinuous (n : ℕ) : Continuous (FejerKernel n) := by
  change Continuous (fun t => (∑ j ∈ Finset.range (n + 1), DirichletKernel j t) /
    ((n : ℝ) + 1))
  exact (continuous_finsetSum (f := DirichletKernel) (Finset.range (n + 1))
    fun j _ => (exercise_10_8_6_a j).1).div_const _

theorem fejerNonneg (n : ℕ) (t : ℝ) : 0 ≤ FejerKernel n t := by
  rw [p656_l40]
  split <;> positivity

theorem p657_l13 (n : ℕ) : (∀ t, 0 ≤ FejerKernel n t) ∧ Continuous (FejerKernel n) :=
  ⟨fejerNonneg n, fejerContinuous n⟩

abbrev FejerKernelNonnegativeAndContinuous := p657_l13

private theorem fejerEven (n : ℕ) : Function.Even (FejerKernel n) := by
  intro t
  have he (j : ℕ) : DirichletKernel j (-t) = DirichletKernel j t := exercise_10_8_6_b j t
  simp only [fejerSum, he]

private theorem fejerIntegral (n : ℕ) (a : ℝ) (ha : ∀ k : ℕ, sin (k * a) = 0) :
    (∫ t in a..π, FejerKernel n t) = (π - a) / 2 := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have h (j : ℕ) := dirichletIntegral j a ha
  simp_rw [fejerSum]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finsetSum
    (s := Finset.range (n + 1)) (f := DirichletKernel)
    (fun j _ => (exercise_10_8_6_a j).1.intervalIntegrable a π)]
  simp only [h, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp <;> ring

theorem fejerMass (n : ℕ) : (∫ t in (0 : ℝ)..π, FejerKernel n t) = π / 2 := by
  rw [fejerIntegral n 0 (fun k => by simp), sub_zero]

theorem p657_l14 (n : ℕ) :
    (1 / π) * (∫ t in -π..π, FejerKernel n t) = 1 ∧
    (2 / π) * (∫ t in (0 : ℝ)..π, FejerKernel n t) = 1 ∧
    HasRiemannIntegral (FejerKernel n) (-π) π π ∧ HasRiemannIntegral (FejerKernel n) 0 π (π / 2) :=
  kernelMassPair _ (fejerContinuous n) (fejerIntegral n)

abbrev FejerKernelNormalizedIntegrals := p657_l14

theorem p657_l24_counterexample :
    0 < |5 * π / 6| ∧ |5 * π / 6| < π ∧
      π / (((0 : ℝ) + 1) * (5 * π / 6) ^ 2) < FejerKernel 0 (5 * π / 6) := by
  have ht : 0 < 5 * π / 6 := by positivity
  rw [abs_of_pos ht]
  refine ⟨ht, by linarith [pi_pos], ?_⟩
  have h0 : FejerKernel 0 (5 * π / 6) = 1 / 2 := by
    simp [fejerSum, DirichletKernel, p659_l09]
  rw [h0, zero_add, one_mul, div_lt_iff₀ (by positivity)]
  nlinarith [pi_pos, mul_pos pi_pos (sub_pos.mpr pi_gt_three)]

abbrev PrintedFejerBoundFailsAtFivePiOverSix := p657_l24_counterexample

theorem fejerBound (n : ℕ) {t : ℝ} (ht : 0 < t) (hp : t ≤ π) :
    FejerKernel n t ≤ π ^ 2 / (2 * ((n : ℝ) + 1) * t ^ 2) := by
  have h := kernelHalfSine ht hp
  have hs := (div_pos ht pi_pos).trans_le h
  rw [p656_l40, if_neg hs.ne', div_pow]
  calc
    _ ≤ 1 / (2 * ((n : ℝ) + 1)) * (1 / (t / π) ^ 2) :=
      mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_one (sin_sq_le_one _) (by positivity)
        (pow_le_pow_left₀ (by positivity) h 2)) (by positivity)
    _ = _ := by field_simp [pi_ne_zero] <;> ring

theorem p657_l24_corrected (n : ℕ) {t : ℝ} (ht : 0 < |t|) (hp : |t| ≤ π) :
    0 ≤ FejerKernel n t ∧ FejerKernel n t ≤ π ^ 2 / (2 * ((n : ℝ) + 1) * t ^ 2) := by
  have h := fejerBound n ht hp
  rw [evenKernelAbs (fejerEven n), sq_abs] at h
  exact ⟨fejerNonneg n t, h⟩

abbrev CorrectedTwoSidedFejerKernelEstimate := @p657_l24_corrected

private theorem kernelRemoval {g q : ℝ → ℝ} {L : ℝ} (hc : Continuous g)
    (h : ∀ t, g t = if sin (t / 2) = 0 then L else q t)
    {a : ℝ} (ha : sin (a / 2) = 0) : Tendsto q (𝓝[≠] a) (𝓝 L) := by
  have hg : g a = L := by rw [h, if_pos ha]
  refine ((hc.tendsto' a L hg).mono_left nhdsWithin_le_nhds).congr' ?_
  have hi : Ioo (a - π) (a + π) ∈ 𝓝 a := Ioo_mem_nhds (by linarith [pi_pos]) (by linarith [pi_pos])
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hi] with t ht hI
  have ht' : sin (t / 2) ≠ 0 := by
    intro hz
    have hd : sin (t / 2 - a / 2) = 0 := by rw [sin_sub, hz, ha]; ring
    have he := (sin_eq_zero_iff_of_lt_of_lt (x := t / 2 - a / 2)
      (by linarith [hI.1, pi_pos]) (by linarith [hI.2, pi_pos])).mp hd
    exact (show t ≠ a from ht) (by linarith)
  rw [h, if_neg ht']

theorem dirichletRemovable (n : ℕ) {a : ℝ} (ha : sin (a / 2) = 0) :
    Tendsto (fun t => sin (((n : ℝ) + 1 / 2) * t) / (2 * sin (t / 2)))
      (𝓝[≠] a) (𝓝 ((n : ℝ) + 1 / 2)) :=
  kernelRemoval (exercise_10_8_6_a n).1 (exercise_10_8_6_d n) ha

theorem fejerRemovable (n : ℕ) {a : ℝ} (ha : sin (a / 2) = 0) :
    Tendsto (fun t => 1 / (2 * ((n : ℝ) + 1)) *
      (sin (((n : ℝ) + 1) * t / 2) / sin (t / 2)) ^ 2)
      (𝓝[≠] a) (𝓝 (((n : ℝ) + 1) / 2)) :=
  kernelRemoval (fejerContinuous n) (p656_l40 n) ha

private theorem kernelGraph {g q : ℝ → ℝ} {L : ℝ}
    (h : ∀ t, g t = if sin (t / 2) = 0 then L else q t) :
    (Icc (-π) π).graphOn g = (Icc (-π) π).graphOn (fun t => if t = 0 then L else q t) := by
  apply graphOn_inj.mpr
  intro t ht
  have hz : sin (t / 2) = 0 ↔ t = 0 := by
    rw [sin_eq_zero_iff_of_lt_of_lt (x := t / 2)
      (by linarith [ht.1, pi_pos]) (by linarith [ht.2, pi_pos])]
    simp [div_eq_zero_iff]
  simp only [h t, hz]

private theorem fejerAtMostPeak (n : ℕ) (t : ℝ) : FejerKernel n t ≤ ((n : ℝ) + 1) / 2 := by
  have hn : 0 < (n : ℝ) + 1 := by positivity
  rw [fejerSum]
  calc
    _ ≤ (∑ j ∈ Finset.range (n + 1), ((j : ℝ) + 1 / 2)) / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ =>
        (le_abs_self _).trans (exercise_10_8_6_f j t)) hn.le
    _ = _ := by rw [dirichletPeakSum, Nat.cast_succ]; field_simp <;> ring

theorem figure_10_1 (n : ℕ) (hn : n ∈ Icc 1 5) :
    (Icc (-π) π).graphOn (FejerKernel n) =
      (Icc (-π) π).graphOn (fun t => if t = 0 then ((n : ℝ) + 1) / 2
        else 1 / (2 * ((n : ℝ) + 1)) * (sin (((n : ℝ) + 1) * t / 2) / sin (t / 2)) ^ 2) ∧
    Function.Even (FejerKernel n) ∧ FejerKernel n 0 ∈ Icc 1 3 ∧
    ∀ t ∈ Icc (-π) π, FejerKernel n t ∈ Icc 0 (FejerKernel n 0) := by
  have h0 : FejerKernel n 0 = ((n : ℝ) + 1) / 2 := by simp [p656_l40]
  refine ⟨kernelGraph (p656_l40 n), fejerEven n, ?_, fun t _ => ⟨fejerNonneg n t, ?_⟩⟩
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1
    have h5 : (n : ℝ) ≤ 5 := by exact_mod_cast hn.2
    rw [h0]
    constructor <;> linarith
  · rw [h0]
    exact fejerAtMostPeak n t

abbrev FiveSymmetricNonnegativeFejerGraphs := figure_10_1

theorem figure_10_2 (n : ℕ) (hn : n ∈ ({1, 3, 7} : Set ℕ)) :
    (Icc (-π) π).graphOn (DirichletKernel n) =
      (Icc (-π) π).graphOn (fun t => if t = 0 then (n : ℝ) + 1 / 2
        else sin (((n : ℝ) + 1 / 2) * t) / (2 * sin (t / 2))) ∧
    Function.Even (DirichletKernel n) ∧ DirichletKernel n π = -(1 / 2) ∧
    ∀ t ∈ Icc (-π) π, |DirichletKernel n t| ≤ DirichletKernel n 0 := by
  refine ⟨kernelGraph (exercise_10_8_6_d n), exercise_10_8_6_b n, ?_, fun t _ => ?_⟩
  · rw [exercise_10_8_6_d, sin_pi_div_two, if_neg one_ne_zero, add_mul,
      show (1 : ℝ) / 2 * π = π / 2 by ring, sin_add_pi_div_two, cos_nat_mul_pi]
    simp only [mem_insert_iff, mem_singleton_iff] at hn
    rcases hn with rfl | rfl | rfl <;> norm_num
  · rw [exercise_10_8_6_e]
    exact exercise_10_8_6_f n t

abbrev ThreeSignChangingDirichletGraphs := figure_10_2

end Bruckner.ElementaryRealAnalysis.Chapter10
