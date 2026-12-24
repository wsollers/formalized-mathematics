import Tao.Analysis2.Chapter04.UniformPowerSeries
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Theorem 4.1.6(d) (PDF 80–81). Majorize derivatives by comparing with a
slightly larger radius, then apply Theorem 3.7.1 to finite partial sums. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter01 Chapter02 Chapter03 Filter Topology Set Tao.Analysis1.Chapter07
  Tao.Analysis1.Chapter10 Tao.Analysis1.Chapter11
open scoped ENNReal

variable {a x r s : ℝ} {c : ℕ → ℝ}

def derivativeCoefficients (c : ℕ → ℝ) (n : ℕ) := ((n+1:ℕ):ℝ) * c (n+1)

theorem derivativePowerBound (hr : 0 ≤ r) (hs : r < s) (n : ℕ) :
    (s-r)*((n+1:ℕ):ℝ)*r^n ≤ s^(n+1) - r^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hi := mul_le_mul_of_nonneg_right ih hr
    have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hs.le (n+1)) (sub_nonneg.mpr hs.le)
    rw [Nat.cast_succ]
    rw [pow_succ s (n+1),pow_succ r (n+1)]
    rw [mul_assoc _ (r^n) r,← pow_succ r n] at hi
    linarith

theorem derivativeSeriesAbsolute (a : ℝ) (hr : 0 ≤ r) (hR : ENNReal.ofReal r < Radius c) :
    Absolute (terms a (derivativeCoefficients c) (a+r)) := by
  obtain ⟨s,_,h,h'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hR
  obtain ⟨hs,hp⟩ := ENNReal.ofReal_lt_ofReal_iff'.mp h
  have hsum : Absolute (terms a c (a+s)) := theorem_4_1_6_b (by rwa [add_sub_cancel_left,abs_of_pos hp])
  obtain ⟨L,hL⟩ := (drop_abs_iff _ 1).mpr hsum
  have hb := proposition_7_2_14_b hL (s-r)⁻¹
  refine (corollary_7_3_2 ?_ (show SeriesConverges _ from ⟨_,hb⟩)).choose_spec.choose
  intro n
  change |((n+1:ℕ):ℝ)*c (n+1)*(a+r-a)^n| ≤ (s-r)⁻¹ * |c (1+n)*(a+s-a)^(1+n)|
  rw [add_sub_cancel_left,add_sub_cancel_left,Nat.add_comm 1 n,abs_mul,abs_mul,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (pow_nonneg hr _),
    abs_of_nonneg (pow_nonneg hp.le _),le_inv_mul_iff₀ (sub_pos.mpr hs)]
  have h := (derivativePowerBound hr hs n).trans (sub_le_self _ (pow_nonneg hr _))
  linarith [mul_le_mul_of_nonneg_left h (abs_nonneg (c (n+1)))]

def powerPartial (a : ℝ) (c : ℕ → ℝ) (n : ℕ) (x : ℝ) := Prefix (terms a c x) n

theorem partialSlope (a : ℝ) (c : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (powerPartial a c (n+1)) (powerPartial a (derivativeCoefficients c) n x) x := by
  induction n with
  | zero =>
    have he : powerPartial a c (0+1) = fun _ => c 0 := by
      funext t
      rw [powerPartial,prefix_succ]
      simp [terms,PowerTerm,definition_4_1_1]
    rw [he,powerPartial,prefix_zero]
    exact hasDerivAt_const x (c 0)
  | succ n ih =>
    have h : HasDerivAt (PowerTerm a c (n+1)) (PowerTerm a (derivativeCoefficients c) n x) x := by
      apply HasDerivAt.congr_deriv ((((hasDerivAt_id' x).sub_const a).fun_pow (n+1)).const_mul (c (n+1)))
      simp [PowerTerm,definition_4_1_1,derivativeCoefficients]
      ring
    rw [show powerPartial a c (n+1+1) = powerPartial a c (n+1) + PowerTerm a c (n+1) from
      funext fun t => prefix_succ (terms a c t) (n+1)]
    exact (ih.add h).congr_deriv (prefix_succ (terms a (derivativeCoefficients c) x) n).symm

theorem closedPowerSeriesDerivative (hr : 0 < r) (hR : ENNReal.ofReal r < Radius c) (a : ℝ) :
    Antiderivative (Icc (a-r) (a+r)) (PowerSeriesSum a (derivativeCoefficients c))
      (PowerSeriesSum a c) := by
  have ht := (powerSeriesMTest hr.le (derivativeSeriesAbsolute a hr.le hR)).1
  have hd (n : ℕ) (_ : 0 < n) : Antiderivative (Icc (a-r) (a+r))
      (powerPartial a (derivativeCoefficients c) n) (powerPartial a c (n+1)) :=
    fun x hx => definition_10_1_1_iff.mpr ⟨hx,closedCluster (by linarith) hx,
      (partialSlope _ _ _ _).hasDerivWithinAt⟩
  have hc (n : ℕ) (_ : 0 < n) : ContinuousOn (powerPartial a (derivativeCoefficients c) n)
      (Icc (a-r) (a+r)) := by
    unfold powerPartial Prefix definition_7_2_2_prefix terms PowerTerm definition_4_1_1
    fun_prop
  have hl : ConvergesIn RealDistance 1 (fun n => powerPartial a c (n+1) a) (c 0) :=
    convergenceBridge.mpr ((p079_l25 a c).1.comp (tendsto_add_atTop_nat 1))
  obtain ⟨hu,hu'⟩ := uniformDerivativesOnSet hd hc (g := PowerSeriesSum a (derivativeCoefficients c))
    ht (show a ∈ Icc (a-r) (a+r) by constructor <;> linarith) hl
  intro x hx
  apply remark_10_1_4 (hu' x hx)
  intro y hy
  have hsum := remark_3_5_3.mp (p065_l59 (theorem_4_1_6_c_uniform a hr hR).1) ⟨y,hy⟩
  have hlim := convergenceBridge.mp (exercise_3_2_2_a example_1_1_4 hu ⟨y,hy⟩)
  exact tendsto_nhds_unique (hsum.comp (tendsto_add_atTop_nat 1)) hlim

theorem theorem_4_1_6_d (hx : x ∈ convergenceInterval a c) :
    HasDerivAt (PowerSeriesSum a c) (PowerSeriesSum a (derivativeCoefficients c) x) x := by
  obtain ⟨r,hr,hR,hn⟩ := smallerRadius hx
  exact (withinD (closedPowerSeriesDerivative hr hR a x (Ioo_subset_Icc_self hn))).hasDerivAt
    (Icc_mem_nhds hn.1 hn.2)

abbrev DifferentiatePowerSeries := @theorem_4_1_6_d

theorem theorem_4_1_6_d_uniform (a : ℝ) (hr : 0 < r) (hR : ENNReal.ofReal r < Radius c) :
    SeriesOnInterval (a-r) (a+r) (indexedPowers a (derivativeCoefficients c))
      (deriv (PowerSeriesSum a c)) := by
  have ht := (powerSeriesMTest hr.le (derivativeSeriesAbsolute a hr.le hR)).1
  have he (x : ↥(Icc (a-r) (a+r))) :
      deriv (PowerSeriesSum a c) x = PowerSeriesSum a (derivativeCoefficients c) x :=
    (theorem_4_1_6_d (show x.val ∈ convergenceInterval a c from
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (abs_le.mpr
        ⟨by linarith [x.property.1],by linarith [x.property.2]⟩)) hR)).deriv
  intro ε hε
  obtain ⟨N,hN,hb⟩ := ht ε hε
  refine ⟨N,hN,fun n hn x => ?_⟩
  simpa only [he] using hb n hn x

abbrev UniformDerivativePowerSeries := @theorem_4_1_6_d_uniform
abbrev exercise_4_1_1_d := @theorem_4_1_6_d
abbrev VerifyDifferentiatePowerSeries := @exercise_4_1_1_d
abbrev exercise_4_1_1_d_uniform := @theorem_4_1_6_d_uniform
abbrev VerifyUniformDerivativeSeries := @exercise_4_1_1_d_uniform

end

end Tao.Analysis2.Chapter04
