import Bruckner.ElementaryRealAnalysis.Chapter12.Harmonic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Exercise 12.2.5 as printed. Extend `z⁵ exp(-1/z⁴)` by zero. Its
coordinate derivatives and those of its first derivative vanish at zero
along the axes. Along the diagonal the real part of the first derivative
does not tend to zero. Thus the missing continuity is essential. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set HarmonicCalculus
open scoped Topology

namespace HarmonicCounterexample

def factor (z : ℂ) : ℂ := if z ^ 4 = 0 then 0 else Complex.exp (-(z ^ 4)⁻¹)

def F (z : ℂ) : ℂ := z ^ 5 * factor z

def G (z : ℂ) : ℂ := (5 * z ^ 4 + 4) * factor z

def H (z : ℂ) : ℂ := if z = 0 then 0 else deriv G z

private theorem offOrigin {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt F (G z) z ∧ DifferentiableAt ℂ G z := by
  have e : factor =ᶠ[𝓝 z] (fun w : ℂ => Complex.exp (-(w ^ 4)⁻¹)) := by
    filter_upwards [eventually_ne_nhds hz] with w hw
    exact if_neg (pow_ne_zero 4 hw)
  have d := (((hasDerivAt_pow 4 z).inv (pow_ne_zero 4 hz)).neg.cexp).congr_of_eventuallyEq e
  constructor
  · unfold F G
    convert! (hasDerivAt_pow 5 z).mul d using 1
    simp only [Pi.neg_apply, Pi.inv_apply, factor, if_neg (pow_ne_zero 4 hz)]
    norm_num
    field_simp <;> ring
  · have dp : DifferentiableAt ℂ (fun w : ℂ => 5 * w ^ 4 + 4) z := by fun_prop
    exact dp.mul d.differentiableAt

private theorem axisFactor {d : ℂ} (hd : d ^ 4 = 1) :
    HasLineDerivAt ℝ factor 0 0 d := by
  have eq (t : ℝ) : factor (0 + t • d) = (expNegInvGlue (t ^ 4) : ℂ) := by
    unfold factor
    rw [zero_add, Complex.real_smul, mul_pow, hd, mul_one, ← Complex.ofReal_pow]
    by_cases ht : t = 0
    · simp [ht]
    · have hp : 0 < t ^ 4 := by positivity
      rw [if_neg (Complex.ofReal_ne_zero.mpr hp.ne'), expNegInvGlue, if_neg hp.not_ge,
        Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_inv]
  unfold HasLineDerivAt
  simp only [eq]
  have hdiff : Differentiable ℝ expNegInvGlue :=
    (expNegInvGlue.contDiff (n := 1)).differentiable (by simp)
  have h := ((hdiff ((0 : ℝ) ^ 4)).hasDerivAt.comp 0 (hasDerivAt_pow 4 (0 : ℝ))).ofReal_comp
  simpa [Function.comp_def] using h

private theorem axisProduct {P : ℂ → ℂ} (hp : Differentiable ℂ P) {d : ℂ} (hd : d ^ 4 = 1) :
    HasLineDerivAt ℝ (fun z => P z * factor z) 0 0 d := by
  have h₁ := ((hp 0).restrictScalars ℝ).hasFDerivAt.hasLineDerivAt d
  have h₂ := axisFactor hd
  unfold HasLineDerivAt at h₁ h₂ ⊢
  simpa [Pi.mul_def, factor] using h₁.mul h₂

theorem firstAxes : AxisPair F G := by
  intro z
  by_cases hz : z = 0
  · subst z
    have hg : G 0 = 0 := by simp [G, factor]
    rw [hg, mul_zero]
    have hp : Differentiable ℂ (fun z : ℂ => z ^ 5) := by fun_prop
    exact ⟨axisProduct hp (one_pow 4), axisProduct hp Complex.I_pow_four⟩
  · exact axesAt (offOrigin hz).1

theorem secondAxes : AxisPair G H := by
  intro z
  by_cases hz : z = 0
  · subst z
    rw [show H 0 = 0 by simp [H], mul_zero]
    have hp : Differentiable ℂ (fun z : ℂ => 5 * z ^ 4 + 4) := by fun_prop
    exact ⟨axisProduct hp (one_pow 4), axisProduct hp Complex.I_pow_four⟩
  · rw [show H z = deriv G z from if_neg hz]
    exact axesAt (offOrigin hz).2.hasDerivAt

private theorem diagonal {t : ℝ} (ht : 0 < t) (hs : 20 * t ^ 4 < 3) :
    1 ≤ (G ((t : ℂ) * (1 + Complex.I))).re := by
  have hp : ((t : ℂ) * (1 + Complex.I)) ^ 4 = ((-4 * t ^ 4 : ℝ) : ℂ) := by
    have h : (1 + Complex.I) ^ 4 = -4 := by
      apply Complex.ext <;> norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
    rw [mul_pow, h, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_ofNat, mul_comm]
  have hn : -4 * t ^ 4 < 0 := mul_neg_of_neg_of_pos (by norm_num) (pow_pos ht _)
  have h₁ : 1 ≤ 5 * (-4 * t ^ 4) + 4 := by linarith
  have h₂ : 1 ≤ Real.exp (-(-4 * t ^ 4)⁻¹) :=
    Real.one_le_exp (neg_nonneg.mpr (inv_nonpos.mpr hn.le))
  unfold G factor
  rw [hp, if_neg (Complex.ofReal_ne_zero.mpr hn.ne), ← Complex.ofReal_inv,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.re_mul_ofReal]
  simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero] using
    one_le_mul_of_one_le_of_one_le h₁ h₂

theorem discontinuous : ¬ ContinuousAt (realPart G) 0 := by
  intro h
  let d : Rn 2 := !₂[1, 1]
  have he (t : ℝ) : plane (t • d) = (t : ℂ) * (1 + Complex.I) := by
    apply Complex.ext <;> change t * 1 = _ <;> simp [Complex.mul_re, Complex.mul_im]
  have hc : Continuous (fun t : ℝ => t • d) := continuous_id.smul continuous_const
  have hc0 : Tendsto (fun t : ℝ => t • d) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using hc.tendsto 0
  have hzero : realPart G 0 < 1 := by
    change (G 0).re < 1
    simp [G, factor]
  have hsmall : ∀ᶠ t in 𝓝 (0 : ℝ), realPart G (t • d) < 1 :=
    (h.tendsto.comp hc0).eventually (gt_mem_nhds hzero)
  have hc' : Continuous (fun t : ℝ => 20 * t ^ 4) := by fun_prop
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), 20 * t ^ 4 < 3 :=
    (hc'.tendsto 0).eventually (gt_mem_nhds (by norm_num : 20 * (0 : ℝ) ^ 4 < 3))
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hlt, hts⟩ :=
    (hpos.and ((hsmall.and hs).filter_mono nhdsWithin_le_nhds)).exists
  unfold HarmonicCalculus.realPart at hlt
  rw [he] at hlt
  exact (diagonal ht hts).not_gt hlt

end HarmonicCounterexample

open HarmonicCounterexample

theorem exercise_12_2_5_counterexample :
    ∃ (D : Set (Rn 2)) (u v : Rn 2 → ℝ), IsOpen D ∧
      AllPlanarSecondsOn u D ∧ AllPlanarSecondsOn v D ∧
      (∀ x ∈ D, Partial (Partial v 0) 1 x = Partial (Partial v 1) 0 x) ∧
      PlanarCauchyRiemannOn u v D ∧ ¬ PlanarHarmonicOn u D := by
  have hu := firstAxes.rows.1
  have hv := firstAxes.rows.2
  have hp := secondAxes.rows.1
  have hq := secondAxes.rows.2
  refine ⟨Metric.ball 0 1, realPart F, imagPart F, Metric.isOpen_ball,
    fun x _ => hu.seconds hp hq.neg x (mem_univ _),
    fun x _ => hv.seconds hq hp x (mem_univ _), ?_,
    fun x _ => firstAxes.cr x (mem_univ _), ?_⟩
  · intro x _
    rw [hv.left, hv.right, hq.right, hp.left]
  · intro h
    have hc := (h.2.1 0).1
    rw [hu.left] at hc
    exact discontinuous (hc.continuousAt (Metric.ball_mem_nhds _ zero_lt_one))

abbrev CauchyRiemannAndSecondPartialsNeedNotGiveHarmonicity :=
  exercise_12_2_5_counterexample

end Bruckner.ElementaryRealAnalysis.Chapter12
