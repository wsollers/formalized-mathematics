import Bruckner.ElementaryRealAnalysis.Chapter07.ConvexExercisesInflection
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! §7.10, Exercise 14(d), Note 211. Differentiation preserves the
class of signed flat exponentials multiplied by polynomials in the
reciprocal, its sine and its cosine. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set Real Polynomial
open scoped Topology ContDiff
noncomputable section

private inductive Wave : (ℝ → ℝ) → Prop
  | const (c : ℝ) : Wave (fun _ => c)
  | arg : Wave (fun t => t)
  | sine : Wave sin
  | cosine : Wave cos
  | add {g h} : Wave g → Wave h → Wave (fun t => g t + h t)
  | mul {g h} : Wave g → Wave h → Wave (fun t => g t * h t)

private theorem waveBound {g : ℝ → ℝ} (hg : Wave g) :
    ∃ p : ℝ[X], ∀ t : ℝ, |g t| ≤ p.eval (t ^ 2) := by
  induction hg with
  | const c => exact ⟨C |c|, fun _ => by simp⟩
  | arg =>
    refine ⟨X + 1, fun t => ?_⟩
    simp only [eval_add, eval_X, eval_one]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (t + 1)], by nlinarith [sq_nonneg (t - 1)]⟩
  | sine => exact ⟨1, fun t => by simpa using abs_sin_le_one t⟩
  | cosine => exact ⟨1, fun t => by simpa using abs_cos_le_one t⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨p, hp⟩ := ih₁
    obtain ⟨q, hq⟩ := ih₂
    refine ⟨p + q, fun t => ?_⟩
    rw [eval_add]
    exact (abs_add_le _ _).trans (add_le_add (hp t) (hq t))
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨p, hp⟩ := ih₁
    obtain ⟨q, hq⟩ := ih₂
    refine ⟨p * q, fun t => ?_⟩
    rw [eval_mul, abs_mul]
    exact mul_le_mul (hp t) (hq t) (abs_nonneg _) ((abs_nonneg _).trans (hp t))

private theorem waveDerivative {g : ℝ → ℝ} (hg : Wave g) :
    ∃ h, Wave h ∧ ∀ t, HasDerivAt g (h t) t := by
  induction hg with
  | const c => exact ⟨_, .const 0, fun t => hasDerivAt_const t c⟩
  | arg => exact ⟨_, .const 1, hasDerivAt_id'⟩
  | sine => exact ⟨_, .cosine, Real.hasDerivAt_sin⟩
  | cosine =>
    exact ⟨_, .mul (.const (-1)) .sine, fun t => by simpa using Real.hasDerivAt_cos t⟩
  | add _ _ ih₁ ih₂ =>
    obtain ⟨p, hp, hp'⟩ := ih₁
    obtain ⟨q, hq, hq'⟩ := ih₂
    exact ⟨_, .add hp hq, fun t => (hp' t).add (hq' t)⟩
  | mul h₁ h₂ ih₁ ih₂ =>
    obtain ⟨p, hp, hp'⟩ := ih₁
    obtain ⟨q, hq, hq'⟩ := ih₂
    exact ⟨_, .add (.mul hp h₂) (.mul h₁ hq), fun t => (hp' t).fun_mul (hq' t)⟩

private def sideSign (x : ℝ) : ℝ := if x < 0 then -1 else 1

private def flatWave (g : ℝ → ℝ) (x : ℝ) := sideSign x * g x⁻¹ * expNegInvGlue (x ^ 2)

private theorem flatWaveAtZero {g : ℝ → ℝ} (hg : Wave g) : HasDerivAt (flatWave g) 0 0 := by
  obtain ⟨p, hp⟩ := waveBound (hg.mul .arg)
  have ht : Tendsto (fun x : ℝ => p.eval (x ^ 2)⁻¹ * expNegInvGlue (x ^ 2))
      (𝓝[≠] 0) (𝓝 0) := by
    have hx : Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0)).pow 2)
    exact (expNegInvGlue.tendsto_polynomial_inv_mul_zero p).comp hx
  rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun t => ?_)
  have hsign : |sideSign t| = 1 := by unfold sideSign; split <;> norm_num
  have he : slope (flatWave g) 0 t = sideSign t * (g t⁻¹ * t⁻¹) * expNegInvGlue (t ^ 2) := by
    simp only [slope_def_field, flatWave, zero_pow (by decide : 2 ≠ 0), expNegInvGlue.zero,
      mul_zero, sub_zero, div_eq_mul_inv]
    ring
  rw [Real.norm_eq_abs, he, abs_mul, abs_mul (sideSign t), hsign, one_mul,
    abs_of_nonneg (expNegInvGlue.nonneg _), ← inv_pow]
  exact mul_le_mul_of_nonneg_right (hp t⁻¹) (expNegInvGlue.nonneg _)

private theorem flatWaveDerivative {g : ℝ → ℝ} (hg : Wave g) :
    ∃ h, Wave h ∧ ∀ x, HasDerivAt (flatWave g) (flatWave h x) x := by
  obtain ⟨q, hq, hdq⟩ := waveDerivative hg
  let h := fun t : ℝ => t * t * (2 * t * g t + (-1) * q t)
  have hh : Wave h := .mul (.mul .arg .arg)
    (.add (.mul (.mul (.const 2) .arg) hg) (.mul (.const (-1)) hq))
  refine ⟨h, hh, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simpa [flatWave] using flatWaveAtZero hg
  have hs : HasDerivAt sideSign 0 x := by
    rcases hx.lt_or_gt with hneg | hpos
    · refine (hasDerivAt_const x (-1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hneg] with t ht using if_pos (show t < 0 from ht)
    · refine (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hpos] with t ht using if_neg (show 0 < t from ht).not_gt
  have hu := hasDerivAt_inv hx
  have hd := (hs.fun_mul ((hdq x⁻¹).comp x hu)).fun_mul ((hu.fun_pow 2).neg.exp)
  have he (t : ℝ) (ht : t ≠ 0) : expNegInvGlue (t ^ 2) = exp (-(t⁻¹ ^ 2)) := by
    simp [expNegInvGlue, (sq_pos_of_ne_zero ht).not_ge, inv_pow]
  convert! hd.congr_of_eventuallyEq _ using 1
  · simp only [flatWave, h, he x hx, Function.comp_apply, Pi.neg_apply, ← inv_pow]
    norm_num
    <;> ring
  · filter_upwards [eventually_ne_nhds hx] with t ht
    simp [flatWave, he t ht, Function.comp_def]

private theorem flatWaveSmooth {g : ℝ → ℝ} (hg : Wave g) : ContDiff ℝ ∞ (flatWave g) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing g with
  | zero =>
    obtain ⟨q, _, hd⟩ := flatWaveDerivative hg
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt)
  | succ n ih =>
    obtain ⟨q, hq, hd⟩ := flatWaveDerivative hg
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = n + 1 from rfl]
    refine contDiff_succ_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [show deriv (flatWave g) = flatWave q from funext fun x => (hd x).deriv]
    exact ih hq

def note_211 (x : ℝ) : ℝ :=
  if 0 < x then exp (-1 / x ^ 2) * sin x⁻¹ ^ 2
  else if x = 0 then 0 else -exp (-1 / x ^ 2) * sin x⁻¹ ^ 2

abbrev SignedFlatSineSquare := note_211

private theorem signedFlatRepresentation :
    SignedFlatSineSquare = flatWave (fun t => sin t * sin t) := by
  funext x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [SignedFlatSineSquare, note_211, flatWave, sideSign, hx, hx.not_gt, hx.ne,
      expNegInvGlue, (sq_pos_of_ne_zero hx.ne).not_ge, div_eq_mul_inv]
    <;> ring
  · simp [SignedFlatSineSquare, note_211, flatWave]
  · simp [SignedFlatSineSquare, note_211, flatWave, sideSign, hx, hx.not_gt,
      expNegInvGlue, (sq_pos_of_ne_zero hx.ne').not_ge, div_eq_mul_inv]
    <;> ring

theorem exercise_7_10_14_d :
    ContDiff ℝ ∞ SignedFlatSineSquare ∧ HasDerivAt SignedFlatSineSquare 0 0 ∧
      InflectionC SignedFlatSineSquare (-1) 1 0 ∧ ¬ InflectionB SignedFlatSineSquare (-1) 1 0 := by
  have hd : ContDiff ℝ ∞ SignedFlatSineSquare := by
    rw [signedFlatRepresentation]
    exact flatWaveSmooth (.mul .sine .sine)
  have hz : HasDerivAt SignedFlatSineSquare 0 0 := by
    rw [signedFlatRepresentation]
    exact flatWaveAtZero (.mul .sine .sine)
  have h0 : SignedFlatSineSquare 0 = 0 := by simp [SignedFlatSineSquare, note_211]
  refine ⟨hd, hz, ?_, ?_⟩
  · refine ⟨-1, ⟨le_rfl, by norm_num⟩, 1, ⟨by norm_num, le_rfl⟩, .inr ⟨?_, ?_⟩⟩
    · intro t ht
      simp only [hz.deriv, h0, zero_mul, add_zero]
      unfold SignedFlatSineSquare note_211
      rw [if_neg ht.2.not_gt, if_neg ht.2.ne]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (exp_pos _).le) (sq_nonneg _)
    · intro t ht
      simp only [hz.deriv, h0, zero_mul, add_zero]
      unfold SignedFlatSineSquare note_211
      rw [if_pos ht.1]
      exact mul_nonneg (exp_pos _).le (sq_nonneg _)
  · rintro ⟨l, hl, r, hr, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (r⁻¹ / π)
    have hn' := (div_lt_iff₀ pi_pos).mp hn
    let t := ((n : ℝ) * π)⁻¹
    have ht : 0 < t := inv_pos.mpr ((inv_pos.mpr hr.1).trans hn')
    have htr : t < r := by
      simpa only [inv_inv] using (inv_lt_inv₀ ((inv_pos.mpr hr.1).trans hn')
        (inv_pos.mpr hr.1)).mpr hn'
    have he : SignedFlatSineSquare t = 0 := by
      unfold SignedFlatSineSquare note_211
      rw [if_pos ht]
      simp [t, Real.sin_nat_mul_pi]
    obtain ⟨z, hz', heq⟩ := exists_deriv_eq_slope SignedFlatSineSquare ht
      hd.continuous.continuousOn (hd.differentiable (by simp)).differentiableOn
    rw [he, h0, sub_zero, zero_div] at heq
    have hmem : z ∈ Ioo l r := ⟨hl.2.trans hz'.1, hz'.2.trans htr⟩
    rcases h with h | h <;> have h' := h z hmem hz'.1.ne' <;> linarith [hz.deriv]

abbrev SmoothTangentCrossingWithoutStrictDerivativeExtremum := exercise_7_10_14_d

end

end Bruckner.ElementaryRealAnalysis.Chapter07
