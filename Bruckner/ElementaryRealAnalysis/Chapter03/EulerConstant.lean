import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Note 58. Bound the decimal by bracketing γ with two corrected harmonic sequences. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Real Filter Set
open scoped Topology

noncomputable section

private def correction (a x : ℝ) := x⁻¹ / 2 - (x⁻¹) ^ 2 / 12 + a * (x⁻¹) ^ 4 / 120

private def adjusted (a : ℝ) (n : ℕ) := (harmonic n : ℝ) - log n - correction a n

private def increment (a x : ℝ) :=
  (x + 1)⁻¹ + correction a x - correction a (x + 1) - (log (x + 1) - log x)

private theorem correctionLimit (a : ℝ) : Tendsto (correction a) atTop (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_id.inv_tendsto_atTop
  unfold correction
  simpa using ((hi.div_const 2).sub ((hi.pow 2).div_const 12)).add
    (((hi.pow 4).const_mul a).div_const 120)

private theorem incrementLimit (a : ℝ) : Tendsto (increment a) atTop (𝓝 0) := by
  have hs : Tendsto (fun x : ℝ => x + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have hc := correctionLimit a
  unfold increment
  simpa only [Pi.inv_def, Function.comp_def, add_zero, sub_zero] using
    (((hs.inv_tendsto_atTop.add hc).sub (hc.comp hs)).sub (tendsto_log_comp_add_sub_log 1))

private theorem correctionDeriv (a x : ℝ) (hx : 0 < x) :
    HasDerivAt (correction a)
      (-1 / (2 * x ^ 2) + 1 / (6 * x ^ 3) - a / (30 * x ^ 5)) x := by
  have h := hasDerivAt_inv hx.ne'
  convert! ((h.div_const 2).sub ((h.pow 2).div_const 12)).add
    (((h.pow 4).const_mul a).div_const 120) using 1
  norm_num; field_simp; ring

private def slope (a x : ℝ) :=
  (5 * x ^ 2 * (x + 1) ^ 2 - a * ((x + 1) ^ 5 - x ^ 5)) /
    (30 * x ^ 5 * (x + 1) ^ 5)

private theorem incrementDeriv (a x : ℝ) (hx : 0 < x) :
    HasDerivAt (increment a) (slope a x) x := by
  have hs : HasDerivAt (fun y : ℝ => y + 1) 1 x := (hasDerivAt_id' x).add_const 1
  have hp : 0 < x + 1 := by positivity
  have h := (((hs.inv hp.ne').add (correctionDeriv a x hx)).sub
    ((correctionDeriv a (x + 1) hp).comp x hs)).sub
    ((hs.log hp.ne').sub (hasDerivAt_log hx.ne'))
  convert! h using 1
  dsimp only [slope]
  field_simp; ring

private theorem incrementSigns (x : ℝ) (hx : 0 < x) :
    increment 0 x ≤ 0 ∧ 0 ≤ increment 1 x := by
  have hc (a : ℝ) : ContinuousOn (increment a) (Ioi 0) :=
    fun y hy => (incrementDeriv a y hy).continuousAt.continuousWithinAt
  have h₀ : MonotoneOn (increment 0) (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _) (hc 0)
      (fun y hy => (incrementDeriv 0 y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have hy' : 0 < y := interior_subset hy
    simp only [slope, zero_mul, sub_zero]
    positivity
  have h₁ : AntitoneOn (increment 1) (Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hc 1)
      (fun y hy => (incrementDeriv 1 y (interior_subset hy)).hasDerivWithinAt) ?_
    intro y hy
    have hy' : 0 < y := interior_subset hy
    unfold slope
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    rw [show 5 * y ^ 2 * (y + 1) ^ 2 - 1 * ((y + 1) ^ 5 - y ^ 5) =
      -(5 * y ^ 2 + 5 * y + 1) by ring]
    exact neg_nonpos.mpr (by positivity)
  exact ⟨ge_of_tendsto (incrementLimit 0) ((eventually_ge_atTop x).mono
    fun y hy => h₀ hx (hx.trans_le hy) hy),
    le_of_tendsto (incrementLimit 1) ((eventually_ge_atTop x).mono
      fun y hy => h₁ hx (hx.trans_le hy) hy)⟩

private theorem adjustedStep (a : ℝ) (n : ℕ) :
    adjusted a (n + 1) - adjusted a n = increment a n := by
  simp only [adjusted, increment, harmonic_succ, Rat.cast_add, Rat.cast_inv,
    Rat.cast_natCast, Nat.cast_succ]
  ring

private theorem adjustedBounds (n : ℕ) :
    adjusted 1 (n + 1) ≤ eulerMascheroniConstant ∧
    eulerMascheroniConstant ≤ adjusted 0 (n + 1) := by
  have ht (a : ℝ) : Tendsto (fun k : ℕ => adjusted a (k + 1)) atTop (𝓝 eulerMascheroniConstant) := by
    apply (tendsto_add_atTop_iff_nat (f := adjusted a) 1).mpr
    unfold adjusted
    simpa only [Function.comp_def, sub_zero] using
      tendsto_harmonic_sub_log.sub ((correctionLimit a).comp tendsto_natCast_atTop_atTop)
  have h₁ : Monotone (fun k : ℕ => adjusted 1 (k + 1)) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [← sub_nonneg, adjustedStep]
    exact (incrementSigns (↑(k + 1)) (by positivity)).2
  have h₀ : Antitone (fun k : ℕ => adjusted 0 (k + 1)) := by
    apply antitone_nat_of_succ_le
    intro k
    rw [← sub_nonpos, adjustedStep]
    exact (incrementSigns (↑(k + 1)) (by positivity)).1
  exact ⟨ge_of_tendsto (ht 1) ((eventually_ge_atTop n).mono fun _ h => h₁ h),
    le_of_tendsto (ht 0) ((eventually_ge_atTop n).mono fun _ h => h₀ h)⟩

/-- The displayed decimal is a truncation, not a nearest rounding. -/
theorem note_58 : eulerMascheroniConstant ∈ Ioo (0.57721565 : ℝ) 0.5772157 := by
  have h : (harmonic 32 : ℝ) = 586061125622639 / 144403552893600 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hl : log 32 = 5 * log 2 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, log_pow]
    norm_num
  have hb : adjusted 1 32 ≤ eulerMascheroniConstant := (adjustedBounds 31).1
  have hu : eulerMascheroniConstant ≤ adjusted 0 32 := (adjustedBounds 31).2
  unfold adjusted at hb hu
  rw [h, Nat.cast_ofNat, hl] at hb hu
  norm_num [correction] at hb hu
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

abbrev EulerConstantDecimalBounds := note_58

end

end Bruckner.ElementaryRealAnalysis.Chapter03
