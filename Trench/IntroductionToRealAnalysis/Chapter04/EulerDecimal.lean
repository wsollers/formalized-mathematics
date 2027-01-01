import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Decimal bounds for Euler's constant. Two corrected harmonic sequences, one increasing
and one decreasing, squeeze it at index thirty-two. -/

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04.EulerDecimal
open Filter Real Set
open scoped Topology

private def shift (a x : ℝ) := x⁻¹/2-x⁻¹^2/12+a*x⁻¹^4/120
private def gap (a x : ℝ) := (x+1)⁻¹+shift a x-shift a (x+1)-(log (x+1)-log x)
private def slope (a x : ℝ) := (5*x^2*(x+1)^2-a*((x+1)^5-x^5))/(30*x^5*(x+1)^5)
private def level (a : ℝ) (n : ℕ) := (harmonic n:ℝ)-log n-shift a n

private lemma shiftLimit (a : ℝ) : Tendsto (shift a) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have k : Continuous fun y : ℝ => y/2-y^2/12+a*y^4/120 := by fun_prop
  unfold shift
  simpa [Function.comp_def] using (k.tendsto 0).comp h

private lemma gapLimit (a : ℝ) : Tendsto (gap a) atTop (𝓝 0) := by
  have s : Tendsto (fun x : ℝ => x+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  unfold gap
  simpa [Function.comp_def] using (((tendsto_inv_atTop_zero.comp s).add (shiftLimit a)).sub
    ((shiftLimit a).comp s)).sub (tendsto_log_comp_add_sub_log 1)

private lemma gapSlope (a : ℝ) {x : ℝ} (h : 0 < x) : HasDerivAt (gap a) (slope a x) x := by
  have d {y : ℝ} (p : 0 < y) :
      HasDerivAt (shift a) (-1/(2*y^2)+1/(6*y^3)-a/(30*y^5)) y := by
    have i := hasDerivAt_inv p.ne'
    convert! ((i.div_const 2).sub ((i.pow 2).div_const 12)).add
      (((i.pow 4).const_mul a).div_const 120) using 1
    norm_num; field_simp; ring
  have p : 0 < x+1 := by positivity
  have s := (hasDerivAt_id' x).add_const 1
  convert! (((s.inv p.ne').add (d h)).sub ((d p).comp x s)).sub
    ((s.log p.ne').sub (hasDerivAt_log h.ne')) using 1
  dsimp only [slope]; field_simp; ring

private lemma rising {g d : ℝ → ℝ} (h : ∀ x, 0 < x → HasDerivAt g (d x) x)
    (p : ∀ x, 0 < x → 0 ≤ d x) (t : Tendsto g atTop (𝓝 0)) {x : ℝ} (q : 0 < x) : g x ≤ 0 := by
  have m : MonotoneOn g (Ioi 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi _)
    (fun y k => (h y k).continuousAt.continuousWithinAt)
    (fun y k => (h y (interior_subset k)).hasDerivWithinAt) fun y k => p y (interior_subset k)
  exact ge_of_tendsto t ((eventually_ge_atTop x).mono fun y k => m q (q.trans_le k) k)

private lemma upper {x : ℝ} (h : 0 < x) : gap 0 x ≤ 0 :=
  rising (fun _ => gapSlope 0) (fun y k => by unfold slope; rw [zero_mul,sub_zero]; positivity)
    (gapLimit 0) h

private lemma lower {x : ℝ} (h : 0 < x) : 0 ≤ gap 1 x := by
  refine neg_nonpos.mp (rising (g := fun y => -gap 1 y) (fun y k => (gapSlope 1 k).neg)
    (fun y k => ?_) (by simpa using (gapLimit 1).neg) h)
  rw [slope,← neg_div,show -(5*y^2*(y+1)^2-1*((y+1)^5-y^5)) = 5*y^2+5*y+1 by ring]
  positivity

private lemma levelStep (a : ℝ) (n : ℕ) : level a (n+1)-level a n = gap a n := by
  simp only [level,gap,harmonic_succ]; push_cast; ring

private lemma levelLimit (a : ℝ) :
    Tendsto (fun n => level a (n+1)) atTop (𝓝 eulerMascheroniConstant) := by
  have h := tendsto_harmonic_sub_log.sub ((shiftLimit a).comp tendsto_natCast_atTop_atTop)
  rw [sub_zero] at h
  exact (tendsto_add_atTop_iff_nat 1).mpr h

theorem bounds : eulerMascheroniConstant ∈ Ioo (0.57721565:ℝ) 0.5772157 := by
  have l : level 1 32 ≤ eulerMascheroniConstant :=
    (monotone_nat_of_le_succ fun n => sub_nonneg.mp (by
      rw [levelStep]; exact lower (by positivity))).ge_of_tendsto (levelLimit 1) 31
  have u : eulerMascheroniConstant ≤ level 0 32 :=
    (antitone_nat_of_succ_le fun n => sub_nonpos.mp (by
      rw [levelStep]; exact upper (by positivity))).le_of_tendsto (levelLimit 0) 31
  have e : log 32 = 5*log 2 := by
    rw [show (32:ℝ) = 2^5 by norm_num,log_pow]; norm_num
  have s : harmonic 32 = 586061125622639/144403552893600 := by
    simp only [harmonic,Finset.sum_range_succ,Finset.sum_range_zero]; norm_num
  simp only [level,shift,s,Nat.cast_ofNat,e] at l u
  norm_num at l u
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9]

end Trench.IntroductionToRealAnalysis.Chapter04.EulerDecimal
