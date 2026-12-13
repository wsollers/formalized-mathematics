import Bruckner.ElementaryRealAnalysis.Chapter09.FunctionLimits
import Bruckner.ElementaryRealAnalysis.Chapter08.FiniteDiscontinuities
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannExamples
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-! §9.2, Exercises 1–4. The term indexed by zero is the book's first term.
The two integrals below are ordinary tagged limits, not just Lebesgue integrals. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Filter Set MeasureTheory
open Chapter04 (RationalPoints)
open Chapter05 (RealCharacteristic)
open Chapter08 (HasRiemannIntegral RiemannIntegrable)
open scoped Topology

/-- The whole sequence is defined precisely off −1: every odd denominator
vanishes there. Outside the unit ball the reciprocals, not the powers, decay. -/
theorem exercise_9_2_1 :
    (∀ (x : ℝ) (k : ℕ), 1 + x ^ k = 0 ↔ x = -1 ∧ Odd k) ∧
    PointwiseLimitOn (fun n x => x ^ (n + 1) / (1 + x ^ (n + 1)))
      (fun x => if |x| < 1 then 0 else if x = 1 then 1 / 2 else 1) {x | x ≠ -1} := by
  constructor
  · intro x k
    rw [← pow_eq_neg_one_iff]
    constructor <;> intro h <;> linarith
  intro x hx
  change x ≠ -1 at hx
  dsimp only
  split_ifs with hi he
  · have h := (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hi)
    simpa only [zero_div, Pi.div_def] using
      h.div ((tendsto_const_nhds (x := (1 : ℝ))).add h) (by norm_num)
  · subst x
    simpa only [one_pow, one_add_one_eq_two] using
      (tendsto_const_nhds (f := (atTop : Filter ℕ)) (x := (1 / 2 : ℝ)))
  have ho : 1 < |x| := by
    refine lt_of_le_of_ne (le_of_not_gt hi) ?_
    intro h
    rcases le_total 0 x with hp | hn
    · rw [abs_of_nonneg hp] at h
      exact he h.symm
    rw [abs_of_nonpos hn] at h
    exact hx (by linarith)
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num at ho
  have hv : |x⁻¹| < 1 := by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ ho
  have h := (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hv)
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).div
    (h.add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
  rw [zero_add, div_one] at ht
  refine ht.congr fun n => ?_
  have hne := pow_ne_zero (n + 1) hx₀
  simpa only [Pi.div_apply, add_div, div_self hne, one_div, inv_pow] using
    div_div_div_cancel_right₀ hne (x ^ (n + 1)) (1 + x ^ (n + 1))

abbrev PowerQuotientPointwiseClassification := exercise_9_2_1

theorem exercise_9_2_2 :
    PointwiseLimitOn (fun n x => ((n : ℝ) + 1) * (x ^ (((n : ℝ) + 1)⁻¹) - 1))
      Real.log (Ioi 0) ∧
    ContinuousOn Real.log (Ioi 0) ∧
    (∀ x : ℝ, 0 < x → HasDerivAt Real.log (1 / x) x) ∧
    HasRiemannIntegral Real.log 1 2 (2 * Real.log 2 - 1) := by
  have hc : ContinuousOn Real.log (Ioi 0) :=
    fun _ hx => (Real.continuousAt_log (ne_of_gt hx)).continuousWithinAt
  refine ⟨?_, hc, fun x hx => by simpa only [one_div] using Real.hasDerivAt_log hx.ne', ?_⟩
  · intro x hx
    have hp : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
      simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using
        (tendsto_add_atTop_iff_nat 1).mpr
          (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa only [Function.comp_def, inv_inv] using (tendsto_rpow_sub_one_log hx).comp hp
  have hi := Chapter08.continuous_hasRiemannIntegral (by norm_num : (1 : ℝ) < 2)
    (hc.mono fun _ hx => zero_lt_one.trans_le hx.1)
  rw [integral_log, Real.log_one, mul_zero, sub_zero, show
    2 * Real.log 2 - 2 + 1 = 2 * Real.log 2 - 1 by ring] at hi
  exact hi

abbrev RootDifferencesGiveLogarithmAndItsCalculus := exercise_9_2_2

private theorem finiteIndicatorIntegral {S : Set ℝ} (hs : S.Finite) :
    HasRiemannIntegral (RealCharacteristic S) 0 1 0 := by
  have hb : ∃ M : ℝ, ∀ x ∈ Icc (0 : ℝ) 1, |RealCharacteristic S x| ≤ M := by
    refine ⟨1, fun x _ => ?_⟩
    by_cases hx : x ∈ S <;> simp [RealCharacteristic, Chapter05.p318_l29, hx]
  have hd : {x ∈ Icc (0 : ℝ) 1 |
      ¬ ContinuousWithinAt (RealCharacteristic S) (Icc 0 1) x}.Finite := by
    apply hs.subset
    rintro x ⟨hx, h⟩
    by_contra he
    apply h
    refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (hs.isClosed.isOpen_compl.mem_nhds (show x ∈ Sᶜ from he))] with y hy
    exact indicator_of_notMem (show y ∉ S from hy) _
  have hi := (Chapter08.bounded_ae_hasRiemannIntegral zero_lt_one hb
    (Chapter06.example_6_31 hd)).2
  have he : (∫ x in (0 : ℝ)..1, RealCharacteristic S x) = ∫ _x in (0 : ℝ)..1, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hs.countable.ae_notMem volume] with x hx _
    exact indicator_of_notMem hx _
  rw [he] at hi
  simpa using hi

theorem exercise_9_2_3 (q : ℕ → ℝ) (hq : range q = RationalPoints) :
    PointwiseLimitOn (fun n => RealCharacteristic (q '' Iic n))
      (RealCharacteristic RationalPoints) (Icc 0 1) ∧
    (∀ n, HasRiemannIntegral (RealCharacteristic (q '' Iic n)) 0 1 0) ∧
    ¬ RiemannIntegrable (RealCharacteristic RationalPoints) 0 1 := by
  refine ⟨?_, fun n => finiteIndicatorIntegral ((finite_Iic n).image q),
    Chapter08.example_8_13.2⟩
  intro x _
  rw [← hq]
  refine tendsto_const_nhds.congr' ?_
  by_cases hx : x ∈ range q
  · obtain ⟨k, rfl⟩ := hx
    filter_upwards [eventually_ge_atTop k] with n hn
    have hm : q k ∈ q '' Iic n := ⟨k, hn, rfl⟩
    have hr : q k ∈ range q := ⟨k, rfl⟩
    simp only [RealCharacteristic, Chapter05.p318_l29, indicator_of_mem hr, indicator_of_mem hm]
  filter_upwards with n
  have hm : x ∉ q '' Iic n := fun ⟨k, _, he⟩ => hx ⟨k, he⟩
  simp only [RealCharacteristic, Chapter05.p318_l29, indicator_of_notMem hx, indicator_of_notMem hm]

abbrev RationalPrefixesLoseRiemannIntegrability := exercise_9_2_3

theorem exercise_9_2_4 :
    let F : ℕ → ℝ → ℝ := fun n x =>
      Real.sin (((n : ℝ) + 1) * x) / Real.sqrt ((n : ℝ) + 1)
    PointwiseLimitOn F (fun _ => 0) univ ∧
    (∀ n, HasDerivAt (F n) (Real.sqrt ((n : ℝ) + 1)) 0) ∧
    Tendsto (fun n => deriv (F n) 0) atTop atTop := by
  intro F
  have ht : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) + 1)) atTop atTop := by
    simpa only [Nat.cast_add, Nat.cast_one, Function.comp_def] using
      (tendsto_add_atTop_iff_nat 1).mpr
        (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hd (n : ℕ) : HasDerivAt (F n) (Real.sqrt ((n : ℝ) + 1)) 0 := by
    simpa only [F, mul_zero, Real.cos_zero, one_mul, mul_one, Real.div_sqrt] using
      (((hasDerivAt_id' (0 : ℝ)).const_mul ((n : ℝ) + 1)).sin.div_const
        (Real.sqrt ((n : ℝ) + 1)))
  refine ⟨?_, hd, ht.congr fun n => (hd n).deriv.symm⟩
  intro x _
  exact tendsto_bdd_div_atTop_nhds_zero
    (Eventually.of_forall fun n => Real.neg_one_le_sin (((n : ℝ) + 1) * x))
    (Eventually.of_forall fun n => Real.sin_le_one (((n : ℝ) + 1) * x)) ht

abbrev DampedSinesWithDivergingDerivativesAtZero := exercise_9_2_4

end Bruckner.ElementaryRealAnalysis.Chapter09
