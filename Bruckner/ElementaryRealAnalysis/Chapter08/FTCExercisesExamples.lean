import Bruckner.ElementaryRealAnalysis.Chapter05.ContinuityGlobal
import Bruckner.ElementaryRealAnalysis.Chapter08.FTCExercises
import Bruckner.ElementaryRealAnalysis.Chapter08.FTCExercisesExceptional
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp

/-! §8.7, Exercises 3(b–d) and 4. All three examples use the interior
point zero of `[-1,1]`. In the oscillatory example even the integral
through the origin is an ordinary Riemann integral. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Filter MeasureTheory
open scoped Real Topology

private theorem riemannOffZero {f : ℝ → ℝ} (hb : ∀ x, |f x| ≤ 1)
    (hc : ∀ x, x ≠ 0 → ContinuousAt f x) {a b : ℝ} (hab : a < b) :
    RiemannIntegrable f a b := by
  refine corollary_8_19 hab ⟨1, fun x _ => hb x⟩ ((countable_singleton (0 : ℝ)).mono ?_)
  rintro x ⟨_, hd⟩
  apply mem_singleton_iff.mpr
  by_contra hx
  exact hd (hc x hx).continuousWithinAt

private theorem reciprocalSineRiemann {a b : ℝ} (hab : a < b) :
    RiemannIntegrable (fun t => Real.sin (1 / t)) a b := by
  refine riemannOffZero (fun t => Real.abs_sin_le_one _) ?_ hab
  intro x hx
  have hi : ContinuousAt (fun y : ℝ => 1 / y) x := continuousAt_const.div continuousAt_id hx
  exact Real.continuous_sin.continuousAt.comp hi

-- Split the singular oscillation into a derivative and a continuous
-- error. The derivative of the quadratic wave at zero needs no chain rule.
private theorem reciprocalSineIntegralDeriv (a x : ℝ) :
    HasDerivAt (IndefiniteIntegral (fun t => Real.sin (1 / t)) a) (Real.sin (1 / x)) x := by
  let P (t : ℝ) := t ^ 2 * Real.cos (1 / t)
  let r (t : ℝ) := 2 * t * Real.cos (1 / t)
  have hr : Continuous r := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · exact Chapter05.exercise_5_4_25 (f := fun y => 2 * y) (g := fun y => Real.cos (1 / y))
        (by simp) (continuousAt_const.mul continuousAt_id)
        ⟨univ, univ_mem, 1, fun y _ => Real.abs_cos_le_one _⟩
    · have hi : ContinuousAt (fun y : ℝ => 1 / y) t := continuousAt_const.div continuousAt_id ht
      exact (continuousAt_const.mul continuousAt_id).mul (Real.continuous_cos.continuousAt.comp hi)
  have hp (t : ℝ) : HasDerivAt P (Real.sin (1 / t) + r t) t := by
    rcases eq_or_ne t 0 with rfl | ht
    · have hbound (y : ℝ) : |P y| ≤ y ^ 2 := by
        dsimp only [P]
        rw [abs_mul, abs_of_nonneg (sq_nonneg y)]
        exact mul_le_of_le_one_right (sq_nonneg y) (Real.abs_cos_le_one _)
      simpa [r] using (Chapter07.example_7_5 (f := P) (Eventually.of_forall hbound)).2
    · have dc := ((hasDerivAt_const t (1 : ℝ)).fun_div (hasDerivAt_id' t) ht).cos
      refine ((Chapter07.example_7_2 t).2.fun_mul dc).congr_deriv ?_
      dsimp only [r]
      field_simp <;> ring
  have forward (u v : ℝ) (huv : u < v) :
      (∫ t in u..v, Real.sin (1 / t)) = P v - P u - ∫ t in u..v, r t := by
    have hsum : RiemannIntegrable (fun t => Real.sin (1 / t) + r t) u v ∧
        (∫ t in u..v, Real.sin (1 / t) + r t) =
          (∫ t in u..v, Real.sin (1 / t)) + ∫ t in u..v, r t := by
      simpa only [one_mul] using
        theorem_8_23 (reciprocalSineRiemann huv) (p533_l42 huv hr.continuousOn) 1 1
    have hval := theorem_8_27 (F := P) hsum.1 (fun t _ => (hp t).hasDerivWithinAt)
    exact eq_sub_of_add_eq (hsum.2.symm.trans (theorem_8_17_value hval).2.symm)
  have he : IndefiniteIntegral (fun t => Real.sin (1 / t)) a =
      fun y => P y - P a - ∫ t in a..y, r t := by
    funext y
    change (∫ t in a..y, Real.sin (1 / t)) = P y - P a - ∫ t in a..y, r t
    rcases lt_trichotomy a y with h | h | h
    · exact forward a y h
    · subst y
      simp
    · rw [intervalIntegral.integral_symm y a (f := fun t => Real.sin (1 / t)),
        forward y a h, intervalIntegral.integral_symm y a (f := r)]
      ring
  rw [he]
  simpa only [add_sub_cancel_right] using
    ((hp x).sub_const (P a)).fun_sub (hr.integral_hasStrictDerivAt a x).hasDerivAt

theorem exercise_8_7_4 :
    let f := fun t : ℝ => Real.sin (1 / t)
    (∀ x, OrientedRiemannIntegral f 0 x (IndefiniteIntegral f 0 x)) ∧
      (∀ x, x ≠ 0 → HasDerivAt (IndefiniteIntegral f 0) (f x) x) ∧
      HasDerivAt (IndefiniteIntegral f 0) 0 0 := by
  intro f
  refine ⟨fun x => (FTCExercises.orientedValue (a := 0) (b := x)
    reciprocalSineRiemann reciprocalSineRiemann).2, fun x _ => reciprocalSineIntegralDeriv 0 x, ?_⟩
  simpa [f] using reciprocalSineIntegralDeriv 0 0

abbrev ReciprocalSineIntegralHasDerivativeZeroAtZero := exercise_8_7_4

theorem exercise_8_7_3_b :
    ∃ f : ℝ → ℝ, RiemannIntegrable f (-1) 1 ∧ ¬ ContinuousWithinAt f (Icc (-1) 1) 0 ∧
      HasDerivAt (IndefiniteIntegral f (-1)) (f 0) 0 := by
  let f := fun t : ℝ => Real.sin (1 / t)
  refine ⟨f, reciprocalSineRiemann (by norm_num), ?_, reciprocalSineIntegralDeriv (-1) 0⟩
  intro hc
  have h : ContinuousAt f 0 := hc.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  let u (n : ℕ) := (π / 2 + n * (2 * π))⁻¹
  have hu : Tendsto u atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => π / 2 + n * (2 * π)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const
        (mul_pos zero_lt_two Real.pi_pos))
    exact ht.inv_tendsto_atTop
  have hv : Tendsto (f ∘ u) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => by
      simp only [Function.comp_apply, f, u, one_div, inv_inv,
        Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hzero := tendsto_nhds_unique (h.tendsto.comp hu) hv
  simp [f] at hzero

abbrev IndefiniteDerivativeCanMatchADiscontinuousIntegrand := exercise_8_7_3_b

theorem exercise_8_7_3_c :
    ∃ f : ℝ → ℝ, RiemannIntegrable f (-1) 1 ∧ ¬ ContinuousWithinAt f (Icc (-1) 1) 0 ∧
      ∃ d, HasDerivAt (IndefiniteIntegral f (-1)) d 0 ∧ d ≠ f 0 := by
  let f (x : ℝ) := if x = 0 then (1 : ℝ) else 0
  have hi : RiemannIntegrable f (-1) 1 := by
    refine riemannOffZero (fun x => ?_) ?_ (by norm_num)
    · unfold f
      split <;> norm_num
    · intro x hx
      apply (show ContinuousAt (fun _ : ℝ => (0 : ℝ)) x from continuousAt_const).congr
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy using (if_neg (show y ≠ 0 from hy)).symm
  have hz : IndefiniteIntegral f (-1) = (fun _ => 0) := by
    funext x
    apply intervalIntegral.integral_zero_ae
    filter_upwards [(countable_singleton (0 : ℝ)).ae_notMem volume] with t ht _
    exact if_neg (show t ≠ 0 from ht)
  have hd : HasDerivAt (IndefiniteIntegral f (-1)) 0 0 := by
    rw [hz]
    exact hasDerivAt_const _ _
  have hne : (0 : ℝ) ≠ f 0 := by simp [f]
  refine ⟨f, hi, ?_, 0, hd, hne⟩
  intro hc
  have hD := (theorem_8_26 hi).2 0 (by constructor <;> norm_num) hc
  exact hne (hd.unique (hD.hasDerivAt (Icc_mem_nhds (by norm_num) (by norm_num))))

abbrev SingleSpikeChangesValueButNotIndefiniteDerivative := exercise_8_7_3_c

theorem exercise_8_7_3_d :
    ∃ f : ℝ → ℝ, RiemannIntegrable f (-1) 1 ∧
      ¬ DifferentiableAt ℝ (IndefiniteIntegral f (-1)) 0 := by
  let f (t : ℝ) := if t < 0 then (-1 : ℝ) else 1
  have hi {a b : ℝ} (hab : a < b) : RiemannIntegrable f a b := by
    refine riemannOffZero (fun x => ?_) ?_ hab
    · unfold f
      split <;> norm_num
    · intro x hx
      rcases lt_or_gt_of_ne hx with hn | hp
      · apply (show ContinuousAt (fun _ : ℝ => (-1 : ℝ)) x from continuousAt_const).congr
        filter_upwards [Iio_mem_nhds hn] with y hy using (if_pos (mem_Iio.mp hy)).symm
      · apply (show ContinuousAt (fun _ : ℝ => (1 : ℝ)) x from continuousAt_const).congr
        filter_upwards [Ioi_mem_nhds hp] with y hy using (if_neg (mem_Ioi.mp hy).not_gt).symm
  refine ⟨f, hi (by norm_num), ?_⟩
  intro hd
  have he : (abs : ℝ → ℝ) =ᶠ[𝓝 0] fun x => IndefiniteIntegral f (-1) x + |(-1 : ℝ)| := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx
    have hv : HasRiemannIntegral f (-1) x (|x| - |(-1 : ℝ)|) := by
      refine exercise_8_7_5 (F := abs) (hi hx) continuous_id.abs.continuousOn
        (finite_singleton 0) ?_
      intro y _ hy
      rcases lt_or_gt_of_ne (show y ≠ 0 from hy) with hn | hp
      · simp only [f, if_pos hn]
        exact (hasDerivAt_abs_neg hn).hasDerivWithinAt
      · simp only [f, if_neg hp.not_gt]
        exact (hasDerivAt_abs_pos hp).hasDerivWithinAt
    exact eq_add_of_sub_eq (theorem_8_17_value hv).2
  exact not_differentiableAt_abs_zero ((hd.add_const |(-1 : ℝ)|).congr_of_eventuallyEq he)

abbrev SignStepGivesACornerInTheIndefiniteIntegral := exercise_8_7_3_d

end Bruckner.ElementaryRealAnalysis.Chapter08
