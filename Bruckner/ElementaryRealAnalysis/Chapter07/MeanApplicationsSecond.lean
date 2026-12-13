import Bruckner.ElementaryRealAnalysis.Chapter07.InversePowerRule
import Bruckner.ElementaryRealAnalysis.Chapter07.MeanApplications
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-! §7.6.2, Exercises 16–17. A finite inward derivative is missing
from Exercise 16. The corrected result does not assume it is continuous. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

variable {a b : ℝ} {f : ℝ → ℝ}

theorem exercise_7_6_16_counterexample :
    ContinuousOn Real.sqrt (Icc 0 1) ∧ DifferentiableOn ℝ Real.sqrt (Ioo 0 1) ∧
      DifferentiableOn ℝ (deriv Real.sqrt) (Ioo 0 1) ∧
      ¬ ∃ d, HasDerivWithinAt Real.sqrt d (Ici 0) 0 := by
  refine ⟨Real.continuous_sqrt.continuousOn,
    fun _ hx => (Real.hasDerivAt_sqrt hx.1.ne').differentiableAt.differentiableWithinAt,
    ?_, ?_⟩
  · intro t ht
    have h : ContDiffAt ℝ 1 (deriv Real.sqrt) t :=
      (Real.contDiffAt_sqrt (n := 1 + 1) ht.1.ne').derivWithin le_rfl
    exact h.differentiableAt_one.differentiableWithinAt
  · rintro ⟨_, hd⟩
    exact example_7_13_endpoint.2.1 hd.differentiableWithinAt

abbrev InteriorSecondDerivativeDoesNotGiveEndpointSlope := exercise_7_6_16_counterexample

-- Rolle gives an interior zero of q. If the second Rolle application
-- were impossible, q would be injective and thus strictly monotone.
-- The initial secants approach zero, ruling out both directions.
theorem note_193 {h q r : ℝ → ℝ} (hab : a < b) (hc : ContinuousOn h (Icc a b))
    (he : h a = h b) (ha : HasDerivWithinAt h 0 (Ici a) a)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt h (q t) t)
    (hdd : ∀ t ∈ Ioo a b, HasDerivAt q (r t) t) :
    ∃ c ∈ Ioo a b, r c = 0 := by
  obtain ⟨u, hu, hzero⟩ := exists_hasDerivAt_eq_zero hab hc he hd
  have hq : ContinuousOn q (Ioo a b) :=
    fun t ht => (hdd t ht).continuousAt.continuousWithinAt
  by_contra hnone
  have noRepeat {v w : ℝ} (hv : v ∈ Ioo a b) (hw : w ∈ Ioo a b)
      (hvw : v < w) (hvwe : q v = q w) : False := by
    have hsub : Icc v w ⊆ Ioo a b :=
      fun _ ht => ⟨hv.1.trans_le ht.1, ht.2.trans_lt hw.2⟩
    obtain ⟨c, hc', hc₀⟩ := exists_hasDerivAt_eq_zero hvw (hq.mono hsub) hvwe
      (fun t ht => hdd t (hsub (Ioo_subset_Icc_self ht)))
    exact hnone ⟨c, hsub (Ioo_subset_Icc_self hc'), hc₀⟩
  have hinj : InjOn q (Ioo a b) := by
    intro v hv w hw heq
    rcases lt_trichotomy v w with hlt | hEq | hgt
    · exact (noRepeat hv hw hlt heq).elim
    · exact hEq
    · exact (noRepeat hw hv hgt heq.symm).elim
  obtain ⟨z, haz, hzu⟩ := exists_between hu.1
  have hz : z ∈ Ioo a b := ⟨haz, hzu.trans hu.2⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at ha
  have hnear : ∀ᶠ t in 𝓝[>] a, ∃ y ∈ Ioo a b, y < z ∧ q y = slope h a t := by
    filter_upwards [Ioo_mem_nhdsGT haz] with t ht
    have htb := (ht.2.trans hz.2).le
    have hsub := Ioo_subset_Ioo (le_refl a) htb
    obtain ⟨y, hy, hy'⟩ := exists_hasDerivAt_eq_slope h q ht.1
      (hc.mono (Icc_subset_Icc le_rfl htb)) (fun v hv => hd v (hsub hv))
    exact ⟨y, hsub hy, hy.2.trans ht.2, by rw [slope_def_field, hy']⟩
  rcases hq.strictMonoOn_of_injOn_Ioo hab hinj with hm | hm
  · have hle : 0 ≤ q z := by
      apply le_of_tendsto ha
      filter_upwards [hnear] with t ht
      obtain ⟨y, hy, hyz, heq⟩ := ht
      exact heq.symm.trans_le (hm hy hz hyz).le
    exact hle.not_gt ((hm hz hu hzu).trans_eq hzero)
  · have hge : q z ≤ 0 := by
      apply ge_of_tendsto ha
      filter_upwards [hnear] with t ht
      obtain ⟨y, hy, hyz, heq⟩ := ht
      exact (hm hy hz hyz).le.trans_eq heq
    exact hge.not_gt (hzero.symm.trans_lt (hm hz hu hzu))

abbrev DoubleRolleWithOnlyAnInwardDerivative := @note_193

theorem exercise_7_6_16_corrected {d : ℝ} (hab : a < b) (hc : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) (hdd : DifferentiableOn ℝ (deriv f) (Ioo a b))
    (ha : HasDerivWithinAt f d (Ici a) a) :
    ∃ c ∈ Ioo a b, f b = f a + (b - a) * d + (b - a) ^ 2 * deriv (deriv f) c / 2 := by
  let α := (f b - f a - d * (b - a)) / (b - a) ^ 2
  let h := fun t => f t - f a - d * (t - a) - α * (t - a) ^ 2
  let q := fun t => deriv f t - d - 2 * α * (t - a)
  have hα : α * (b - a) ^ 2 = f b - f a - d * (b - a) :=
    div_mul_cancel₀ _ (pow_ne_zero 2 (sub_ne_zero.mpr hab.ne'))
  have hzero : h a = h b := by simp [h, hα]
  have hcont : ContinuousOn h (Icc a b) := by
    have hlin : Continuous (fun t : ℝ => t - a) := continuous_id.sub continuous_const
    exact ((hc.sub (continuousOn_const (c := f a))).sub
      ((continuous_const (y := d)).mul hlin).continuousOn).sub
      ((continuous_const (y := α)).mul (hlin.pow 2)).continuousOn
  have hr : HasDerivWithinAt h 0 (Ici a) a := by
    have hi := ((hasDerivAt_id' a).sub_const a).hasDerivWithinAt (s := Ici a)
    exact (((ha.sub_const (f a)).sub (hi.const_mul d)).sub
      ((hi.fun_pow 2).const_mul α)).congr_deriv (by norm_num)
  have hq (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt h (q t) t := by
    have hi := (hasDerivAt_id' t).sub_const a
    have hf := ((hd t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    exact (((hf.sub_const (f a)).sub (hi.const_mul d)).sub
      ((hi.fun_pow 2).const_mul α)).congr_deriv (by norm_num [q] <;> ring)
  have hh (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt q (deriv (deriv f) t - 2 * α) t := by
    have hf := ((hdd t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)).hasDerivAt
    exact ((hf.sub_const d).sub (((hasDerivAt_id' t).sub_const a).const_mul
      (2 * α))).congr_deriv (by ring)
  obtain ⟨c, hcin, he⟩ := note_193 hab hcont hzero hr hq hh
  refine ⟨c, hcin, ?_⟩
  rw [sub_eq_zero.mp he]
  linarith only [hα]

abbrev SecondOrderMeanValueWithInwardSlope := @exercise_7_6_16_corrected

theorem exercise_7_6_17 (f : ℝ → ℝ) :
    (∀ x y : ℝ, x ≠ y → HasDerivAt f ((f x - f y) / (x - y)) ((x + y) / 2)) ↔
      ∃ A B C : ℝ, ∀ x : ℝ, f x = A * x ^ 2 + B * x + C := by
  constructor
  · intro h
    have hf (t : ℝ) : HasDerivAt f (deriv f t) t := by
      have ht := h (t + 1) (t - 1) (by linarith)
      rw [show (t + 1 + (t - 1)) / 2 = t by ring] at ht
      exact ht.differentiableAt.hasDerivAt
    have chord (t r : ℝ) : f (t + r) - f (t - r) = deriv f t * (2 * r) := by
      by_cases hr : r = 0
      · simp [hr]
      have hne : t + r ≠ t - r := by intro e; exact hr (by linarith)
      have he := (h (t + r) (t - r) hne).deriv
      rw [show (t + r + (t - r)) / 2 = t by ring] at he
      rw [show 2 * r = (t + r) - (t - r) by ring, he,
        div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
    -- Varying the center gives the difference of the two derivatives;
    -- radius one already proves differentiability of f' at zero.
    have shift (r : ℝ) : HasDerivAt (fun t => f (t + r) - f (t - r))
        (deriv f r - deriv f (-r)) 0 := by
      have hi := hasDerivAt_id' (0 : ℝ)
      have hp := (hf (0 + r)).comp 0 (hi.add_const r)
      have hm := (hf (0 - r)).comp 0 (hi.sub_const r)
      simpa only [Function.comp_def, zero_add, zero_sub, mul_one] using hp.fun_sub hm
    let D := (deriv f 1 - deriv f (-1)) / 2
    have hD : HasDerivAt (deriv f) D 0 := by
      apply ((shift 1).div_const 2).congr_of_eventuallyEq
      exact Eventually.of_forall fun t => by dsimp only; rw [chord t 1]; ring
    have affine (x : ℝ) : deriv f x = D * x + deriv f 0 := by
      have hdiff : deriv f x - deriv f (-x) = D * (2 * x) :=
        (shift x).unique ((hD.mul_const (2 * x)).congr_of_eventuallyEq
          (Eventually.of_forall fun t => chord t x))
      have hs : HasDerivAt (fun t => f t - f (-t)) (deriv f x + deriv f (-x)) x := by
        have hn := (hf (-x)).comp x (hasDerivAt_id' x).neg
        simpa only [Function.comp_def, mul_neg_one, sub_neg_eq_add] using (hf x).fun_sub hn
      have hsum := hs.unique ((((hasDerivAt_id' x).const_mul 2).const_mul
        (deriv f 0)).congr_of_eventuallyEq (Eventually.of_forall fun t => by
          simpa only [zero_add, zero_sub] using chord 0 t))
      linarith only [hdiff, hsum]
    refine ⟨D / 2, deriv f 0, f 0, fun x => ?_⟩
    have he := chord (x / 2) (x / 2)
    rw [show x / 2 + x / 2 = x by ring, sub_self, affine] at he
    linarith only [he]
  · rintro ⟨A, B, C, h⟩ x y hne
    rw [show f = fun t => A * t ^ 2 + B * t + C from funext h]
    have hd := (((hasDerivAt_pow 2 ((x + y) / 2)).const_mul A).fun_add
      ((hasDerivAt_id' ((x + y) / 2)).const_mul B)).add_const C
    apply hd.congr_deriv
    rw [eq_div_iff (sub_ne_zero.mpr hne)]
    norm_num <;> ring

abbrev MidpointMeanValueExactlyForQuadratics := exercise_7_6_17

end Bruckner.ElementaryRealAnalysis.Chapter07
