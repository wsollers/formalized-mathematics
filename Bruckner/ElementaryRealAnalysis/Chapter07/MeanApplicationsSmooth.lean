import Bruckner.ElementaryRealAnalysis.Chapter07.MeanApplications
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Tactic.FieldSimp

/-! Exercise 7.6.18 uses a special notion of smoothness, not `ContDiff`.
With the printed squared denominator the limit is the second derivative. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

def exercise_7_6_18_definition (f : ℝ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun h => (f (x + h) + f (x - h) - 2 * f x) / h ^ 2) (𝓝[≠] 0) (𝓝 0)

abbrev SymmetricSmoothAt := exercise_7_6_18_definition

theorem exercise_7_6_18_discontinuous :
    ∃ f : ℝ → ℝ, (∀ x, SymmetricSmoothAt f x) ∧ ¬ ContinuousAt f 0 := by
  let f := fun t : ℝ => if t < 0 then (-1 : ℝ) else if 0 < t then 1 else 0
  have hn {t : ℝ} (ht : t < 0) : f t = -1 := if_pos ht
  have hp {t : ℝ} (ht : 0 < t) : f t = 1 := by simp [f, ht, ht.not_gt]
  have hz : f 0 = 0 := by simp [f]
  refine ⟨f, fun x => ?_, ?_⟩
  · have he : ∀ᶠ h in 𝓝 (0 : ℝ), f (x + h) + f (x - h) - 2 * f x = 0 := by
      rcases lt_trichotomy x 0 with hneg | rfl | hpos
      · filter_upwards [Ioo_mem_nhds hneg (neg_pos.mpr hneg)] with h hh
        rw [hn (show x + h < 0 by linarith [hh.2]), hn (show x - h < 0 by linarith [hh.1]),
          hn hneg]
        ring
      · apply Eventually.of_forall
        intro h
        rw [zero_add, zero_sub, hz]
        rcases lt_trichotomy h 0 with hlt | rfl | hgt
        · rw [hn hlt, hp (neg_pos.mpr hlt)]; ring
        · simp [hz]
        · rw [hp hgt, hn (neg_lt_zero.mpr hgt)]; ring
      · filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hpos) hpos] with h hh
        rw [hp (show 0 < x + h by linarith [hh.1]), hp (show 0 < x - h by linarith [hh.2]),
          hp hpos]
        ring
    unfold SymmetricSmoothAt exercise_7_6_18_definition
    apply tendsto_const_nhds.congr'
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with h hh
    rw [hh, zero_div]
  · intro hc
    have hr : Tendsto f (𝓝[>] 0) (𝓝 1) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ h => (hp h).symm)
    have he := tendsto_nhds_unique hr (hc.tendsto.mono_left nhdsWithin_le_nhds)
    exact one_ne_zero (he.trans hz)

abbrev SymmetricSmoothEverywhereButDiscontinuousAtZero := exercise_7_6_18_discontinuous

variable {f : ℝ → ℝ} {x h A : ℝ}

theorem note_194 (hne : h ≠ 0) (hd : ∀ t : ℝ, |t - x| ≤ |h| → DifferentiableAt ℝ f t) :
    ∃ u v, u ≠ x ∧ v ≠ x ∧ |u - x| ≤ |h| ∧ |v - x| ≤ |h| ∧
      f (x + h) - f x = h * deriv f u ∧ f (x - h) - f x = -h * deriv f v ∧
      f (x + h) + f (x - h) - 2 * f x = h * (deriv f u - deriv f v) := by
  have step (t : ℝ) (ht : |t - x| = |h|) :
      ∃ u, u ≠ x ∧ |u - x| ≤ |h| ∧ f t - f x = (t - x) * deriv f u := by
    have hxt : x ≠ t := by
      rintro rfl
      exact hne (abs_eq_zero.mp (by simpa using ht.symm))
    have hb {y : ℝ} (hy : y ∈ Icc (min x t) (max x t)) : |y - x| ≤ |h| :=
      (abs_sub_left_of_mem_uIcc (a := x) (b := t) hy).trans_eq ht
    have hd' : DifferentiableOn ℝ f (Icc (min x t) (max x t)) :=
      fun y hy => (hd y (hb hy)).differentiableWithinAt
    obtain ⟨u, hu, he⟩ := MeanApplications.chord hd'.continuousOn
      (hd'.mono Ioo_subset_Icc_self)
      (show x ∈ Icc _ _ from ⟨min_le_left _ _, le_max_left _ _⟩)
      (show t ∈ Icc _ _ from ⟨min_le_right _ _, le_max_right _ _⟩) hxt
    refine ⟨u, ?_, hb (Ioo_subset_Icc_self hu), ?_⟩
    · rcases le_total x t with hle | hle
      · exact ((min_eq_left hle).symm.trans_lt hu.1).ne'
      · exact (hu.2.trans_eq (max_eq_left hle)).ne
    · rw [he, slope_def_field, mul_div_cancel₀ _ (sub_ne_zero.mpr hxt.symm)]
  obtain ⟨u, hu, hu', eu⟩ := step (x + h) (by rw [add_sub_cancel_left])
  obtain ⟨v, hv, hv', ev⟩ := step (x - h) (by rw [sub_right_comm, sub_self, zero_sub, abs_neg])
  rw [add_sub_cancel_left] at eu
  rw [sub_right_comm, sub_self, zero_sub] at ev
  exact ⟨u, v, hu, hv, hu', hv', eu, ev, by linarith only [eu, ev]⟩

abbrev SeparateMeanValuesForSymmetricIncrements := @note_194

theorem exercise_7_6_18_limit (hf : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t)
    (hd : HasDerivAt (deriv f) A x) :
    Tendsto (fun h => (f (x + h) + f (x - h) - 2 * f x) / h ^ 2) (𝓝[≠] 0) (𝓝 A) := by
  -- Remove the quadratic term before applying the two mean value estimates.
  let g := fun t => f t - A / 2 * (t - x) ^ 2
  have hg (t : ℝ) (ht : DifferentiableAt ℝ f t) :
      HasDerivAt g (deriv f t - A * (t - x)) t := by
    exact (ht.hasDerivAt.sub ((((hasDerivAt_id' t).sub_const x).fun_pow 2).const_mul
      (A / 2))).congr_deriv (by norm_num <;> ring)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlim := (p419_l15 _ _ _).mp hd
  have he := Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hgood⟩ := Metric.eventually_nhds_iff.mp
    (hf.and (eventually_nhdsWithin_iff.mp he))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)] with h hn hh
  have hne : h ≠ 0 := hn
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
  have near {t : ℝ} (ht : |t - x| ≤ |h|) : dist t x < δ := by
    rw [Real.dist_eq]; exact ht.trans_lt hh
  have small (t : ℝ) (hne' : t ≠ x) (ht : |t - x| ≤ |h|) :
      |deriv g t - deriv f x| < ε / 2 * |h| := by
    obtain ⟨htd, hq⟩ := hgood (near ht)
    have hq' := hq hne'
    rw [Real.dist_eq] at hq'
    have heq : deriv g t - deriv f x =
        ((deriv f t - deriv f x) / (t - x) - A) * (t - x) := by
      rw [(hg t htd).deriv, sub_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hne')]
      ring
    rw [heq, abs_mul]
    exact (mul_lt_mul_of_pos_right hq' (abs_pos.mpr (sub_ne_zero.mpr hne'))).trans_le
      (mul_le_mul_of_nonneg_left ht (half_pos hε).le)
  obtain ⟨u, v, hu, hv, hu', hv', _, _, huv⟩ := note_194 (x := x) (f := g) hne
    (fun t ht => (hg t (hgood (near ht)).1).differentiableAt)
  have heq : (f (x + h) + f (x - h) - 2 * f x) / h ^ 2 - A =
      (deriv g u - deriv g v) / h := by
    change f (x + h) - A / 2 * (x + h - x) ^ 2 + (f (x - h) - A / 2 * (x - h - x) ^ 2) -
      2 * (f x - A / 2 * (x - x) ^ 2) = h * (deriv g u - deriv g v) at huv
    field_simp
    linarith only [huv]
  rw [Real.dist_eq, heq, abs_div, div_lt_iff₀ (abs_pos.mpr hne)]
  have htriangle := abs_sub_le (deriv g u) (deriv f x) (deriv g v)
  rw [abs_sub_comm (deriv f x) (deriv g v)] at htriangle
  linarith only [htriangle, small u hu hu', small v hv hv']

abbrev SymmetricSecondQuotientTendsToSecondDerivative := @exercise_7_6_18_limit

theorem exercise_7_6_18_corrected (hf : ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t)
    (hd : DifferentiableAt ℝ (deriv f) x) :
    SymmetricSmoothAt f x ↔ deriv (deriv f) x = 0 := by
  have hl := exercise_7_6_18_limit hf hd.hasDerivAt
  exact ⟨fun hs => tendsto_nhds_unique hl hs, fun he => by rw [he] at hl; exact hl⟩

abbrev SymmetricSmoothIffSecondDerivativeVanishes := @exercise_7_6_18_corrected

theorem exercise_7_6_18_counterexample :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
      Continuous (deriv (deriv f)) ∧ ∀ x, ¬ SymmetricSmoothAt f x := by
  let f : ℝ → ℝ := fun x => x ^ 2
  have hf : Differentiable ℝ f := fun x => (example_7_2 x).2.differentiableAt
  have he : deriv f = fun x => 2 * x := funext fun x => (example_7_2 x).2.deriv
  have hd (x : ℝ) : HasDerivAt (deriv f) 2 x := by
    rw [he]
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 : ℝ)
  have hc : deriv (deriv f) = fun _ => 2 := funext fun x => (hd x).deriv
  refine ⟨f, hf, fun x => (hd x).differentiableAt, by rw [hc]; exact continuous_const, ?_⟩
  intro x hs
  have hz := (exercise_7_6_18_corrected (Eventually.of_forall hf) (hd x).differentiableAt).mp hs
  rw [hc] at hz
  norm_num at hz

abbrev ContinuousSecondDerivativeDoesNotImplySymmetricSmoothness := exercise_7_6_18_counterexample

end Bruckner.ElementaryRealAnalysis.Chapter07
