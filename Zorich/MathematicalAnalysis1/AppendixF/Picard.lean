import Zorich.MathematicalAnalysis1.AppendixF.Principle
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Zorich.MathematicalAnalysis1.AppendixF
noncomputable section
open Function Filter Topology Set Metric ODE MeasureTheory
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : ℝ → E → E} {a b t₀ : ℝ} {y₀ : E}

abbrev equation_f_7 := @ODE.picard
abbrev PicardIntegralOperator := @equation_f_7

theorem example_f_1 (ht : t₀ ∈ Icc a b) {s : Set E}
    (hf : ContinuousOn (uncurry f) (Icc a b ×ˢ s))
    {y : ℝ → E} (cy : ContinuousOn y (Icc a b)) (my : MapsTo y (Icc a b) s) :
    (y t₀ = y₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt y (f t (y t)) (Icc a b) t) ↔
      EqOn y (picard f t₀ y₀ y) (Icc a b) := by
  constructor
  · rintro ⟨rfl, d⟩ t h
    have sub := uIcc_subset_Icc ht h
    exact (picard_eq_of_hasDerivAt (hf.mono (prod_mono sub (Subset.refl _)))
      (fun u hu => (d u (sub hu)).mono sub) (fun _ hu => my (sub hu))).symm
  · intro h
    exact ⟨(h ht).trans picard_apply₀, fun t ht' =>
      (hasDerivWithinAt_picard_Icc ht hf cy my y₀ ht').congr h (h ht')⟩
abbrev InitialValueIffPicardFixedCurve := @example_f_1

def equation_f_8 := picard (fun _ (y : ℝ) => y) 0 1
abbrev ExponentialPicardStep := @equation_f_8

def approxExp (n : ℕ) := equation_f_8^[n] (fun _ => 0)

theorem p610_l04_corrected (n : ℕ) (x : ℝ) :
    approxExp n x = ∑ i ∈ Finset.range n, x^i / (i.factorial : ℝ) := by
  induction n generalizing x with
  | zero => simp [approxExp]
  | succ n ih =>
    rw [show approxExp (n+1) = equation_f_8 (approxExp n) from iterate_succ_apply' _ _ _]
    change 1 + (∫ t in (0:ℝ)..x, approxExp n t) = _
    simp_rw [ih]
    rw [intervalIntegral.integral_finsetSum
      (f := fun i t => t^i / (i.factorial : ℝ))
      (fun i _ => (show Continuous (fun t : ℝ => t^i / (i.factorial : ℝ)) by
        fun_prop).intervalIntegrable _ _), Finset.sum_range_succ', add_comm]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero i),
      sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
abbrev PicardTruncationThroughPredecessor := @p610_l04_corrected

theorem p609_l44 (x : ℝ) :
    approxExp 0 x = 0 ∧ approxExp 1 x = 1 ∧ approxExp 2 x = 1+x ∧
    approxExp 3 x = 1+x+x^2/2 := by
  norm_num [p610_l04_corrected, Finset.sum_range_succ, Nat.factorial]
abbrev FirstThreePicardPolynomials := @p609_l44

theorem p610_l04_obstruction :
    approxExp 1 1 ≠ ∑ i ∈ Finset.range (1+1), (1:ℝ)^i / (i.factorial : ℝ) := by
  rw [(p609_l44 1).2.1]
  norm_num [Finset.sum_range_succ]
abbrev FirstStepHasNoLinearTerm := @p610_l04_obstruction

theorem p610_l08 (x : ℝ) :
    Tendsto (fun n => approxExp n x) atTop (𝓝 (Real.exp x)) ∧
      equation_f_8 Real.exp x = Real.exp x := by
  constructor
  · simp_rw [p610_l04_corrected, Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat
  · change 1 + (∫ t in (0:ℝ)..x, Real.exp t) = _
    rw [integral_exp, Real.exp_zero]; ring
abbrev ExponentialLimitAndFixedPoint := @p610_l08

theorem problem_f_3_obstruction :
    let g := fun (t _ : ℝ) => t⁻¹
    (∀ t y z, ‖g t y - g t z‖ ≤ 0 * ‖y-z‖) ∧
    ∀ t : ℝ, t ≠ 0 → ∀ y : ℝ → ℝ,
      ¬ IntervalIntegrable (fun u => g u (y u)) volume 0 t := by
  intro g
  refine ⟨by simp [g], fun t ht y => ?_⟩
  exact fun h => (intervalIntegrable_inv_iff.mp h).elim (Ne.symm ht)
    (fun e => e left_mem_uIcc)
abbrev StateLipschitzDoesNotControlTime := @problem_f_3_obstruction

-- On a sufficiently short interval the first iterate itself contracts.
theorem p610_l14 {u : Icc a b} {A L K : ℝ≥0}
    (h : IsPicardLindelof f u y₀ A 0 L K)
    (small : K * max (b-u.val) (u.val-a) < 1) :
    let G := FunSpace.next h (x := y₀) (mem_closedBall_self (by simp))
    ∃ y : FunSpace u y₀ 0 L, IsFixedPt G y ∧ (∀ z, IsFixedPt G z → z = y) ∧
      (∀ z, Tendsto (fun n : ℕ => G^[n] z) atTop (𝓝 y)) ∧
      y.compProj u = y₀ ∧ ∀ t ∈ Icc a b,
        HasDerivWithinAt y.compProj (f t (y.compProj t)) (Icc a b) t := by
  intro G
  have nonneg : 0 ≤ max (b-u.val) (u.val-a) := le_max_of_le_left (sub_nonneg.mpr u.property.2)
  have hx : y₀ ∈ closedBall y₀ (↑(0:ℝ≥0) : ℝ) := mem_closedBall_self (by simp)
  have c : ContractingWith ⟨(K:ℝ) * max (b-u.val) (u.val-a), by positivity⟩ G := by
    refine ⟨small, LipschitzWith.of_dist_le_mul fun α β => ?_⟩
    change dist (G α) (G β) ≤ (K:ℝ) * max (b-u.val) (u.val-a) * dist α β
    simpa [G] using FunSpace.dist_iterate_next_iterate_next_le h hx α β 1
  obtain ⟨y, fix, uniq, conv⟩ := ExaminationTopics.topic_2_1_24 c
  refine ⟨y, fix, uniq, fun z => (conv z).1, ?_⟩
  apply (example_f_1 u.property h.continuousOn_uncurry y.continuous_compProj.continuousOn
    (fun _ _ => y.compProj_mem_closedBall h.mul_max_le)).mpr
  intro t ht
  rw [FunSpace.compProj_of_mem ht]
  exact (FunSpace.isFixedPt_next_iff h hx).mp fix ⟨t,ht⟩
abbrev ShortIntervalPicardConvergence := @p610_l14

theorem problem_f_3_corrected (t : ℝ) (y : E) (K : ℝ≥0)
    (c : ∀ z, Continuous (fun s => f s z))
    (lip : ∀ s z w, ‖f s z - f s w‖ ≤ K * ‖z-w‖) :
    ∃ (d : ℝ) (hd : 0 < d) (L : ℝ≥0),
      let u : Icc (t-d) (t+d) := ⟨t, by constructor <;> linarith⟩
      ∃ h : IsPicardLindelof f u y 1 0 L K,
        let G := FunSpace.next h (x := y) (mem_closedBall_self (by simp))
        ∃ z : FunSpace u y 0 L, IsFixedPt G z ∧ (∀ w, IsFixedPt G w → w = z) ∧
          (∀ w, Tendsto (fun n : ℕ => G^[n] w) atTop (𝓝 z)) ∧
          z.compProj t = y ∧ ∀ s ∈ Icc (t-d) (t+d),
            HasDerivWithinAt z.compProj (f s (z.compProj s)) (Icc (t-d) (t+d)) s := by
  let L : ℝ≥0 := ⟨(K:ℝ) + (‖f t y‖+1), by positivity⟩
  have near : ∀ᶠ d : ℝ in 𝓝 (0:ℝ), (L:ℝ)*d < 1 ∧ (K:ℝ)*d < 1 := by
    exact ((continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (show (L:ℝ)*0 < 1 by simp))).and
      ((continuous_const.mul continuous_id).continuousAt.eventually
      (gt_mem_nhds (show (K:ℝ)*0 < 1 by simp)))
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp
    ((c y).norm.continuousAt.eventually (gt_mem_nhds (lt_add_one (‖f t y‖))))
  obtain ⟨d, ⟨⟨hL, hK⟩, dr⟩, hd⟩ := (((near.and (gt_mem_nhds hr)).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0))).exists
  change 0 < d at hd
  let u : Icc (t-d) (t+d) := ⟨t, by constructor <;> linarith⟩
  have width : max (t+d-u.val) (u.val-(t-d)) = d := by simp [u]
  have h : IsPicardLindelof f u y 1 0 L K := by
    refine ⟨fun s _ => LipschitzOnWith.of_dist_le_mul (fun z _ w _ => by
      simpa only [dist_eq_norm] using lip s z w), fun z _ => (c z).continuousOn, ?_, ?_⟩
    · intro s hs z hz
      have p : ‖f s y‖ < ‖f t y‖ + 1 := sub (show s ∈ ball t r by
        rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1,hs.2])
      have hz' : ‖z-y‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hz
      calc
        _ ≤ ‖f s z - f s y‖ + ‖f s y‖ := norm_le_norm_sub_add _ _
        _ ≤ (K:ℝ) * 1 + (‖f t y‖ + 1) :=
          add_le_add ((lip s z y).trans (mul_le_mul_of_nonneg_left hz' K.coe_nonneg)) p.le
        _ = (L:ℝ) := by change _ = (K:ℝ) + (‖f t y‖ + 1); ring
    · rw [width]; simpa using hL.le
  exact ⟨d, hd, L, h, p610_l14 h (by rw [width]; exact hK)⟩
abbrev LocalPicardByTimeContinuity := @problem_f_3_corrected

end
end Zorich.MathematicalAnalysis1.AppendixF
