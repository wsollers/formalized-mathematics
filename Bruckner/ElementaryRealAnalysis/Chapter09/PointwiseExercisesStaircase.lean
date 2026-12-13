import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Figure 9.3 and Exercises 9.2.8–9. Normalize the square to side one.
The parameter is the average of the coordinates. Each tooth runs first
right and then up. Coordinate pairs suffice for limits and tangents, but
lengths use the Euclidean metric, not the product's maximum metric. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter
open scoped Topology

noncomputable section

abbrev p568_l10 (n : ℕ) (t : ℝ) : ℝ × ℝ :=
  let r := (n : ℝ) + 1
  let u := Int.fract (t * r)
  let d := min u (1 - u) / r
  (t + d, t - d)

abbrev LuzinSaw := p568_l10

private theorem foldedFraction {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    min (Int.fract u) (1 - Int.fract u) = min u (1 - u) := by
  rcases hu.2.eq_or_lt with he | hl
  · subst u
    norm_num
  rw [Int.fract_eq_self.mpr ⟨hu.1, hl⟩]

/-- For `k = 0,…,n` these are precisely the two legs of tooth `k`.
The formula extends periodically along the diagonal beyond the square. -/
theorem figure_9_3 (n k : ℕ) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    let r := (n : ℝ) + 1
    LuzinSaw n (((k : ℝ) + u / 2) / r) = (((k : ℝ) + u) / r, k / r) ∧
    LuzinSaw n (((k : ℝ) + (1 + u) / 2) / r) = (((k : ℝ) + 1) / r, ((k : ℝ) + u) / r) := by
  have hr : (n : ℝ) + 1 ≠ 0 := by positivity
  obtain ⟨h₀, h₁⟩ := hu
  dsimp only [LuzinSaw, p568_l10]
  constructor
  · have hh : u / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [div_mul_cancel₀ _ hr, Int.fract_natCast_add, foldedFraction hh,
      min_eq_left (show u / 2 ≤ 1 - u / 2 by linarith)]
    apply Prod.ext <;> dsimp <;> ring
  · have hh : (1 + u) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rw [div_mul_cancel₀ _ hr, Int.fract_natCast_add, foldedFraction hh,
      min_eq_right (show 1 - (1 + u) / 2 ≤ (1 + u) / 2 by linarith)]
    apply Prod.ext <;> dsimp <;> ring

abbrev HorizontalAndVerticalLegsOfLuzinSaw := figure_9_3

private theorem sawInitialVelocity (n : ℕ) :
    HasDerivWithinAt (LuzinSaw n) (2, 0) (Icc 0 1) 0 := by
  have hd : HasDerivAt (fun t : ℝ => (2 * t, (0 : ℝ))) (2, 0) 0 := by
    simpa only [mul_one] using
      (((hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
  refine hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (left_mem_Icc.mpr zero_le_one)
  let r := (n : ℝ) + 1
  have hr : 0 < r := by unfold r; positivity
  have hδ : 0 < 1 / (2 * r) := by positivity
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
    with t ht hsmall
  have hu : 2 * t * r ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (mul_nonneg zero_le_two ht.1) hr.le, by
      have h := (lt_div_iff₀ (by positivity : 0 < 2 * r)).mp hsmall
      linarith⟩
  have h := (figure_9_3 n 0 (2 * t * r) hu).1
  simpa only [Nat.cast_zero, zero_add, zero_div, show 2 * t * r / 2 = t * r by ring,
    mul_div_cancel_right₀ _ hr.ne', r] using h

/-- Even uniform convergence to the diagonal does not justify passing the
horizontal tangent at the initial point through the limit. -/
theorem exercise_9_2_8 :
    TendstoUniformlyOn LuzinSaw (fun t => (t, t)) atTop (Icc 0 1) ∧
    (∀ t : ℝ, HasDerivAt (fun s : ℝ => (s, s)) (1, 1) t) ∧
    (∀ n, HasDerivWithinAt (LuzinSaw n) (2, 0) (Icc 0 1) 0) ∧
    ¬ Tendsto (fun n => derivWithin (LuzinSaw n) (Icc 0 1) 0) atTop
      (𝓝 (derivWithin (fun t : ℝ => (t, t)) (Icc 0 1) 0)) := by
  have hd (t : ℝ) := (hasDerivAt_id' t).prodMk (hasDerivAt_id' t)
  refine ⟨Metric.tendstoUniformlyOn_iff.mpr ?_, hd, sawInitialVelocity, ?_⟩
  · intro ε hε
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hε)] with n hn
    intro t _
    let r := (n : ℝ) + 1
    let u := Int.fract (t * r)
    let d := min u (1 - u) / r
    have hr : 0 < r := by unfold r; positivity
    have hu : u < 1 := Int.fract_lt_one _
    have hd₀ : 0 ≤ d := div_nonneg
      (le_min (Int.fract_nonneg _) (sub_nonneg.mpr hu.le)) hr.le
    have hd₁ : d < ε := (div_le_div_of_nonneg_right
      ((min_le_left u (1 - u)).trans hu.le) hr.le).trans_lt hn
    rw [Prod.dist_eq]
    change max (dist t (t + d)) (dist t (t - d)) < ε
    rw [Real.dist_eq, Real.dist_eq, show t - (t + d) = -d by ring,
      sub_sub_cancel, abs_neg, abs_of_nonneg hd₀, max_self]
    exact hd₁
  intro h
  have hu := uniqueDiffOn_Icc_zero_one 0 (left_mem_Icc.mpr zero_le_one)
  rw [(hd 0).hasDerivWithinAt.derivWithin hu] at h
  have ht : Tendsto (fun n => derivWithin (LuzinSaw n) (Icc 0 1) 0) atTop (𝓝 (2, 0)) :=
    tendsto_const_nhds.congr fun n => ((sawInitialVelocity n).derivWithin hu).symm
  have he := congrArg Prod.snd (tendsto_nhds_unique ht h)
  exact zero_ne_one he

abbrev DiagonalLimitDoesNotInheritTheSawTangents := exercise_9_2_8

abbrev SawPlanePoint (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[p.1, p.2]

private theorem sawChord (x y u v : ℝ) :
    dist (SawPlanePoint (x, y)) (SawPlanePoint (u, v)) =
      Real.sqrt ((x - u) ^ 2 + (y - v) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [SawPlanePoint, PiLp.toLp_apply, Real.dist_eq, sq_abs]

/-- Sum the Euclidean lengths of the two straight legs exhibited in Figure 9.3. -/
abbrev p568_l17 (n : ℕ) : ℝ :=
  let r := (n : ℝ) + 1
  let P := fun t => SawPlanePoint (LuzinSaw n t)
  ∑ k ∈ Finset.range (n + 1),
    (dist (P (((k : ℝ) + 1 / 2) / r)) (P (k / r)) +
     dist (P (((k : ℝ) + 1) / r)) (P (((k : ℝ) + 1 / 2) / r)))

abbrev LuzinSawLength := p568_l17

theorem exercise_9_2_9 :
    (∀ n, LuzinSawLength n = 2) ∧
    dist (SawPlanePoint (1, 1)) (SawPlanePoint (0, 0)) = Real.sqrt 2 ∧
    Real.sqrt 2 < 2 ∧ ¬ Tendsto LuzinSawLength atTop (𝓝 (Real.sqrt 2)) := by
  have hl (n : ℕ) : LuzinSawLength n = 2 := by
    let r := (n : ℝ) + 1
    have hr : 0 < r := by unfold r; positivity
    have hseg (k : ℕ) :
        let P := fun t => SawPlanePoint (LuzinSaw n t)
        dist (P (((k : ℝ) + 1 / 2) / r)) (P (k / r)) +
          dist (P (((k : ℝ) + 1) / r)) (P (((k : ℝ) + 1 / 2) / r)) = 2 / r := by
      have h₀ : LuzinSaw n (k / r) = (k / r, k / r) := by
        simpa only [zero_div, add_zero] using (figure_9_3 n k 0 (left_mem_Icc.mpr zero_le_one)).1
      have hm : LuzinSaw n (((k : ℝ) + 1 / 2) / r) = (((k : ℝ) + 1) / r, k / r) :=
        (figure_9_3 n k 1 (right_mem_Icc.mpr zero_le_one)).1
      have h₁ : LuzinSaw n (((k : ℝ) + 1) / r) = (((k : ℝ) + 1) / r, ((k : ℝ) + 1) / r) := by
        simpa only [show (1 + 1 : ℝ) / 2 = 1 by norm_num] using
          (figure_9_3 n k 1 (right_mem_Icc.mpr zero_le_one)).2
      dsimp only
      rw [h₀, hm, h₁, sawChord, sawChord]
      have hw : ((k : ℝ) + 1) / r - k / r = 1 / r := by ring
      simp only [hw, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero, zero_add,
        Real.sqrt_sq (by positivity : 0 ≤ 1 / r)]
      ring
    calc
      LuzinSawLength n = ∑ _k ∈ Finset.range (n + 1), 2 / r :=
        Finset.sum_congr rfl fun k _ => hseg k
      _ = 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        exact mul_div_cancel₀ _ hr.ne'
  have hlt : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨hl, by rw [sawChord]; norm_num, hlt, ?_⟩
  intro ht
  exact hlt.ne (tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n => (hl n).symm))

abbrev StaircaseLengthsDoNotConvergeToTheDiagonalLength := exercise_9_2_9

end

end Bruckner.ElementaryRealAnalysis.Chapter09
