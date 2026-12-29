import OSearcoid.MetricSpaces.Chapter12.LongPaths
import OSearcoid.MetricSpaces.Chapter12.Minimizers
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter12
open Set Filter Real
open scoped Topology ENNReal NNReal InnerProductSpace

-- Measure the angle from the negative real axis, folding either half-plane upwards.
private def OnRay (z : ℂ) (a : ℝ) := z.re = -‖z‖ * cos a

private theorem rayHeight {z : ℂ} {a : ℝ} (ray : OnRay z a) (angle : a ∈ Icc 0 π) :
    |z.im| = ‖z‖ * sin a := by
  have positive := sin_nonneg_of_nonneg_of_le_pi angle.1 angle.2
  apply (sq_eq_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) positive)).mp
  have radius : ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  unfold OnRay at ray
  rw [ray] at radius
  rw [sq_abs]
  linear_combination -radius - ‖z‖ ^ 2 * sin_sq_add_cos_sq a

private theorem rayGap {z w : ℂ} {a b : ℝ} (first : OnRay z a) (last : OnRay w b)
    (left : a ∈ Icc 0 π) (right : b ∈ Icc 0 π) (hz : 1 < ‖z‖) (hw : 1 < ‖w‖) :
    sin (b-a) ≤ dist z w := by
  have dot : ⟪z,w⟫_ℝ ≤ ‖z‖ * ‖w‖ * cos (b-a) := by
    have heights := le_abs_self (w.im * z.im)
    rw [abs_mul, rayHeight last right, rayHeight first left] at heights
    unfold OnRay at first last
    rw [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, first, last, cos_sub]
    linear_combination heights
  have product : 1 ≤ ‖z‖ * ‖w‖ := one_le_mul_of_one_le_of_one_le hz.le hw.le
  have chord : 2 * (1 - cos (b-a)) ≤ dist z w ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real]
    nlinarith [sq_nonneg (‖z‖ - ‖w‖),
      mul_nonneg (sub_nonneg.mpr product) (sub_nonneg.mpr (cos_le_one (b-a)))]
  nlinarith [sin_sq_add_cos_sq (b-a), sq_nonneg (1 - cos (b-a)),
    show 0 ≤ dist z w from dist_nonneg]

private theorem tangentGap {z p : ℂ} (size : ‖p‖ = 2) (contact : ⟪p,z⟫_ℝ = ‖z‖) :
    √3 ≤ dist p z := by
  rw [dist_eq_norm]
  have square := norm_sub_sq_real p z
  rw [size, contact] at square
  nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_nonneg (‖z‖ - 1), norm_nonneg (p-z)]

private theorem exteriorPolygon (f : C(unitInterval, ℂ)) (start : f 0 = -2)
    (finish : f 1 = 2) (outside : ∀ t, 1 < ‖f t‖) (finite : PathLength f ≠ ∞)
    (n : ℕ) (h : ℝ) (positive : 0 < h) (total : (n : ℝ) * h = π/3) :
    π/3 + 2 * √3 - (π/3) * h^2 / 6 ≤ distanceRun f 1 := by
  let angle (j : ℕ) := π/3 + (j : ℝ) * h
  have angles (j : ℕ) (before : j ≤ n) : angle j ∈ Icc 0 π := by
    have bound := mul_le_mul_of_nonneg_right (show (j : ℝ) ≤ n by exact_mod_cast before) positive.le
    unfold angle
    exact ⟨by positivity, by linarith [pi_pos]⟩
  have cross (s : unitInterval) (a : ℝ) (below : (f s).re + ‖f s‖ * cos a ≤ 0) :
      ∃ t ≥ s, OnRay (f t) a := by
    let test := fun t => (f t).re + ‖f t‖ * cos a
    have above : 0 ≤ test 1 := by
      simp only [test, finish, Complex.re_ofNat, Complex.norm_two]
      linarith [neg_one_le_cos a]
    obtain ⟨t, between, hit⟩ := intermediate_value_Icc
      (show s ≤ (1 : unitInterval) from unitInterval.le_one')
      (show Continuous test by unfold test; fun_prop).continuousOn
      (show 0 ∈ Icc (test s) (test 1) from ⟨below, above⟩)
    unfold test at hit
    exact ⟨t, between.1, by unfold OnRay; linarith⟩
  -- The path may double back. Choose each next ray only after the preceding crossing.
  have reached (j : ℕ) (before : j ≤ n) :
      ∃ t, OnRay (f t) (angle j) ∧ √3 + j * sin h ≤ distanceRun f t := by
    induction j with
    | zero =>
      obtain ⟨t, order, ray⟩ := cross 0 (angle 0) (by norm_num [start, angle, cos_pi_div_three])
      have contact : ⟪f 0,f t⟫_ℝ = ‖f t‖ := by
        unfold OnRay at ray
        norm_num [angle, cos_pi_div_three] at ray
        norm_num [start, Complex.inner, Complex.mul_re]
        linarith
      have gap := tangentGap (p := f 0) (by norm_num [start]) contact
      have bound := runBound finite order
      rw [show distanceRun f 0 = 0 from variationOnFromTo.self _ _ _] at bound
      exact ⟨t, ray, by push_cast; linarith⟩
    | succ j previous =>
      have earlier := (Nat.le_succ j).trans before
      obtain ⟨s, ray, bound⟩ := previous earlier
      have step : angle (j+1) = angle j + h := by unfold angle; push_cast; ring
      have decreasing := cos_le_cos_of_nonneg_of_le_pi (angles j earlier).1
        (angles (j+1) before).2 (by linarith)
      obtain ⟨t, order, next⟩ := cross s (angle (j+1)) (by
        unfold OnRay at ray
        linarith [mul_le_mul_of_nonneg_left decreasing (norm_nonneg (f s))])
      have gap := rayGap ray next (angles j earlier) (angles (j+1) before) (outside s) (outside t)
      rw [step, add_sub_cancel_left] at gap
      exact ⟨t, next, by push_cast; linarith [runBound finite order]⟩
  obtain ⟨t, ray, estimate⟩ := reached n le_rfl
  have contact : ⟪f 1,f t⟫_ℝ = ‖f t‖ := by
    unfold OnRay at ray
    rw [show angle n = π - π/3 by unfold angle; linarith, cos_pi_sub, cos_pi_div_three] at ray
    norm_num [finish, Complex.inner, Complex.mul_re]
    linarith
  have gap := tangentGap (p := f 1) (by norm_num [finish]) contact
  rw [dist_comm] at gap
  have arc : π/3 - π/3 * h^2 / 6 ≤ n * sin h := by
    rw [← total]
    linear_combination (n : ℝ) * sin_ge_sub_cube positive.le
  linarith [runBound finite (show t ≤ (1 : unitInterval) from unitInterval.le_one')]

private theorem exteriorLower (f : C(unitInterval, ℂ)) (start : f 0 = -2)
    (finish : f 1 = 2) (outside : ∀ t, 1 < ‖f t‖) :
    ENNReal.ofReal (π/3 + 2 * √3) ≤ PathLength f := by
  by_cases finite : PathLength f ≠ ∞
  case neg => rw [not_ne_iff.mp finite]; exact le_top
  let h (n : ℕ) := π/3 * (1 / ((n : ℝ) + 1))
  have small : Tendsto h atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (π/3)
  have limit : Tendsto (fun n => π/3 + 2 * √3 - (π/3) * (h n)^2 / 6)
      atTop (𝓝 (π/3 + 2 * √3)) := by
    simpa using (tendsto_const_nhds (x := π/3 + 2 * √3)).sub
      (((small.pow 2).const_mul (π/3)).div_const 6)
  have bound : π/3 + 2 * √3 ≤ distanceRun f 1 := by
    apply le_of_tendsto limit
    refine Eventually.of_forall fun n => exteriorPolygon f start finish outside finite (n+1)
      (h n) (by unfold h; positivity) ?_
    unfold h
    push_cast
    field_simp
  exact (ENNReal.ofReal_le_ofReal bound).trans_eq (by
    rw [distanceRunEq]; exact ENNReal.ofReal_toReal finite)

-- A leg runs on its own time interval at speed at most r. Concatenation keeps this bound.
private def Leg (r : ℝ) (a b : ℂ) (duration : ℝ) :=
  0 ≤ duration ∧ ∃ g : ℝ → ℂ, g 0 = a ∧ g duration = b ∧
    (∀ t ∈ Icc 0 duration, 1 < ‖g t‖) ∧
    ∀ s t : ℝ, s ≤ t → dist (g s) (g t) ≤ r * (t-s)

private theorem Leg.reverse {r d : ℝ} {a b : ℂ} (leg : Leg r a b d) : Leg r b a d := by
  obtain ⟨positive, g, start, finish, outside, speed⟩ := leg
  refine ⟨positive, fun t => g (d-t), by simpa using finish, by simpa using start,
    fun t ht => outside _ ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩, ?_⟩
  intro s t order
  rw [dist_comm]
  simpa only [sub_sub_sub_cancel_left] using speed (d-t) (d-s) (by linarith)

private theorem Leg.append {r d e : ℝ} {a b c : ℂ} (first : Leg r a b d)
    (second : Leg r b c e) : Leg r a c (d+e) := by
  obtain ⟨hd, f, start, touch, outsideF, speedF⟩ := first
  obtain ⟨he, g, join, finish, outsideG, speedG⟩ := second
  let path (t : ℝ) := if t ≤ d then f t else g (t-d)
  have left (t : ℝ) (h : t ≤ d) : path t = f t := if_pos h
  have right (t : ℝ) (h : d ≤ t) : path t = g (t-d) := by
    rcases h.eq_or_lt with rfl | later
    · rw [left _ le_rfl, sub_self, touch, join]
    exact if_neg later.not_ge
  refine ⟨add_nonneg hd he, path, (left 0 hd).trans start, ?_, ?_, ?_⟩
  · rw [right _ (by linarith), add_sub_cancel_left, finish]
  · intro t ht
    rcases le_total t d with early | late
    · rw [left _ early]; exact outsideF _ ⟨ht.1, early⟩
    rw [right _ late]
    exact outsideG _ ⟨sub_nonneg.mpr late, by linarith [ht.2]⟩
  intro s t order
  by_cases early : t ≤ d
  · rw [left _ (order.trans early), left _ early]
    exact speedF s t order
  by_cases late : d ≤ s
  · rw [right _ late, right _ (late.trans order)]
    simpa only [sub_sub_sub_cancel_right] using speedG (s-d) (t-d) (by linarith)
  rw [left _ (le_of_not_ge late), right _ (le_of_not_ge early)]
  apply (dist_triangle _ b _).trans
  have firstBound := speedF s d (le_of_not_ge late)
  have secondBound := speedG 0 (t-d) (by linarith)
  rw [touch] at firstBound
  rw [join] at secondBound
  linarith

private theorem tangentLeg {r : ℝ} (larger : 1 < r) {z p : ℂ}
    (size : ‖z‖ = 2) (unit : ‖p‖ = 1) (contact : ⟪z,p⟫_ℝ = 1) :
    Leg r z (r • p) (√3) := by
  have pos : 0 < √3 := by positivity
  let v := r • p - z
  have length : ‖v‖ ≤ r * √3 := by
    have square := norm_sub_sq_real (r • p) z
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r), unit,
      real_inner_smul_left, real_inner_comm z p, contact, size] at square
    have bound : ‖v‖ ^ 2 ≤ (r * √3)^2 := by
      rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      unfold v
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) pos.le)).mp bound
  refine ⟨pos.le, fun t => z + (t / √3) • v, by simp,
    by simp [div_self pos.ne', v], ?_, ?_⟩
  · intro t ht
    rcases ht.1.eq_or_lt with zero | positive
    · simp [← zero, size]
    have projection := real_inner_le_norm (z + (t / √3) • v) p
    rw [inner_add_left, real_inner_smul_left, contact, unit, mul_one,
      show ⟪v,p⟫_ℝ = r-1 by
        unfold v
        rw [inner_sub_left, real_inner_smul_left,
          real_inner_self_eq_norm_sq, unit, contact]; ring] at projection
    exact lt_of_lt_of_le (lt_add_of_pos_right _ (mul_pos (div_pos positive pos)
      (sub_pos.mpr larger))) projection
  intro s t order
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, ← sub_div,
    norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos pos, abs_of_nonpos (sub_nonpos.mpr order)]
  calc
    _ ≤ (-(s-t) / √3) * (r * √3) :=
      mul_le_mul_of_nonneg_left length (div_nonneg (by linarith) pos.le)
    _ = _ := by field_simp; ring

private def circlePoint (a : ℝ) := Complex.exp (Complex.I * (a : ℂ))

private theorem circleUnit (a : ℝ) : ‖circlePoint a‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

private theorem circleDistance (a b : ℝ) : ‖circlePoint a - circlePoint b‖ ≤ |a-b| := by
  have factor : circlePoint a - circlePoint b = circlePoint b * (circlePoint (a-b) - 1) := by
    unfold circlePoint
    rw [Complex.ofReal_sub, mul_sub Complex.I, mul_sub, mul_one, ← Complex.exp_add,
      add_comm _ (_ - _), sub_add_cancel]
  rw [factor, norm_mul, circleUnit, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem exteriorRoute {r : ℝ} (larger : 1 < r) :
    Leg r (-2) 2 (π/3 + 2 * √3) := by
  let a := π - π/3
  let b := π/3
  have coord (x : ℝ) : (circlePoint x).re = cos x := by
    rw [circlePoint, mul_comm, Complex.exp_ofReal_mul_I_re]
  have first : Leg r (-2) (r • circlePoint a) (√3) := by
    apply tangentLeg (z := -2) larger (by norm_num) (circleUnit a)
    norm_num [Complex.inner, Complex.mul_re, coord, a, cos_pi_sub, cos_pi_div_three]
  have last : Leg r 2 (r • circlePoint b) (√3) := by
    apply tangentLeg (z := 2) larger (by norm_num) (circleUnit b)
    norm_num [Complex.inner, Complex.mul_re, coord, b, cos_pi_div_three]
  have arc : Leg r (r • circlePoint a) (r • circlePoint b) (π/3) := by
    refine ⟨by positivity, fun t => r • circlePoint (a-t), by simp,
      by simp only [show a - π/3 = b by unfold a b; ring], ?_, ?_⟩
    · intro t _
      rwa [norm_smul, circleUnit, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r)]
    intro s t order
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r)]
    apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ r)
    simpa only [sub_sub_sub_cancel_left, abs_of_nonneg (sub_nonneg.mpr order)] using
      circleDistance (a-s) (a-t)
  rw [show π/3 + 2 * √3 = √3 + π/3 + √3 by ring]
  exact (first.append arc).append last.reverse

theorem example_12_9_4_infimum :
    pathInfimum (X := {z : ℂ // 1 < ‖z‖}) ⟨-2, by norm_num⟩ ⟨2, by norm_num⟩ =
      ENNReal.ofReal (π/3 + 2 * √3) := by
  apply le_antisymm
  · let L := π/3 + 2 * √3
    have positive : 0 < L := by unfold L; positivity
    have limit : Tendsto (fun r : ℝ => r * L) (𝓝[>] 1) (𝓝 L) := by
      have approach : Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [one_mul] using approach.mul_const L
    apply ge_of_tendsto (ENNReal.tendsto_ofReal limit)
    filter_upwards [self_mem_nhdsWithin] with r (larger : 1 < r)
    obtain ⟨_, g, start, finish, outside, speed⟩ := exteriorRoute larger
    let f (t : unitInterval) : {z : ℂ // 1 < ‖z‖} :=
      ⟨g (L * t.val), outside _ ⟨mul_nonneg positive.le t.property.1,
        mul_le_of_le_one_right positive.le t.property.2⟩⟩
    let k : ℝ≥0 := ⟨r * L, mul_nonneg (by linarith) positive.le⟩
    have estimate (t u : unitInterval) (order : t ≤ u) : dist (f t) (f u) ≤ k * dist t u := by
      change dist (g (L * t.val)) (g (L * u.val)) ≤ r * L * dist t.val u.val
      rw [dist_comm t.val, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show t.val ≤ u.val from order))]
      exact (speed _ _ (mul_le_mul_of_nonneg_left (show t.val ≤ u.val from order) positive.le)).trans_eq
        (by ring)
    have lipschitz : LipschitzWith k f := by
      apply LipschitzWith.of_dist_le_mul
      intro t u
      rcases le_total t u with order | order
      · exact estimate t u order
      rw [dist_comm, dist_comm t]
      exact estimate u t order
    refine (pathLowerBound (f := ⟨f, lipschitz.continuous⟩) ?_ ?_).trans ?_
    · apply Subtype.ext
      change g (L * (0 : unitInterval).val) = -2
      simpa using start
    · apply Subtype.ext
      change g (L * (1 : unitInterval).val) = 2
      simpa [L] using finish
    have bound := exercise_12_15 lipschitz 1
    rw [Set.Icc.coe_one, mul_one] at bound
    exact bound
  refine le_iInf fun f => le_iInf fun start => le_iInf fun finish => ?_
  exact exteriorLower ⟨fun t => (f t).val, continuous_subtype_val.comp f.continuous⟩
    (congrArg Subtype.val start) (congrArg Subtype.val finish) (fun t => (f t).property)
abbrev SharpInfimumForPathsOutsideTheClosedUnitDisc := example_12_9_4_infimum

end OSearcoid.MetricSpaces.Chapter12
