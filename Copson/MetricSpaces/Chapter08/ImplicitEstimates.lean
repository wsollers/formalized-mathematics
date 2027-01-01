import Copson.MetricSpaces.Chapter08.Implicit
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
open Set Metric Filter Topology Function
namespace Copson.MetricSpaces.Chapter08

variable {m n : ℕ} {F : ImplicitSystem m n} {S : Set (StateVector m × StateVector n)}

def p139_l33 (x y : StateVector n) (r : ℕ) : StateVector n :=
  WithLp.toLp 2 fun i => if i.val < r then x i else y i
abbrev MixedState := @p139_l33

theorem p139_l30 (F : ImplicitSystem m n) (t : StateVector m) (x y : StateVector n) (i : Fin n) :
    ImplicitIteration F y t i - ImplicitIteration F x t i =
      y i - x i - ∑ r ∈ Finset.range n,
        (F (t, MixedState x y r) i - F (t, MixedState x y (r+1)) i) := by
  let component := fun r => F (t, MixedState x y r) i
  have telescopes (k : ℕ) :
      ∑ r ∈ Finset.range k, (component r-component (r+1)) = component 0-component k := by
    induction k with
    | zero => simp
    | succ k previous => rw [Finset.sum_range_succ, previous]; ring
  have start : MixedState x y 0 = y := by ext j; simp [MixedState, p139_l33]
  have finish : MixedState x y n = x := by ext j; simp [MixedState, p139_l33, j.isLt]
  rw [telescopes n]
  simp [component, start, finish, ImplicitIteration, p139_l26]
  <;> ring
abbrev ComponentTelescoping := @p139_l30

theorem p140_l03 (g : ℝ → ℝ) {x y : ℝ} (regular : ContinuousOn g (uIcc x y))
    (smooth : DifferentiableOn ℝ g (uIoo x y)) :
    ∃ z ∈ uIcc x y, g y - g x = (y-x)*deriv g z := by
  rcases lt_trichotomy x y with less | rfl | greater
  · rw [uIcc_of_le less.le] at regular ⊢
    rw [uIoo_of_lt less] at smooth
    obtain ⟨z, inside, slope⟩ := exists_deriv_eq_slope g less regular smooth
    exact ⟨z, Ioo_subset_Icc_self inside, by rw [slope, mul_div_cancel₀ _ (sub_ne_zero.mpr less.ne')]⟩
  · exact ⟨x, left_mem_uIcc, by simp⟩
  · rw [uIcc_of_ge greater.le] at regular ⊢
    rw [uIoo_of_gt greater] at smooth
    obtain ⟨z, inside, slope⟩ := exists_deriv_eq_slope g greater regular smooth
    refine ⟨z, Ioo_subset_Icc_self inside, ?_⟩
    have reverse := (eq_div_iff (sub_ne_zero.mpr greater.ne')).mp slope
    linarith
abbrev CoordinateSliceMeanValue := p140_l03

def coordinateLine (x y : StateVector n) (j : Fin n) (s : ℝ) : StateVector n :=
  MixedState x y j.val + (s-y j) • PiLp.single 2 j (1 : ℝ)

theorem p140_l04 (t : StateVector m) (x y : StateVector n) (i j : Fin n)
    (smooth : ∀ s ∈ uIcc (x j) (y j), DifferentiableAt ℝ F (t, coordinateLine x y j s)) :
    ∃ s ∈ uIcc (x j) (y j),
      F (t, MixedState x y j.val) i - F (t, MixedState x y (j.val+1)) i =
        (y j-x j) * StateJacobian F (t, coordinateLine x y j s) (PiLp.single 2 j 1) i := by
  let g := fun s => F (t, coordinateLine x y j s) i
  have derivative (s) (inside : s ∈ uIcc (x j) (y j)) :
      HasDerivAt g (StateJacobian F (t, coordinateLine x y j s) (PiLp.single 2 j 1) i) s := by
    have line : HasDerivAt (coordinateLine x y j) (PiLp.single 2 j 1) s := by
      simpa only [one_smul] using! (((hasDerivAt_id' s).sub_const (y j)).smul_const
        (PiLp.single 2 j (1 : ℝ) : StateVector n)).const_add (MixedState x y j.val)
    have joint := (hasFDerivAt_prodMk_right (𝕜 := ℝ) t (coordinateLine x y j s)).comp_hasDerivAt s line
    exact (PiLp.proj 2 (fun _ : Fin n => ℝ) i (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivAt s
      ((smooth s inside).hasFDerivAt.comp_hasDerivAt s joint)
  obtain ⟨s, inside, value⟩ := p140_l03 g
    (fun s hs => (derivative s hs).continuousAt.continuousWithinAt)
    (fun s hs => (derivative s (uIoo_subset_uIcc_self hs)).differentiableAt.differentiableWithinAt)
  have start : coordinateLine x y j (y j) = MixedState x y j.val := by simp [coordinateLine]
  have finish : coordinateLine x y j (x j) = MixedState x y (j.val+1) := by
    ext k
    by_cases equal : k = j
    · subst k; simp [coordinateLine, MixedState, p139_l33]
    · have compare : k ≤ j ↔ k < j := ⟨fun le => lt_of_le_of_ne le equal, le_of_lt⟩
      simp [coordinateLine, MixedState, p139_l33, PiLp.single_apply, equal, compare]
  exact ⟨s, inside, by simpa only [(derivative s inside).deriv, g, start, finish] using value⟩
abbrev MixedCoordinateIncrement := @p140_l04

theorem p140_l07 (i : Fin n) (increments partials : Fin n → ℝ) :
    increments i - (∑ j, partials j * increments j) =
      ∑ j, ((if i = j then 1 else 0)-partials j)*increments j := by
  simp [sub_mul, Finset.sum_sub_distrib]
abbrev ResidualRowCoefficients := @p140_l07

theorem p140_l10 (regular : ContDiffAt ℝ 1 F (0,0))
    (normalized : StateJacobian F (0,0) = ContinuousLinearMap.id ℝ _) :
    Tendsto (fun p => ContinuousLinearMap.id ℝ (StateVector n) - StateJacobian F p)
      (𝓝 (0,0)) (𝓝 0) := by
  have continuous : ContinuousAt (StateJacobian F) (0,0) :=
    (regular.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
  simpa only [normalized, sub_self] using
    Tendsto.const_sub (ContinuousLinearMap.id ℝ (StateVector n)) continuous.tendsto
abbrev ResidualDerivativeTendsToZero := @p140_l10

theorem p140_l13 (regular : ContDiffAt ℝ 1 F (0,0))
    (normalized : StateJacobian F (0,0) = ContinuousLinearMap.id ℝ _)
    {ε : ℝ} (positive : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ t ∈ ball (0 : StateVector m) δ,
      ∀ x ∈ ball (0 : StateVector n) δ, ∀ y ∈ ball (0 : StateVector n) δ,
      ∀ z : StateVector n, (∀ k, z k ∈ uIcc (x k) (y k)) → ∀ i j : Fin n,
        |(if i = j then 1 else 0) - StateJacobian F (t,z) (PiLp.single 2 j 1) i| < ε := by
  have near := (p140_l10 regular normalized).norm.eventually
    (gt_mem_nhds (by simpa using positive))
  obtain ⟨r, radius, small⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨r/2, half_pos radius, fun t ht x hx y hy z between i j => ?_⟩
  have bound : ‖z‖^2 ≤ ‖x‖^2 + ‖y‖^2 := by
    rw [p127_l03, p127_l03, p127_l03, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rcases mem_uIcc.mp (between k) with h | h
    · nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2),
        sq_nonneg (x k + y k - z k)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2),
        sq_nonneg (x k + y k - z k)]
  rw [mem_ball, dist_zero_right] at hx hy
  have inner : (t,z) ∈ ball ((0,0) : StateVector m × StateVector n) r := by
    rw [mem_ball, Prod.dist_eq, dist_zero_right, dist_zero_right]
    rw [mem_ball, dist_zero_right] at ht
    exact max_lt (ht.trans (half_lt_self radius))
      (by nlinarith [sq_lt_sq' ((neg_lt_zero.mpr (half_pos radius)).trans_le (norm_nonneg x)) hx,
        sq_lt_sq' ((neg_lt_zero.mpr (half_pos radius)).trans_le (norm_nonneg y)) hy])
  let D := ContinuousLinearMap.id ℝ (StateVector n) - StateJacobian F (t,z)
  let e : StateVector n := PiLp.single 2 j 1
  have unit : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  have estimate := (PiLp.norm_apply_le (D e) i).trans (D.le_opNorm e)
  rw [unit, mul_one] at estimate
  simpa [D, e, PiLp.single_apply, Real.norm_eq_abs] using
    estimate.trans_lt (show ‖D‖ < ε from small inner)
abbrev SmallResidualEntriesAtMixedPoints := @p140_l13

theorem p140_l16 (c d : Fin n → ℝ) :
    |∑ i, c i * d i| ≤ Real.sqrt ((∑ i, (c i)^2) * ∑ i, (d i)^2) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
abbrev RowCauchyEstimate := @p140_l16

theorem p140_l16_counterexample (ε : ℝ) (x : StateVector n) (i : Fin n)
    (g : StateVector n → StateVector n) :
    ¬ (|g x i-g x i| < ε * ‖x-x‖ * Real.sqrt n) ∧ ¬ (‖g x-g x‖ < n * ε * ‖x-x‖) := by simp
abbrev StrictIncrementFailsAtEqualStates := @p140_l16_counterexample

-- Both points are in the ball because of Errata Copson-054.
theorem p140_l19 (smooth : ContDiffAt ℝ 1 F (0,0))
    (normalized : StateJacobian F (0,0) = ContinuousLinearMap.id ℝ _)
    {C : ℝ} (positive : 0 < C) :
    ∃ δ > (0 : ℝ), ∀ t ∈ ball (0 : StateVector m) δ,
      ∀ x ∈ ball (0 : StateVector n) δ, ∀ y ∈ ball (0 : StateVector n) δ,
        ‖ImplicitIteration F x t - ImplicitIteration F y t‖ ≤ C * ‖x-y‖ := by
  have nearby : ∀ᶠ p in 𝓝 ((0,0) : StateVector m × StateVector n),
      ContDiffAt ℝ 1 F p ∧ ‖ContinuousLinearMap.id ℝ (StateVector n) - StateJacobian F p‖ < C :=
    (smooth.eventually (by simp)).and
      ((p140_l10 smooth normalized).norm.eventually (gt_mem_nhds (by simpa using positive)))
  obtain ⟨δ, radius, bound⟩ := Metric.mem_nhds_iff.mp nearby
  refine ⟨δ, radius, fun t ht x hx y hy => ?_⟩
  have pair (z) (hz : z ∈ ball (0 : StateVector n) δ) :
      (t,z) ∈ ball ((0,0) : StateVector m × StateVector n) δ :=
    mem_ball.mpr (by rw [Prod.dist_eq]; exact max_lt ht hz)
  let D := fun z => ContinuousLinearMap.id ℝ (StateVector n) - StateJacobian F (t,z)
  have derivative (z) (hz : z ∈ ball (0 : StateVector n) δ) :
      HasFDerivWithinAt (fun w => ImplicitIteration F w t) (D z) (ball 0 δ) z :=
    ((hasFDerivAt_id z).sub
      (((bound (pair z hz)).1.differentiableAt one_ne_zero).hasFDerivAt.comp z
        (hasFDerivAt_prodMk_right t z))).hasFDerivWithinAt
  exact (convex_ball (0 : StateVector n) δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    derivative (fun z hz => (bound (pair z hz)).2.le) hy hx
abbrev SmallUniformStateLipschitzConstant := @p140_l19

-- `x ≠ y` added because of Errata Copson-053.
theorem p140_l21 (smooth : ContDiffAt ℝ 1 F (0,0))
    (normalized : StateJacobian F (0,0) = ContinuousLinearMap.id ℝ _) {ε : ℝ}
    (positive : 0 < ε) [NeZero n] :
    ∃ δ > (0 : ℝ), ∀ t ∈ ball (0 : StateVector m) δ,
      ∀ x ∈ ball (0 : StateVector n) δ, ∀ y ∈ ball (0 : StateVector n) δ, x ≠ y →
       (∀ i, |ImplicitIteration F x t i - ImplicitIteration F y t i| < ε * ‖x-y‖ * Real.sqrt n) ∧
       ‖ImplicitIteration F x t - ImplicitIteration F y t‖ < n * ε * ‖x-y‖ := by
  have size : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  let C := min (ε * Real.sqrt n) (n * ε)
  have good : 0 < C := by unfold C; positivity
  obtain ⟨δ, radius, estimate⟩ := p140_l19 smooth normalized (half_pos good)
  refine ⟨δ, radius, fun t ht x hx y hy different => ?_⟩
  have strict := (estimate t ht x hx y hy).trans_lt (mul_lt_mul_of_pos_right
    (half_lt_self good) (norm_pos_iff.mpr (sub_ne_zero.mpr different)))
  refine ⟨fun i => ?_, strict.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))⟩
  rw [mul_right_comm, ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (ImplicitIteration F x t - ImplicitIteration F y t) i).trans_lt
    (strict.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)))
abbrev StrictIncrementForDifferentStates := @p140_l21

theorem p140_l24_counterexample {δ k : ℝ} (radius : 0 < δ) (small : k < 1) :
    let F := fun x : ℝ => x-x^2
    let step := fun x => x-F x
    ContDiff ℝ 1 F ∧ F 0 = 0 ∧ HasDerivAt F 1 0 ∧ (0 : ℝ) ∈ ball 0 δ ∧
      ¬ dist (step 0) (step 2) ≤ k * dist (0 : ℝ) 2 := by
  intro F step
  refine ⟨by unfold F; fun_prop, by norm_num [F], ?_, mem_ball_self radius, ?_⟩
  · simpa [F] using! (hasDerivAt_id' (0 : ℝ)).fun_sub ((hasDerivAt_id' (0 : ℝ)).fun_pow 2)
  · norm_num [step, F, Real.dist_eq]
    linarith
abbrev OneSmallStateDoesNotSuffice := @p140_l24_counterexample

theorem p140_l25 (continuous : ContinuousAt F (0,0)) (zero : F (0,0) = 0) :
    Tendsto (fun t => dist 0 (ImplicitIteration F 0 t)) (𝓝 0) (𝓝 0) := by
  have limit : ContinuousAt (fun t => F (t,0)) 0 :=
    continuous.comp' (f := fun t : StateVector m => (t, (0 : StateVector n)))
      (continuousAt_id.prodMk continuousAt_const)
  simpa [ImplicitIteration, p139_l26, zero] using limit.norm.tendsto
abbrev CenterDisplacementVanishes := @p140_l25

theorem p140_l28 (smooth : ContDiffAt ℝ 1 F (0,0))
    (normalized : StateJacobian F (0,0) = ContinuousLinearMap.id ℝ _) (zero : F (0,0) = 0)
    {k : ℝ} (ratio : k ∈ Ioo (0 : ℝ) 1) :
    ∃ δ γ, ParameterData (ImplicitIteration F) 0 0 δ γ k := by
  obtain ⟨r, radius, estimate⟩ := p140_l19 smooth normalized ratio.1
  obtain ⟨s, neighborhood, regular⟩ := Metric.mem_nhds_iff.mp (smooth.eventually (by simp))
  let δ := min r s
  have positive : 0 < δ := lt_min radius neighborhood
  obtain ⟨h, width, small⟩ := Metric.mem_nhds_iff.mp
    ((p140_l25 smooth.continuousAt zero).eventually (gt_mem_nhds (mul_pos positive (sub_pos.mpr ratio.2))))
  refine ⟨δ, min δ h, positive, lt_min positive width, ?_, fun t ht => ?_⟩
  · have cont : ContinuousOn F (ball (0,0) s) :=
      fun p hp => (show ContDiffAt ℝ 1 F p from regular hp).continuousAt.continuousWithinAt
    apply continuousOn_fst.sub
    apply cont.comp (continuousOn_snd.prodMk continuousOn_fst)
    intro p hp
    rw [mem_ball, Prod.dist_eq]
    exact max_lt ((mem_ball.mp hp.2).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      ((mem_ball.mp hp.1).trans_le (min_le_right _ _))
  · have time := lt_min_iff.mp (mem_ball.mp ht)
    refine ⟨⟨⟨ratio.1, fun x hx y hy => ?_⟩, ratio.2⟩, small time.2⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact estimate t (ball_subset_ball (min_le_left _ _) time.1)
      x (ball_subset_ball (min_le_left _ _) hx) y (ball_subset_ball (min_le_left _ _) hy)
abbrev ImplicitParameterContraction := @p140_l28

end Copson.MetricSpaces.Chapter08
