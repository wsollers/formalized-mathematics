import Lebl.TastyBitsOfSeveralComplexVariables.Chapter00.Series
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter00
open Complex Filter Metric Set
open scoped Real ENNReal Topology
variable {U : Set ℂ} {f : ℂ → ℂ} {a z w : ℂ} {r : ℝ}

def p011_l107 {X : Type*} (K : Set X) (f : X → ℂ) : ℝ≥0∞ :=
  ⨆ x ∈ K, ENNReal.ofReal ‖f x‖
abbrev SupNorm := @p011_l107

private theorem normBound (h : ContinuousOn f (sphere a r)) (hw : w ∈ sphere a r) :
    ‖f w‖ ≤ (p011_l107 (sphere a r) f).toReal := by
  obtain ⟨v, hv, hm⟩ := (isCompact_sphere a r).exists_isMaxOn ⟨w, hw⟩ h.norm
  have e : p011_l107 (sphere a r) f = ENNReal.ofReal ‖f v‖ := by
    apply le_antisymm
    · exact iSup₂_le fun x hx => ENNReal.ofReal_le_ofReal (hm hx)
    · unfold p011_l107; exact le_iSup₂ (f := fun z (_ : z ∈ sphere a r) => ENNReal.ofReal ‖f z‖) v hv
  rw [e, ENNReal.toReal_ofReal (norm_nonneg _)]
  exact hm hw

theorem p011_l49 (h : ContinuousOn f (sphere a r)) (hz : z ∈ ball a r)
    (hw : w ∈ sphere a r) (k : ℕ) :
    ‖f w / (w - a)‖ = ‖f w‖ / r ∧
    ‖f w / (w - a) * ((z - a) / (w - a)) ^ k‖ ≤
      (p011_l107 (sphere a r) (fun v => f v / (v - a))).toReal * (‖z - a‖ / r) ^ k := by
  have hc : ContinuousOn (fun v => f v / (v - a)) (sphere a r) :=
    h.div₀ (continuousOn_id.sub continuousOn_const) fun v hv =>
      sub_ne_zero.mpr (ne_of_mem_sphere hv (pos_of_mem_ball hz).ne')
  constructor
  · rw [norm_div, mem_sphere_iff_norm.mp hw]
  · rw [norm_mul, norm_pow, (p010_l41 hz hw).1]
    exact mul_le_mul_of_nonneg_right (normBound hc hw)
      (pow_nonneg (div_nonneg (norm_nonneg _) (pos_of_mem_ball hz).le) k)
abbrev GeometricIntegrandMajorant := @p011_l49

theorem p011_l113 (hr : 0 < r) (h : ContinuousOn f (sphere a r)) (k : ℕ) :
    ‖CauchyCoefficient f a r k‖ ≤ (p011_l107 (sphere a r) f).toReal / r ^ k := by
  let M := (p011_l107 (sphere a r) f).toReal
  have bound (w) (hw : w ∈ sphere a r) : ‖f w / (w - a) ^ (k + 1)‖ ≤ M / r ^ (k + 1) := by
    rw [norm_div, norm_pow, mem_sphere_iff_norm.mp hw]
    exact div_le_div_of_nonneg_right (normBound h hw) (pow_nonneg hr.le _)
  calc
    _ ≤ r * (M / r ^ (k + 1)) :=
      circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
        (f := fun w => f w / (w - a) ^ (k + 1)) hr.le bound
    _ = M / r ^ k := by rw [pow_succ]; field_simp <;> ring
abbrev CauchyCoefficientEstimate := @p011_l113

theorem p011_l132 (hr : 0 < r) (M : ℝ) (k : ℕ) :
    (2 * π)⁻¹ * (∫ t : ℝ in 0..2 * π, M / r ^ (k + 1) * ‖deriv (circleMap a r) t‖) =
      M / r ^ k := by
  simp only [deriv_circleMap, norm_mul, norm_circleMap_zero, abs_of_pos hr,
    norm_I, mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul, pow_succ]
  field_simp [Real.pi_ne_zero] <;> ring
abbrev CircleLengthFactor := @p011_l132

private theorem holomorphicIterate (hu : IsOpen U) (hf : DifferentiableOn ℂ f U) (k : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv k f) U := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv hu

theorem p011_l142 (hu : IsOpen U) (hf : DifferentiableOn ℂ f U) (k : ℕ) :
    EqOn (Dz^[k] f) (iteratedDeriv k f) U := by
  induction k with
  | zero => simp [Set.EqOn]
  | succ k ih =>
    rw [Function.iterate_succ_apply', iteratedDeriv_succ]
    intro x hx
    have he : Dz^[k] f =ᶠ[𝓝 x] iteratedDeriv k f :=
      (eventually_mem_set.mpr (hu.mem_nhds hx)).mono fun _ hy => ih hy
    have d := (holomorphicIterate hu hf k).differentiableAt (hu.mem_nhds hx)
    rw [← (p008_l50 d).1]
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => (L 1 - I * L I) / 2) (he.fderiv_eq (𝕜 := ℝ))
abbrev IterateWirtinger := @p011_l142

-- Integrate the derivative of f(w)/(w-z)^(k+1) around the fixed circle.
-- This keeps the same contour even when z is not its center.
private theorem transferDerivative (hu : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hb : closedBall a r ⊆ U) (hz : z ∈ ball a r) (k : ℕ) :
    (∮ w in C(a, r), deriv f w / (w - z) ^ (k + 1)) =
      ((k : ℂ) + 1) * ∮ w in C(a, r), f w / (w - z) ^ (k + 2) := by
  have hr := (pos_of_mem_ball hz).le
  have hs := sphere_subset_closedBall.trans hb
  have hn (w) (hw : w ∈ sphere a r) : w - z ≠ 0 := by
    apply sub_ne_zero.mpr
    rintro rfl
    exact (mem_ball.mp hz).ne (mem_sphere.mp hw)
  let A := fun w => deriv f w / (w - z) ^ (k + 1)
  let B := fun w => ((k : ℂ) + 1) * (f w / (w - z) ^ (k + 2))
  have hc (n : ℕ) : ContinuousOn (fun w => (w - z) ^ n) (sphere a r) := by fun_prop
  have hA : ContinuousOn A (sphere a r) :=
    ((hf.deriv hu).continuousOn.mono hs).div₀ (hc _) fun w hw => pow_ne_zero _ (hn w hw)
  have hB : ContinuousOn B (sphere a r) :=
    continuousOn_const.mul ((hf.continuousOn.mono hs).div₀ (hc _)
      fun w hw => pow_ne_zero _ (hn w hw))
  have hzero : (∮ w in C(a, r), A w - B w) = 0 := by
    apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt
      (f := fun w => f w / (w - z) ^ (k + 1)) hr
    intro w hw
    have d := (hf.differentiableAt (hu.mem_nhds (hs hw))).hasDerivAt
    have g := ((hasDerivAt_id' w).sub_const z).pow (k + 1)
    have hne := hn w hw
    apply HasDerivAt.hasDerivWithinAt
    apply (d.fun_div g (pow_ne_zero _ hne)).congr_deriv
    simp only [A, B, Pi.pow_apply, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
      mul_one, pow_succ]
    field_simp
    <;> ring
  rw [circleIntegral.integral_sub (hA.circleIntegrable hr) (hB.circleIntegrable hr)] at hzero
  rw [← circleIntegral.integral_const_mul]
  exact sub_eq_zero.mp hzero

theorem p011_l140 (hu : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hb : closedBall a r ⊆ U) (hz : z ∈ ball a r) (k : ℕ) :
    iteratedDeriv k f z = (2 * π * I : ℂ)⁻¹ *
      ∮ w in C(a, r), (k.factorial : ℂ) * f w / (w - z) ^ (k + 1) := by
  induction k generalizing f with
  | zero =>
    have h := DiffContOnCl.mk_ball (hf.mono (ball_subset_closedBall.trans hb))
      (hf.continuousOn.mono hb)
    simpa using p011_l04 h hz
  | succ k ih =>
    rw [iteratedDeriv_succ', ih (f := deriv f) (hf.deriv hu)]
    simp only [mul_div_assoc, circleIntegral.integral_const_mul, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [transferDerivative hu hf hb hz k]
    ring
abbrev DifferentiatedCauchyIntegral := @p011_l140

theorem p012_l04 (hu : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hb : closedBall a r ⊆ U) (hr : 0 < r) (k : ℕ) :
    (k.factorial : ℂ) * CauchyCoefficient f a r k = iteratedDeriv k f a ∧
      iteratedDeriv k f a = Dz^[k] f a := by
  constructor
  · rw [p011_l140 hu hf hb (mem_ball_self hr), CauchyCoefficient, p011_l100]
    simp only [mul_div_assoc, circleIntegral.integral_const_mul]
    ring
  · exact (p011_l142 hu hf k (hb (mem_closedBall_self hr.le))).symm
abbrev TaylorCoefficientIdentity := @p012_l04

theorem p012_l06 (hr : 0 < r) (hf : DiffContOnCl ℂ f (ball a r)) (k : ℕ) :
    ‖iteratedDeriv k f a‖ = ‖Dz^[k] f a‖ ∧
    ‖Dz^[k] f a‖ ≤ (k.factorial : ℝ) * (p011_l107 (sphere a r) f).toReal / r ^ k := by
  rw [p011_l142 isOpen_ball hf.differentiableOn k (mem_ball_self hr)]
  exact ⟨rfl, Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hf
    (fun _ hw => normBound (hf.continuousOn_ball.mono sphere_subset_closedBall) hw)⟩
abbrev CauchyDerivativeEstimate := @p012_l06

theorem p012_l28 {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ}
    (hu : IsOpen U) (hF : ∀ᶠ i in l, DifferentiableOn ℂ (F i) U) :
    (∀ K ⊆ U, IsCompact K → TendstoUniformlyOn F f l K) ↔
    ∀ k : ℕ, ∀ K ⊆ U, IsCompact K →
      TendstoUniformlyOn (fun i => iteratedDeriv k (F i)) (iteratedDeriv k f) l K := by
  simp only [← tendstoLocallyUniformlyOn_iff_forall_isCompact hu]
  constructor
  · intro h k
    induction k with
    | zero => simpa only [iteratedDeriv_zero] using h
    | succ k ih =>
      simp only [iteratedDeriv_succ]
      exact ih.deriv (hF.mono fun _ hd => holomorphicIterate hu hd k) hu
  · intro h
    simpa only [iteratedDeriv_zero] using h 0
abbrev CompactConvergenceOfAllDerivatives := @p012_l28

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter00
