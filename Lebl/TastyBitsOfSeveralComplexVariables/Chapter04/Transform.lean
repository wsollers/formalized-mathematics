import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Polar
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter00 Function Complex Metric Filter Set MeasureTheory
open scoped Topology ContDiff Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : ℂ →L[ℝ] E} {f : E → ℂ}

def transform (L : ℂ →L[ℝ] E) (f : E → ℂ) (x : E) :=
  ∫ w : ℂ, w⁻¹ * f (x + L w)

def potential (L : ℂ →L[ℝ] E) (f : E → ℂ) (x : E) :=
  -(π : ℂ)⁻¹ * transform L f x

lemma cutoff_bound {F : Type*} [Zero F] {g : E → F} (k : HasCompactSupport g) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ ‖x‖ → g x = 0 := by
  obtain ⟨R,p,h⟩ := (show IsCompact (tsupport g) from k).isBounded.exists_pos_norm_lt
  exact ⟨R,p,fun x hx => by
    by_contra ne
    exact (h x (subset_closure (show x ∈ support g from ne))).not_ge hx⟩

lemma compact_by_bound {F : Type*} [Zero F] {g : E → F} {R : ℝ}
    (h : ∀ x, R ≤ ‖x‖ → g x = 0) : HasCompactSupport g := by
  refine (isCompact_closedBall (0:E) R).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun x hx => ?_) isClosed_closedBall)
  rw [mem_closedBall,dist_zero_right]
  exact (lt_of_not_ge fun e => hx (h x e)).le

private lemma majorant {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (l : ∀ w, ‖L w‖ = ‖w‖) {g : E → F} (c : Continuous g) (k : HasCompactSupport g) (x : E) :
    ∃ b : ℂ → ℝ, Integrable b ∧ ∀ w, ∀ y ∈ ball x 1, ‖w⁻¹ • g (y + L w)‖ ≤ b w := by
  obtain ⟨R,p,h⟩ := cutoff_bound k
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn c.continuousOn
  have bound (v : E) : ‖g v‖ ≤ max M 0 := by
    rcases le_total R ‖v‖ with a|a
    · simp [h _ a]
    exact (hM _ (mem_closedBall.mpr (by simpa using a))).trans (le_max_left _ _)
  let S := R + (‖x‖ + 1)
  refine ⟨_,(inverse_weight S).mul_const (max M 0),fun w y hy => ?_⟩
  rw [norm_smul,norm_inv]
  by_cases a : w ∈ ball (0:ℂ) S
  · rw [indicator_of_mem a]
    exact mul_le_mul_of_nonneg_left (bound _) (by positivity)
  have big : R ≤ ‖y + L w‖ := by
    have hy' := mem_ball.mp hy
    have t : ‖w‖ ≤ ‖y + L w‖ + ‖y‖ := by
      simpa [l] using norm_sub_le (y + L w) y
    rw [dist_eq_norm_sub] at hy'
    have u : ‖y‖ ≤ ‖y-x‖ + ‖x‖ := by simpa using norm_add_le (y-x) x
    have v := not_lt.mp (mt mem_ball_zero_iff.mpr a)
    unfold S at v
    linarith
  simp [indicator_of_notMem a,h _ big]

lemma shifted_integrable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (l : ∀ w, ‖L w‖ = ‖w‖) {g : E → F} (c : Continuous g) (k : HasCompactSupport g) (x : E) :
    Integrable (fun w : ℂ => w⁻¹ • g (x + L w)) := by
  obtain ⟨b,i,h⟩ := majorant l c k x
  exact i.mono' ((measurable_id.inv.aestronglyMeasurable).smul
    (c.comp (continuous_const.add L.continuous)).aestronglyMeasurable)
    (Eventually.of_forall fun w => h w x (mem_ball_self one_pos))

lemma transform_deriv (l : ∀ w, ‖L w‖ = ‖w‖) (h : ContDiff ℝ 1 f)
    (k : HasCompactSupport f) (x : E) :
    HasFDerivAt (transform L f) (∫ w : ℂ, w⁻¹ • fderiv ℝ f (x + L w)) x := by
  have c := h.continuous_fderiv (by simp)
  obtain ⟨b,i,t⟩ := majorant l c (k.fderiv ℝ) x
  have d (w : ℂ) (y : E) : HasFDerivAt (fun u => w⁻¹ * f (u + L w))
      (w⁻¹ • fderiv ℝ f (y + L w)) y := by
    simpa [comp_def,Pi.smul_def,smul_eq_mul] using! (((h.differentiable one_ne_zero _).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).add_const (L w))).const_smul w⁻¹)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y w => w⁻¹ * f (y + L w)) (F' := fun y w => w⁻¹ • fderiv ℝ f (y + L w))
    (ball_mem_nhds x one_pos)
    (Eventually.of_forall fun y => (shifted_integrable l h.continuous k y).aestronglyMeasurable)
    (shifted_integrable l h.continuous k x)
    (shifted_integrable l c (k.fderiv ℝ) x).aestronglyMeasurable
    (Eventually.of_forall t) i (Eventually.of_forall fun w y _ => d w y)

lemma transform_apply (l : ∀ w, ‖L w‖ = ‖w‖) (h : ContDiff ℝ 1 f)
    (k : HasCompactSupport f) (x v : E) :
    fderiv ℝ (transform L f) x v = transform L (fun y => fderiv ℝ f y v) x := by
  rw [(transform_deriv l h k x).fderiv, ContinuousLinearMap.integral_apply
    (shifted_integrable l (h.continuous_fderiv (by simp)) (k.fderiv ℝ) x)]
  rfl

theorem p133_l16_smooth (l : ∀ w, ‖L w‖ = ‖w‖) (h : ContDiff ℝ ∞ f)
    (k : HasCompactSupport f) : ContDiff ℝ ∞ (potential L f) := by
  apply contDiff_const.mul
  rw [contDiff_infty]
  intro m
  induction m generalizing f with
  | zero =>
    have d : Differentiable ℝ (transform L f) := fun x =>
      (transform_deriv l (h.of_le (by simp)) k x).differentiableAt
    simpa using d.continuous
  | succ m ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x => (transform_deriv l (h.of_le (by simp)) k x).differentiableAt,
      by simp, fun v => ?_⟩
    simp_rw [transform_apply l (h.of_le (by simp)) k]
    exact ih ((contDiff_infty_iff_fderiv.mp h).2.clm_apply contDiff_const) (k.fderiv_apply ℝ v)
abbrev SmoothPlaneTransformWithParameters := @p133_l16_smooth

def barred (v w : E) (f : E → ℂ) (x : E) :=
  (fderiv ℝ f x v + I * fderiv ℝ f x w) / 2

theorem exercise_4_2_2 (l : ∀ w, ‖L w‖ = ‖w‖) (h : ContDiff ℝ 1 f)
    (k : HasCompactSupport f) (v u x : E) :
    barred v u (potential L f) x = potential L (barred v u f) x := by
  have d := transform_deriv l h k x
  have i (v : E) : Integrable (fun w : ℂ => w⁻¹ * fderiv ℝ f (x + L w) v) :=
    shifted_integrable l ((h.continuous_fderiv (by simp)).clm_apply continuous_const)
      (k.fderiv_apply ℝ v) x
  have e (w : ℂ) : w⁻¹ * barred v u f (x + L w) =
      (w⁻¹ * fderiv ℝ f (x + L w) v + I * (w⁻¹ * fderiv ℝ f (x + L w) u)) / 2 := by
    unfold barred; ring
  have a (y : E) : fderiv ℝ (potential L f) x y =
      -(π:ℂ)⁻¹ * transform L (fun z => fderiv ℝ f z y) x := by
    rw [← transform_apply l h k]
    unfold potential
    simp [fderiv_const_mul d.differentiableAt]
  unfold barred
  rw [a,a]
  change _ = -(π:ℂ)⁻¹ * (∫ w : ℂ, w⁻¹ * barred v u f (x+L w))
  simp_rw [e]
  rw [integral_div, integral_add (i v) ((i u).const_mul I), integral_const_mul]
  unfold transform
  ring
abbrev FixedPoleDifferentiation := @exercise_4_2_2

lemma shifted_compact (l : ∀ w, ‖L w‖ = ‖w‖) (k : HasCompactSupport f) (x : E) :
    HasCompactSupport fun w => f (x + L w) := by
  obtain ⟨R,_,h⟩ := cutoff_bound k
  apply compact_by_bound (R := R + ‖x‖)
  intro w hw
  apply h
  have t : ‖w‖ ≤ ‖x + L w‖ + ‖x‖ := by simpa [l] using norm_sub_le (x + L w) x
  linarith

theorem p133_l63 (l : ∀ w, ‖L w‖ = ‖w‖) (h : ContDiff ℝ 1 f)
    (k : HasCompactSupport f) (x : E) :
    potential L (barred (L 1) (L I) f) x = f x := by
  let g (w : ℂ) := f (x + L w)
  have dg : ContDiff ℝ 1 g := h.comp (contDiff_const.add L.contDiff)
  have e (w : ℂ) : Dbar g w / w = w⁻¹ * barred (L 1) (L I) f (x + L w) := by
    have a := (h.differentiable one_ne_zero (x + L w)).hasFDerivAt.comp w
      ((L.hasFDerivAt (x := w)).const_add x)
    change Dbar (f ∘ fun u => x + L u) w / w = _
    simp [Dbar,p007_l61,a.fderiv,barred,div_eq_inv_mul]
  simpa only [e,g,map_zero,add_zero,potential,transform] using
    p133_l35 dg (shifted_compact l k x)
abbrev DirectionalPlaneReproduction := @p133_l63

theorem p134_l24 {g : ℂ → ℂ} (h : ContDiff ℝ ∞ g) (k : HasCompactSupport g) :
    ∃ ψ, ContDiff ℝ ∞ ψ ∧ Dbar ψ = g := by
  let L := ContinuousLinearMap.id ℝ ℂ
  have l : ∀ z, ‖L z‖ = ‖z‖ := fun _ => rfl
  exact ⟨_,p133_l16_smooth l h k,funext fun x => (exercise_4_2_2 l (h.of_le (by simp)) k
    (L 1) (L I) x).trans (p133_l63 l (h.of_le (by simp)) k x)⟩
abbrev CompactDataPlaneSolution := @p134_l24

theorem exercise_4_1_2 {f : ℂ → ℂ} (h : ContDiff ℝ ∞ f) (k : HasCompactSupport f)
    {z : ℂ} (ne : f z ≠ 0) :
    Dbar (areaTerm univ f) z ≠ -(π:ℂ)⁻¹ * ∫ w : ℂ, Dbar (fun y => f w / (w-y)) z := by
  let L := ContinuousLinearMap.id ℝ ℂ
  have l : ∀ w, ‖L w‖ = ‖w‖ := fun _ => rfl
  have eq : areaTerm univ f = potential L f := by
    funext y
    unfold areaTerm potential transform
    rw [setIntegral_univ, ← integral_add_right_eq_self (fun w => f w / (w-y)) y]
    simp [L,div_eq_inv_mul,add_comm]
  have e : (∫ w : ℂ, Dbar (fun y => f w / (w-y)) z) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [show ∀ᵐ w ∂(volume : Measure ℂ), w ≠ z by rw [ae_iff]; simp] with w hw
    exact bar_zero ((differentiableAt_const (f w)).div ((differentiableAt_const w).sub differentiableAt_fun_id)
      (sub_ne_zero.mpr hw))
  rw [eq,e,mul_zero]
  intro bad
  exact ne (((exercise_4_2_2 l (h.of_le (by simp)) k (L 1) (L I) z).trans
    (p133_l63 l (h.of_le (by simp)) k z)).symm.trans bad)
abbrev MovingPoleFailure := @exercise_4_1_2

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
