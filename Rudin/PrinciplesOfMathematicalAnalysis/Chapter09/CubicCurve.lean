import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Cubic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

local notation "B" => ℝ × ℝ
local notation "Q" => exercise_9_14_quotient
local notation "D" => helper_cubic_velocity

theorem helper_cubic_regular {γ : ℝ → B} {t : ℝ} {v : B}
    (hd : HasDerivAt γ v t) (h : γ t ≠ 0) :
    HasDerivAt (fun u => Q (γ u)) (D (γ t) v) t := by
  have p : HasDerivAt (fun u => (γ u).1) v.1 t := by simpa using! hd.hasFDerivAt.fst.hasDerivAt
  have q : HasDerivAt (fun u => (γ u).2) v.2 t := by simpa using! hd.hasFDerivAt.snd.hasDerivAt
  have d := (p.pow 3).div ((p.pow 2).add (q.pow 2)) (helper_radius_positive h).ne'
  simpa [exercise_9_14_quotient, helper_cubic_velocity] using! d
noncomputable abbrev CubicRegularChain := @helper_cubic_regular

theorem exercise_9_14_curve {γ : ℝ → B} {t : ℝ} {v : B}
    (hd : HasDerivAt γ v t) (h : γ t = 0) :
    HasDerivAt (fun u => Q (γ u)) (Q v) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at *
  have L := (exercise_9_14_continuous.tendsto v).comp hd
  have e : Q 0 = 0 := by simp [exercise_9_14_quotient]
  simpa [Function.comp_def, h, e, exercise_9_14_scale] using L
noncomputable abbrev CubicSingularChain := @exercise_9_14_curve

theorem exercise_9_14_differentiable {γ : ℝ → B} (hd : Differentiable ℝ γ) :
    Differentiable ℝ (fun t => Q (γ t)) := by
  intro t
  by_cases h : γ t = 0
  · exact (exercise_9_14_curve (hd t).hasDerivAt h).differentiableAt
  exact (helper_cubic_regular (hd t).hasDerivAt h).differentiableAt
noncomputable abbrev CubicAlongCurve := @exercise_9_14_differentiable

theorem helper_cubic_estimate (p v : B) : |D p v| ≤ 5 * |v.1| + |v.2| := by
  by_cases h : p = 0
  · simp [h,helper_cubic_velocity]; positivity
  have h0 := helper_radius_positive h
  let R := p.1^2+p.2^2
  have h1 : p.1^2 ≤ R := le_add_of_nonneg_right (sq_nonneg _)
  have h2 : |2*p.1*p.2| ≤ R := abs_le.mpr
    ⟨by unfold R; nlinarith [sq_nonneg (p.1+p.2)], by unfold R; nlinarith [sq_nonneg (p.1-p.2)]⟩
  rw [helper_cubic_velocity, abs_div, abs_of_pos (pow_pos h0 _),
    div_le_iff₀ (pow_pos h0 _)]
  change _ ≤ _ * R^2
  rw [show 3*p.1^2*v.1*(p.1^2+p.2^2) - p.1^3*(2*p.1*v.1+2*p.2*v.2) =
    (3*p.1^2*R - 2*(p.1^2)^2)*v.1 - p.1^2*(2*p.1*p.2)*v.2 by unfold R; ring]
  apply (abs_sub _ _).trans
  have e : |3*p.1^2*R - 2*(p.1^2)^2| ≤ 5*R^2 := by
    have k := mul_le_mul_of_nonneg_left h1 (sq_nonneg p.1)
    have l := mul_le_mul_of_nonneg_right h1 h0.le
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg p.1)]
  have q := mul_le_mul h1 h2 (abs_nonneg _) h0.le
  nlinarith [mul_le_mul_of_nonneg_right e (abs_nonneg v.1),
    mul_le_mul_of_nonneg_right q (abs_nonneg v.2)]
noncomputable abbrev CubicVelocityBound := @helper_cubic_estimate

def helper_velocity (p v : B) := if p = 0 then Q v else D p v
noncomputable abbrev CurveVelocity := @helper_velocity
local notation "V" => helper_velocity

theorem helper_velocity_scale (p v : B) {r : ℝ} (hr : r ≠ 0) :
    V (r • p) v = V p v := by
  by_cases hp : p = 0
  · simp [hp]
  rw [helper_velocity, helper_velocity, if_neg (smul_ne_zero hr hp), if_neg hp]
  simp only [helper_cubic_velocity, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_pow, ← mul_add]
  have H := (helper_radius_positive hp).ne'
  field_simp
  <;> ring
noncomputable abbrev VelocityHomogeneity := @helper_velocity_scale

theorem helper_velocity_self (v : B) : V v v = Q v := by
  by_cases h : v = 0
  · simp [h,helper_velocity]
  have H := (helper_radius_positive h).ne'
  rw [helper_velocity, if_neg h, helper_cubic_velocity, exercise_9_14_quotient]
  field_simp
  <;> ring
noncomputable abbrev VelocityRadial := @helper_velocity_self

theorem helper_velocity_continuous (p v : B) (h : p = 0 → v = 0) :
    ContinuousAt (fun z : B × B => V z.1 z.2) (p,v) := by
  by_cases hp : p = 0
  · have hv := h hp
    subst p v
    rw [ContinuousAt]
    change Tendsto _ _ (𝓝 (V 0 0))
    rw [show V 0 0 = 0 by simp [helper_velocity,exercise_9_14_quotient]]
    refine squeeze_zero_norm ?_ (show Tendsto (fun z : B × B => 5*|z.2.1| + |z.2.2|) (𝓝 (0,0)) (𝓝 0) from ?_)
    · intro z
      rw [Real.norm_eq_abs,helper_velocity]
      split
      · linarith [exercise_9_14_bound z.2, abs_nonneg z.2.1, abs_nonneg z.2.2]
      exact helper_cubic_estimate _ _
    · have C : Continuous (fun z : B × B => 5*|z.2.1| + |z.2.2|) := by fun_prop
      simpa using C.tendsto (0,0)
  have H := (helper_radius_positive hp).ne'
  have C : ContinuousAt (fun z : B × B => D z.1 z.2) (p,v) := by
    unfold helper_cubic_velocity
    fun_prop (disch := exact pow_ne_zero _ H)
  apply C.congr
  filter_upwards [continuous_fst.continuousAt.eventually_ne hp] with z hz
  exact (if_neg hz).symm
noncomputable abbrev VelocityContinuity := @helper_velocity_continuous

theorem helper_velocity_curve {γ : ℝ → B} (hd : Differentiable ℝ γ) (t : ℝ) :
    deriv (fun x => Q (γ x)) t = V (γ t) (deriv γ t) := by
  unfold helper_velocity
  split
  · exact (exercise_9_14_curve (hd t).hasDerivAt ‹_›).deriv
  exact (helper_cubic_regular (hd t).hasDerivAt ‹_›).deriv
noncomputable abbrev VelocityFormula := @helper_velocity_curve

theorem exercise_9_14_smooth {γ : ℝ → B} (hγ : ContDiff ℝ 1 γ) :
    ContDiff ℝ 1 (fun t => Q (γ t)) := by
  obtain ⟨hd,hc⟩ := contDiff_one_iff_deriv.mp hγ
  refine contDiff_one_iff_deriv.mpr ⟨exercise_9_14_differentiable hd, ?_⟩
  rw [show deriv (fun t => Q (γ t)) = fun t => V (γ t) (deriv γ t) from
    funext (helper_velocity_curve hd), continuous_iff_continuousAt]
  intro t
  by_cases h : γ t = 0
  · rw [continuousAt_iff_punctured_nhds]
    have L := hasDerivAt_iff_tendsto_slope.mp (hd t).hasDerivAt
    have K := (helper_velocity_continuous (deriv γ t) (deriv γ t) id).tendsto.comp
      (L.prodMk_nhds ((hc.tendsto t).mono_left nhdsWithin_le_nhds))
    simp only [Function.comp_def, helper_velocity_self] at K
    rw [h, show V 0 (deriv γ t) = Q (deriv γ t) by simp [helper_velocity]]
    apply K.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    change u ≠ t at hu
    rw [slope_def_module] <;> simp [h,helper_velocity_scale,sub_ne_zero.mpr hu]
  exact (helper_velocity_continuous (γ t) (deriv γ t) (fun H => (h H).elim)).tendsto.comp
    ((hd.continuous.tendsto t).prodMk_nhds (hc.tendsto t))
noncomputable abbrev CubicAlongSmoothCurve := @exercise_9_14_smooth

theorem exercise_9_14 (x y : ℝ) :
    (∃ d : ℝ, HasDerivAt (fun t => Q (t,y)) d x ∧ |d| ≤ 5) ∧
    (∃ d : ℝ, HasDerivAt (fun t => Q (x,t)) d y ∧ |d| ≤ 1) := by
  have h1 := (hasDerivAt_id' x).prodMk (hasDerivAt_const x y)
  have h2 := (hasDerivAt_const y x).prodMk (hasDerivAt_id' y)
  by_cases h : (x,y) = (0:B)
  · exact ⟨⟨_,exercise_9_14_curve h1 h,by norm_num [exercise_9_14_quotient]⟩,
      ⟨_,exercise_9_14_curve h2 h,by norm_num [exercise_9_14_quotient]⟩⟩
  exact ⟨⟨_,helper_cubic_regular h1 h,by simpa using helper_cubic_estimate (x,y) (1,0)⟩,
    ⟨_,helper_cubic_regular h2 h,by simpa using helper_cubic_estimate (x,y) (0,1)⟩⟩
noncomputable abbrev DirectionalCounterexample := @exercise_9_14

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
