import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Real

def exercise_9_15_map (p : ℝ × ℝ) :=
  p.1^2 + p.2^2 - 2*p.1^2*p.2 - 4*p.1^6*p.2^2/(p.1^4+p.2^2)^2
noncomputable abbrev ParabolicExample := @exercise_9_15_map
local notation "F" => exercise_9_15_map

theorem exercise_9_15 (x y : ℝ) : 4*x^4*y^2 ≤ (x^4+y^2)^2 := by
  nlinarith [sq_nonneg (x^4-y^2)]
noncomputable abbrev LineMinimum := @exercise_9_15

theorem exercise_9_15_continuous : Continuous F := by
  let R := fun p : ℝ × ℝ => 4*p.1^6*p.2^2/(p.1^4+p.2^2)^2
  have C : Continuous R := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases h : p = 0
    · subst p
      rw [ContinuousAt,show R 0 = 0 by simp [R]]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (show Tendsto (fun p : ℝ × ℝ => p.1^2) (𝓝 0) (𝓝 0) by
          simpa using! (continuous_fst.pow 2).tendsto (0:ℝ × ℝ)) ?_ ?_
      · intro z
        change 0 ≤ R z
        unfold R
        positivity
      intro z
      by_cases e : (z.1^4+z.2^2)^2 = 0
      · simpa [R,e] using sq_nonneg z.1
      apply (div_le_iff₀ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm e))).2
      nlinarith [mul_le_mul_of_nonneg_left (exercise_9_15 z.1 z.2) (sq_nonneg z.1)]
    have k : (p.1^4+p.2^2)^2 ≠ 0 := by
      by_cases e : p.1 = 0
      · have u : p.2 ≠ 0 := fun u => h (Prod.ext e u)
        positivity
      positivity
    unfold R
    fun_prop
  exact (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sub
    ((continuous_const.mul (continuous_fst.pow 2)).mul continuous_snd)).sub C
noncomputable abbrev ParabolicContinuity := @exercise_9_15_continuous

theorem exercise_9_15_parabola (x : ℝ) : F (x,x^2) = -x^4 := by
  by_cases e : x = 0
  · simp [e, exercise_9_15_map]
  simp only [exercise_9_15_map]
  have H : x^4+(x^2)^2 ≠ 0 := by positivity
  field_simp
  <;> ring
noncomputable abbrev NegativeParabola := @exercise_9_15_parabola

theorem exercise_9_15_not_minimum : ¬ IsLocalMin F 0 := by
  intro h
  have C : Tendsto (fun t : ℝ => (t,t^2)) (𝓝[≠] 0) (𝓝 0) := by
    have c : Continuous (fun t : ℝ => (t,t^2)) := by fun_prop
    simpa using! (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  obtain ⟨x,hx,H⟩ := (Filter.Eventually.and (show ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 from self_mem_nhdsWithin) (C.eventually h)).exists
  change x ≠ 0 at hx
  change F 0 ≤ F (x,x^2) at H
  rw [exercise_9_15_parabola, show F 0 = 0 by simp [exercise_9_15_map]] at H
  exact (neg_neg_of_pos (show 0 < x^4 by positivity)).not_ge H
noncomputable abbrev NoPlanarMinimum := @exercise_9_15_not_minimum

theorem exercise_9_15_factor (θ : ℝ) :
    ∃ r : ℝ → ℝ, ContDiff ℝ 1 r ∧ r 0 = 1 ∧
      ∀ t, F (t*cos θ,t*sin θ) = t^2*r t := by
  have trig := cos_sq_add_sin_sq θ
  by_cases h : sin θ = 0
  · refine ⟨fun _ => 1,contDiff_const,rfl,fun t => ?_⟩
    simp only [h, sq, mul_zero, add_zero] at trig
    simp [exercise_9_15_map,h,mul_pow,show cos θ ^ 2 = 1 by nlinarith]
  refine ⟨fun t => 1 - 2*t*cos θ^2*sin θ -
    4*t^2*cos θ^6*sin θ^2/(t^2*cos θ^4+sin θ^2)^2, ?_,by simp,fun t => ?_⟩
  · fun_prop (disch := intros; positivity)
  by_cases ht : t = 0
  · simp [ht,exercise_9_15_map]
  have p : (t^2*cos θ^4+sin θ^2) ≠ 0 := by positivity
  simp only [exercise_9_15_map,mul_pow,← mul_add, trig]
  rw [show t^4*cos θ^4+t^2*sin θ^2 = t^2*(t^2*cos θ^4+sin θ^2) by ring]
  field_simp
  <;> ring
noncomputable abbrev RadialFactorization := @exercise_9_15_factor

theorem exercise_9_15_lines (θ : ℝ) :
    let g := fun t => F (t*cos θ,t*sin θ)
    g 0 = 0 ∧ HasDerivAt g 0 0 ∧ HasDerivAt (deriv g) 2 0 ∧
    ∀ᶠ t in 𝓝[≠] (0:ℝ), g 0 < g t := by
  obtain ⟨r,hr,hr0,H⟩ := exercise_9_15_factor θ
  obtain ⟨d,c⟩ := contDiff_one_iff_deriv.mp hr
  dsimp only
  rw [show (fun t => F (t*cos θ,t*sin θ)) = fun t => t^2 * r t from funext H]
  have D (t : ℝ) : HasDerivAt (fun t => t^2 * r t)
      (2*t*r t + t^2*deriv r t) t := by
    simpa using! (((hasDerivAt_id' t).pow 2).mul (d t).hasDerivAt)
  refine ⟨by simp [exercise_9_15_map], by simpa using D 0, ?_, ?_⟩
  · rw [show deriv (fun t => t^2*r t) = fun t => 2*t*r t+t^2*deriv r t from funext
        (fun t => (D t).deriv)]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have L := ((d.continuous.tendsto 0).const_mul 2).add
      ((continuous_id.tendsto (0:ℝ)).mul (c.tendsto 0))
    simp only [hr0, id_eq, mul_one, zero_mul, add_zero] at L
    apply (L.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    simp only [zero_add, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero, sub_zero, smul_eq_mul]
    field_simp
    <;> ring
  · have h := d.continuous.continuousAt.eventually (lt_mem_nhds (show 0 < r 0 by simp [hr0]))
    filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with t ht hp
    change t ≠ 0 at ht
    rw [H, H]
    simpa using mul_pos (sq_pos_of_ne_zero ht) hp
noncomputable abbrev StrictLineMinimum := @exercise_9_15_lines

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
