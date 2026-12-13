import Abbott.UnderstandingAnalysis.Chapter05.Derivative

namespace Abbott.UnderstandingAnalysis.Chapter05
open Set Filter Metric
open scoped Topology

variable {f g D G : ℝ → ℝ} {a b c d e L : ℝ} {A B : Set ℝ}
open Real
noncomputable def cut (p x : ℝ) := if 0 < x then x^p else 0
theorem cutZero (p : ℝ) : cut p 0 = 0 := by simp [cut]

theorem exercise_5_2_5_a (p : ℝ) : ContinuousAt (cut p) 0 ↔ 0 < p := by
  rw [continuousAt_iff_punctured_nhds,cutZero,← nhdsLT_sup_nhdsGT,tendsto_sup]
  constructor
  · intro h
    by_contra! hn
    have hu' : ∀ᶠ x in 𝓝[>] (0:ℝ), x < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
    obtain ⟨x,hx,hu,ht⟩ := (eventually_mem_nhdsWithin.and (hu'.and
        (h.2.eventually (gt_mem_nhds one_pos)))).exists
    change 0 < x at hx
    have e := Real.rpow_le_rpow_of_exponent_ge hx hu.le hn
    rw [Real.rpow_zero] at e
    exact ht.not_ge (by rwa [cut,if_pos hx])
  · intro h
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx using (if_neg (not_lt.mpr (show x < 0 from hx).le)).symm
    have t := (Real.continuousAt_rpow_const 0 p (Or.inr h.le)).tendsto
    rw [Real.zero_rpow h.ne'] at t
    refine (t.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using (if_pos (show 0 < x from hx)).symm
abbrev PositivePowerContinuous := @exercise_5_2_5_a

theorem cutSlope (p : ℝ) : (fun x => (cut p x-cut p 0)/(x-0)) = cut (p-1) := by
  funext x
  rw [cutZero,sub_zero,sub_zero,cut,cut]
  split
  · rename_i h; exact (Real.rpow_sub_one h.ne' p).symm
  · simp
theorem cutCriterion (p : ℝ) : DifferentiableAt ℝ (cut p) 0 ↔ 1 < p := by
  have he : HasDerivAt (cut p) 0 0 ↔ 1 < p := by
    rw [theorem_P156L012,cutSlope,← sub_pos,← exercise_5_2_5_a,continuousAt_iff_punctured_nhds,cutZero]
  refine ⟨fun h => he.mp ?_,fun h => (he.mpr h).differentiableAt⟩
  have t := h.hasDerivAt
  rw [theorem_P156L012,cutSlope,← nhdsLT_sup_nhdsGT,tendsto_sup] at t
  have k : Tendsto (cut (p-1)) (𝓝[<] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using (if_neg (not_lt.mpr (show x < 0 from hx).le)).symm
  have e := h.hasDerivAt
  rwa [tendsto_nhds_unique t.1 k] at e
theorem cutDerivative (hp : 1 < a) (x : ℝ) : HasDerivAt (cut a) (a*cut (a-1) x) x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [show cut (a-1) x = 0 from if_neg (not_lt.mpr h.le),mul_zero]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with y hy using if_neg (not_lt.mpr hy.le)
  · rw [cutZero,mul_zero,theorem_P156L012,cutSlope]
    simpa [cutZero] using continuousAt_iff_punctured_nhds.mp ((exercise_5_2_5_a _).mpr (sub_pos.mpr hp))
  · rw [show cut (a-1) x = x^(a-1) from if_pos h]
    refine (Real.hasDerivAt_rpow_const (Or.inl h.ne')).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds h] with y hy using if_pos hy

theorem exercise_5_2_5_b (p : ℝ) : (DifferentiableAt ℝ (cut p) 0 ↔ 1 < p) ∧
    (1 < p → Continuous (deriv (cut p))) := by
  refine ⟨cutCriterion p,fun hp => ?_⟩
  rw [show deriv (cut p) = fun x => p*cut (p-1) x from funext fun x => (cutDerivative hp x).deriv]
  apply continuous_const.mul
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with h|rfl|h
  · refine (show ContinuousAt (fun _ : ℝ => (0:ℝ)) x from continuousAt_const).congr ?_
    filter_upwards [gt_mem_nhds h] with y hy using (if_neg (not_lt.mpr hy.le)).symm
  · exact (exercise_5_2_5_a _).mpr (sub_pos.mpr hp)
  · refine (Real.continuousAt_rpow_const x (p-1) (Or.inl h.ne')).congr ?_
    filter_upwards [lt_mem_nhds h] with y hy using (if_pos hy).symm
abbrev PowerDerivativeContinuous := @exercise_5_2_5_b

theorem exercise_5_2_5_c (p : ℝ) : (Differentiable ℝ (cut p) ∧ Differentiable ℝ (deriv (cut p))) ↔ 2 < p := by
  constructor
  · rintro ⟨h,k⟩
    have hp := (cutCriterion _).mp (h 0)
    have eq : (fun x => p⁻¹ * deriv (cut p) x) = cut (p-1) := by
      funext x; rw [(cutDerivative hp x).deriv,inv_mul_cancel_left₀ (by linarith : p ≠ 0)]
    have u := (k 0).const_mul p⁻¹
    have e : DifferentiableAt ℝ (cut (p-1)) 0 := eq ▸ u
    linarith [(cutCriterion _).mp e]
  · intro h
    have hp : 1 < p := by linarith
    refine ⟨fun x => (cutDerivative hp x).differentiableAt,?_⟩
    rw [show deriv (cut p) = fun x => p*cut (p-1) x from funext fun x => (cutDerivative hp x).deriv]
    exact fun x => ((cutDerivative (by linarith : 1 < p-1) x).const_mul p).differentiableAt
abbrev TwiceDifferentiableThreshold := @exercise_5_2_5_c

theorem exercise_5_2_2_d : ∃ g : ℝ → ℝ, ∀ x, DifferentiableAt ℝ g x ↔ x = 0 := by
  let u := Chapter04.mix (fun x => x^2) (fun _ => 0)
  refine ⟨u,fun x => ⟨fun h => ?_,?_⟩⟩
  · have e : x^2 = 0 := (Chapter04.mixContinuous (continuousAt_id.pow 2)
      continuousAt_const).mp h.continuousAt
    exact sq_eq_zero_iff.mp e
  · rintro rfl
    apply HasDerivAt.differentiableAt (f' := (0:ℝ))
    rw [theorem_P156L012]
    have h : u 0 = 0 := by unfold u Chapter04.mix; split <;> norm_num
    rw [h]
    apply squeeze_zero_norm' (a := fun x : ℝ => |x|)
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have hn : x ≠ 0 := hx
      simp only [sub_zero,Real.norm_eq_abs,u,Chapter04.mix]
      split
      · rw [sq,mul_div_cancel_right₀ _ hn]
      · simp
    simpa using (continuous_abs.continuousAt (x := (0:ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))
abbrev SoleDerivative := @exercise_5_2_2_d

end Abbott.UnderstandingAnalysis.Chapter05
