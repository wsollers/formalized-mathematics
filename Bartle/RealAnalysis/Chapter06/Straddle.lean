import Bartle.RealAnalysis.Chapter06.Corners

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Set Real Filter Topology Chapter04 Chapter05
variable {x c d : ℝ} {L f : ℝ → ℝ}

theorem exercise_6_1_11_a (h : ∀ t > 0, HasDerivAt L (1/t) t) (p : 0 < x) :
    HasDerivAt (fun t => L (2*t+3)) (2/(2*x+3)) x := by
  convert (h (2*x+3) (by positivity)).comp x (((hasDerivAt_id' x).const_mul 2).add_const 3)
    using 1 <;> first | rfl | ring

theorem exercise_6_1_11_b (h : ∀ t > 0, HasDerivAt L (1/t) t) (p : 0 < x) :
    HasDerivAt (fun t => L (t^2)^3) (6*L (x^2)^2/x) x := by
  convert ((h (x^2) (by positivity)).comp x (p170_l55 x)).pow 3 using 1
  all_goals first | rfl | (norm_num; field_simp; ring)

theorem exercise_6_1_11_c (h : ∀ t > 0, HasDerivAt L (1/t) t) (p : 0 < x)
    {a : ℝ} (u : 0 < a) : HasDerivAt (fun t => L (a*t)) (1/x) x := by
  convert (h (a*x) (by positivity)).comp x ((hasDerivAt_id' x).const_mul a) using 1
  all_goals first | rfl | field_simp

theorem exercise_6_1_11_d (h : ∀ t > 0, HasDerivAt L (1/t) t) (p : 0 < x)
    (u : 0 < L x) : HasDerivAt (fun t => L (L t)) (1/(x*L x)) x := by
  convert (h _ u).comp x (h _ p) using 1 <;> first | rfl | ring

theorem exercise_6_1_12_counterexample : ¬ ∃ a : ℝ, a^2 = -1 := by
  rintro ⟨a,h⟩; nlinarith [sq_nonneg a]

theorem p179_l66 {r : ℚ} (hr : 0 < r) :
    DifferentiableAt ℝ (fun x => |x|^(r:ℝ)*sin (1/x)) 0 ↔ 1 < r :=
  exercise_6_1_12_corrected hr (fun _ hx => by rw [abs_of_pos hx])
    (fun _ => le_of_eq (abs_of_nonneg (rpow_nonneg (abs_nonneg _) _)))

theorem exercise_6_1_13_a (h : HasDerivAt f d c) :
    Tendsto (fun n : ℕ => n*(f (c+1/n)-f c)) atTop (𝓝 d) := by
  have t : Tendsto reciprocal atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨reciprocalPath.1,
      (eventually_ge_atTop 1).mono fun n hn => (reciprocalPath.2 n hn).2⟩
  simpa [Function.comp_def,reciprocal,smul_eq_mul] using
    (hasDerivAt_iff_tendsto_slope_zero.mp h).comp t

theorem exercise_6_1_13_b :
    Tendsto (fun n : ℕ => n*(|(0:ℝ)+1/n|-|(0:ℝ)|)) atTop (𝓝 1) ∧
    ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  refine ⟨tendsto_nhds_of_eventually_eq ?_,p171_l22.2⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [abs_of_nonneg (by positivity : 0 ≤ 1/(n:ℝ)),hn.ne']

abbrev cubicShift (x : ℝ) := x^3+2*x+1
theorem exercise_6_1_14 {g : ℝ → ℝ} (l : Function.LeftInverse g cubicShift)
    (r : Function.RightInverse g cubicShift) :
    HasDerivAt g (1/2) 1 ∧ HasDerivAt g (1/5) 4 ∧ HasDerivAt g (1/5) (-2) := by
  have D (x : ℝ) : HasDerivAt cubicShift (3*x^2+2) x := by
    simpa [cubicShift] using ((p174_l11 x).add ((hasDerivAt_id' x).const_mul 2)).add_const 1
  obtain ⟨_,u,v,_,H⟩ := inverseWhole D (fun t => by positivity) r.surjective
  have E : u = g := funext fun x => by simpa [r x] using v (g x)
  subst u
  have h₀ := H 0
  have h₁ := H 1
  have h₂ := H (-1)
  norm_num [cubicShift] at h₀ h₁ h₂
  exact ⟨h₀,h₁,h₂⟩

theorem exercise_6_1_15 :
    (∀ y ∈ Ioo (-1:ℝ) 1, HasDerivAt arccos (-1/√(1-y^2)) y) ∧
    (∀ y ∈ ({-1,1} : Set ℝ), ¬ DifferentiableWithinAt ℝ arccos (Icc (-1) 1) y) := by
  have u : LeftInvOn arccos cos (Icc 0 π) := fun _ h => arccos_cos h.1 h.2
  refine ⟨fun _ h => by simpa [neg_div] using Real.hasDerivAt_arccos h.1.ne' h.2.ne,?_⟩
  rintro _ (rfl|rfl)
  · simpa using inverseEnd pi_pos (right_mem_Icc.mpr pi_pos.le) (mapsTo_cos _) u
      (by simpa using Real.hasDerivAt_cos π)
  simpa using inverseEnd pi_pos (left_mem_Icc.mpr pi_pos.le) (mapsTo_cos _) u
    (by simpa using Real.hasDerivAt_cos 0)

theorem exercise_6_1_16 (y : ℝ) : HasDerivAt arctan (1+y^2)⁻¹ y :=
  Real.hasDerivAt_arctan' y

theorem hint_6_1_16 (h : x ∈ Ioo (-(π/2)) (π/2)) :
    deriv arctan (tan x) = 1/(1/cos x)^2 := by
  have a := cos_pos_of_mem_Ioo h
  rw [(exercise_6_1_16 _).deriv,one_div,inv_inj,tan_eq_sin_div_cos]
  field_simp; nlinarith [sin_sq_add_cos_sq x]

theorem exercise_6_1_17 {A : Set ℝ} (hc : c ∈ A) (h : HasDerivWithinAt f d A c)
    {ε : ℝ} (p : 0 < ε) : ∃ δ > 0, ∀ u ∈ A, ∀ v ∈ A, c-δ < u → u ≤ c →
      c ≤ v → v < c+δ → |f v-f u-(v-u)*d| ≤ ε*(v-u) := by
  obtain ⟨δ,q,e⟩ := radius.mp (p170_l39.mp h) ε p
  have E (x : ℝ) (a : x ∈ A) (l : |x-c| < δ) : |f x-f c-(x-c)*d| ≤ ε*|x-c| := by
    by_cases z : x = c
    · simp [z]
    have b := mul_le_mul_of_nonneg_right (e x a z l).le (abs_nonneg (x-c))
    rw [← abs_mul,sub_mul,div_mul_cancel₀ _ (sub_ne_zero.mpr z),mul_comm d] at b
    exact b
  refine ⟨δ,q,fun u a v b l i j r => ?_⟩
  have H := (abs_sub (f v-f c-(v-c)*d) (f u-f c-(u-c)*d)).trans
    (add_le_add (E v b (abs_lt.mpr (by constructor <;> linarith)))
      (E u a (abs_lt.mpr (by constructor <;> linarith))))
  rw [abs_of_nonneg (sub_nonneg.mpr j),abs_of_nonpos (sub_nonpos.mpr i)] at H
  convert H using 2 <;> first | rfl | ring

abbrev LogAffine := @exercise_6_1_11_a
abbrev CubedLogSquare := @exercise_6_1_11_b
abbrev ScaledLog := @exercise_6_1_11_c
abbrev IteratedLog := @exercise_6_1_11_d
abbrev NegativeHalfPower := @exercise_6_1_12_counterexample
abbrev AbsoluteExtension := @p179_l66
abbrev SampledDerivative := @exercise_6_1_13_a
abbrev SampledCorner := @exercise_6_1_13_b
abbrev InverseCubicValues := @exercise_6_1_14
abbrev ArccosineDerivative := @exercise_6_1_15
abbrev ArctangentDerivative := @exercise_6_1_16
abbrev TangentReciprocal := @hint_6_1_16
abbrev StraddleLemma := @exercise_6_1_17

end
end Bartle.RealAnalysis.Chapter06
