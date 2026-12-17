import Lebl.BasicAnalysis1.Chapter04.SecantTransfer

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter04
open Set Filter Real Chapter03
open scoped Topology

def ripple (x : ℝ) := (x*wave x)^2

theorem p168_l26 (x : ℝ) : 0 ≤ ripple x ∧ ripple x ≤ x^2 := by
  have h : |x*wave x| ≤ |x| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  exact ⟨sq_nonneg _,sq_le_sq.mpr h⟩
abbrev SquaredRippleEnvelope := p168_l26

theorem p168_l38 : HasDerivAt ripple 0 0 ∧ ∀ x ≠ 0, |slope ripple 0 x| ≤ |x| := by
  have h : ripple 0 = 0 := by simp [ripple]
  constructor
  · apply hasDerivWithinAt_univ.mp
    exact exercise_4_1_12 (g := fun x => x^2) (h := fun _ => 0) (mem_univ 0)
      (by simpa using h) h (by simpa using (example_4_1_2 0).2.hasDerivWithinAt (s := univ))
      (hasDerivWithinAt_const _ _ _) (fun x _ => p168_l26 x)
  · intro x hx
    rw [slope_def_field, h, sub_zero, sub_zero, abs_div,div_le_iff₀ (abs_pos.mpr hx),
      abs_of_nonneg (p168_l26 x).1, ← sq, sq_abs]
    exact (p168_l26 x).2
abbrev SquaredRippleAtZero := p168_l38

theorem waveDerivative {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt wave (cos (1/x)*(-(x^2)⁻¹)) x :=
  (exercise_4_1_7 _).comp x (p160_l09 hx)

theorem p168_l30 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt ripple (2*wave x*(x*wave x - cos (1/x))) x := by
  have h := ((hasDerivAt_id' x).fun_mul (waveDerivative hx)).fun_pow 2
  apply h.congr_deriv
  norm_num
  field_simp
  ring
abbrev SquaredRippleAwayFromZero := @p168_l30

private theorem phaseLimit {a : ℝ} (ha : 0 < a) :
    Tendsto (deriv ripple ∘ sample a) atTop (𝓝 (2*sin a*(0*sin a - cos a))) := by
  have t := (tendsto_const_nhds (x := 2*sin a)).mul
    (((sampleZero a).mul (tendsto_const_nhds (x := sin a))).sub
      (tendsto_const_nhds (x := cos a)))
  refine t.congr' (Eventually.of_forall fun n => ?_)
  have p : 0 < sample a n := by unfold sample; positivity
  rw [Function.comp_apply,(p168_l30 p.ne').deriv,phase]
  simp [sample,one_div,cos_add_nat_mul_two_pi]

def trace (k : ℝ) (i : ℕ) := 4 / ((8*((i:ℝ)+1)+k)*π)

theorem p168_l32 :
    Tendsto (trace 1) atTop (𝓝 0) ∧ Tendsto (trace 3) atTop (𝓝 0) ∧
    Tendsto (deriv ripple ∘ trace 1) atTop (𝓝 (-1)) ∧
    Tendsto (deriv ripple ∘ trace 3) atTop (𝓝 1) := by
  have h (k : ℝ) : trace k = sample (k*π/4) ∘ (fun n : ℕ => n+1) := by
    funext n
    simp only [trace,Function.comp_apply,sample,Nat.cast_add,Nat.cast_one]
    rw [show k*π/4+((n:ℝ)+1)*(2*π) = ((8*((n:ℝ)+1)+k)*π)/4 by ring, inv_div]
  have t : Tendsto (fun n : ℕ => n+1) atTop atTop := tendsto_add_atTop_nat 1
  have l : 2*sin (π/4)*(0*sin (π/4)-cos (π/4)) = -1 := by
    rw [sin_pi_div_four,cos_pi_div_four]; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have r : 2*sin (3*π/4)*(0*sin (3*π/4)-cos (3*π/4)) = 1 := by
    rw [show 3*π/4 = π-π/4 by ring,sin_pi_sub,cos_pi_sub]
    linarith
  rw [h,h,one_mul,← l,← r]
  exact ⟨(sampleZero _).comp t,(sampleZero _).comp t,
    (phaseLimit (a := π/4) (by positivity)).comp t,
    (phaseLimit (a := 3*π/4) (by positivity)).comp t⟩
abbrev TwoQuarterPhaseLimits := p168_l32

theorem p168_l37 {g : ℝ → ℝ} (e : ∀ x ≠ 0, g x = deriv ripple x) : ¬ ContinuousAt g 0 := by
  intro h
  obtain ⟨u,v,l,r⟩ := p168_l32
  have t (k : ℝ) (p : 0 < k) (t : Tendsto (trace k) atTop (𝓝 0)) :
      Tendsto (deriv ripple ∘ trace k) atTop (𝓝 (g 0)) :=
    (h.tendsto.comp t).congr' (Eventually.of_forall fun i =>
      e _ (show trace k i ≠ 0 by unfold trace; positivity))
  linarith [tendsto_nhds_unique (t 1 zero_lt_one u) l,
    tendsto_nhds_unique (t 3 (by norm_num) v) r]
abbrev NoContinuousRepairOfRippleDerivative := @p168_l37

theorem example_4_2_12 : Differentiable ℝ ripple ∧ IsMinOn ripple univ 0 ∧
    ¬ ContinuousAt (deriv ripple) 0 ∧ ∀ δ > 0,
    (∃ x ∈ Ioo 0 δ, deriv ripple x < 0) ∧ (∃ y ∈ Ioo 0 δ, 0 < deriv ripple y) := by
  refine ⟨fun x => ?_,isMinOn_iff.mpr (fun x _ => by simpa [ripple] using (p168_l26 x).1),
    p168_l37 (fun _ _ => rfl),fun δ hδ => ?_⟩
  · by_cases e : x = 0
    · exact e.symm ▸ p168_l38.1.differentiableAt
    exact (p168_l30 e).differentiableAt
  obtain ⟨u,v,l,r⟩ := p168_l32
  obtain ⟨i,m,n⟩ := ((u.eventually (gt_mem_nhds hδ)).and
    (l.eventually (gt_mem_nhds (by norm_num : (-1:ℝ)<0)))).exists
  obtain ⟨j,p,q⟩ := ((v.eventually (gt_mem_nhds hδ)).and
    (r.eventually (lt_mem_nhds zero_lt_one))).exists
  exact ⟨⟨trace 1 i,⟨by unfold trace; positivity,m⟩,n⟩,
    ⟨trace 3 j,⟨by unfold trace; positivity,p⟩,q⟩⟩
abbrev MinimumWithOscillatingDerivative := example_4_2_12

theorem p166_l46 (δ : ℝ) (p : 0 < δ) : IsMinOn ripple (Ioo (-δ) δ) 0 ∧
    ¬ (∀ x ∈ Ioo 0 δ, 0 ≤ deriv ripple x) := by
  obtain ⟨x,m,n⟩ := (example_4_2_12.2.2.2 δ p).1
  exact ⟨example_4_2_12.2.1.on_subset (subset_univ _), fun h => n.not_ge (h x m)⟩
abbrev FirstDerivativeTestNotNecessary := p166_l46

theorem p168_l13 : ∃ g : ℝ → ℝ, HasIntermediateValues g ∧ ¬ ContinuousAt g 0 :=
  ⟨wave,example_3_3_12.2.2,example_3_3_12.2.1⟩
abbrev IntermediateValuesWithoutContinuity := p168_l13

theorem p169_l43 : ¬ ContinuousWithinAt (deriv ripple) (Icc (-1) 1) 0 ∧
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ Ioo (-1) 1 \ {0}) ∧ Tendsto u atTop (𝓝 0) ∧
      Tendsto (deriv ripple ∘ u) atTop (𝓝 (deriv ripple 0)) :=
  ⟨fun h => example_4_2_12.2.2.1 (h.continuousAt (Icc_mem_nhds (by norm_num) zero_lt_one)),
    exercise_4_2_4 (by norm_num) (fun x _ => (example_4_2_12.1 x).hasDerivAt.hasDerivWithinAt)
      (by constructor <;> norm_num)⟩
abbrev ReturningSequenceIsNotContinuity := p169_l43

end Lebl.BasicAnalysis1.Chapter04
