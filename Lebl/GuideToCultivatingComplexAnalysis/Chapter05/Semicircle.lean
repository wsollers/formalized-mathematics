import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Examples
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Metric Filter Complex Chapter01 Chapter02 Chapter03 Chapter04
open scoped Real
open scoped Topology Interval
variable {r : ℝ}

lemma arcAbove (h : 0 < r) : MapsTo (circleMap 0 r) (Icc 0 π) {z : ℂ | -1 < z.im} := by
  intro t ht
  change -1 < (circleMap 0 r t).im
  rw [circleMap_zero_im]
  exact (neg_lt_zero.mpr one_pos).trans_le (mul_nonneg h.le (Real.sin_nonneg_of_mem_Icc ht))

lemma arcBelow (h : 0 < r) : MapsTo (circleMap 0 r) (Icc π (2*π)) {z : ℂ | z.im < 1} := by
  intro t ht
  have a := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.1)
    (show t-π ≤ π by linarith [ht.2])
  rw [Real.sin_sub_pi] at a
  change (circleMap 0 r t).im < 1
  rw [circleMap_zero_im]
  exact (mul_nonpos_of_nonneg_of_nonpos h.le (neg_nonneg.mp a)).trans_lt one_pos

lemma diameterReal (r t : ℝ) : (Edge (-r) r t).im = 0 := by
  simp [Edge,definition_3_1_12]

theorem exercise_5_3_3 (h : 1 < r) :
    τ⁻¹ * UpperSemicircleIntegral r (poleAt I) = 1 ∧
    τ⁻¹ * UpperSemicircleIntegral r (poleAt (-I)) = 0 := by
  have hr := zero_lt_one.trans h
  have m : π < 2*π := by linarith [Real.pi_pos]
  have e : -(r:ℂ) ≠ r := by
    intro j
    have t := congrArg re j
    simp at t
    linarith
  let A := {z : ℂ | z.im < 1}
  let B := {z : ℂ | -1 < z.im}
  have u : I ∉ A := by simp [A]
  have v : -I ∉ B := by simp [B]
  obtain ⟨F,D,_⟩ := p093_l25 (isOpen_lt continuous_im continuous_const)
    ⟨0,by simp [A],(convex_halfSpace_lt imCLM.toLinearMap.isLinear 1).starConvex
      (by simp [A] : (0:ℂ) ∈ A)⟩ u
  obtain ⟨G,E,_⟩ := p093_l25 (isOpen_lt continuous_const continuous_im)
    ⟨0,by simp [B],(convex_halfSpace_gt imCLM.toLinearMap.isLinear (-1)).starConvex
      (by simp [B] : (0:ℂ) ∈ B)⟩ v
  have a : MapsTo (Edge (-r) r) (Icc 0 1) A := by
    intro t _
    change (Edge (-r) r t).im < 1
    rw [diameterReal]
    exact one_pos
  have b : MapsTo (Edge (-r) r) (Icc 0 1) B := by
    intro t _
    change -1 < (Edge (-r) r t).im
    rw [diameterReal]
    norm_num
  have x := theorem_3_2_3 (p060_l03 e) a (poleContinuous u) D
  have y := theorem_3_2_3 (p060_l03 e) b (poleContinuous v) E
  have p := (p056_l47 0 hr).1.1.1
  have j := theorem_3_2_3 (Pieces.sub p le_rfl Real.pi_pos m.le)
    (arcAbove hr) (poleContinuous v) E
  have k := theorem_3_2_3 (Pieces.sub p Real.pi_pos.le m le_rfl)
    (arcBelow hr) (poleContinuous u) D
  have A₀ : circleMap 0 r 0 = r := by simp [circleMap]
  have A₁ : circleMap 0 r π = -r := by simp [circleMap,exp_pi_mul_I]
  have A₂ : circleMap 0 r (2*π) = r := by simp [circleMap,exp_two_pi_mul_I]
  simp only [A₀,A₁,A₂] at j k
  simp only [show Edge (-r) r 0 = -r by simp [Edge,definition_3_1_12],
    show Edge (-r) r 1 = r by simp [Edge,definition_3_1_12] ] at x y
  have z : I ∈ ball (0:ℂ) r := mem_ball_zero_iff.mpr (by simpa using h)
  have w : I ∉ circleMap 0 r '' Icc 0 (2*π) := by
    rw [(p056_l47 0 hr).2.1]
    exact fun i => (mem_ball.mp z).ne (mem_sphere.mp i)
  have L := lineSplit p (poleContinuous w) (left_mem_Icc.mpr Real.two_pi_pos.le)
    ⟨Real.pi_pos.le,m.le⟩ (right_mem_Icc.mpr Real.two_pi_pos.le)
  have H := (exercise_4_1_6 hr (subset_univ _)).1 z
  rw [Winding,definition_4_1_1,roundAlong,← (p056_l47 0 hr).2.2,← L,k,add_comm] at H
  unfold UpperSemicircleIntegral p134_l09 side
  rw [x,y,j]
  exact ⟨H,by ring⟩
abbrev SemicircleIndices := @exercise_5_3_3

def cauchyKernel (z : ℂ) := 1/(1+z^2)
def upperArc (r : ℝ) := Line (circleMap 0 r) 0 π cauchyKernel

theorem p134_l85 :
    (∀ r : ℝ, 1 < r → ‖upperArc r‖ ≤ r*π/(r^2-1)) ∧ Tendsto upperArc atTop (𝓝 0) := by
  have H (r : ℝ) (h : 1 < r) : ‖upperArc r‖ ≤ r*π/(r^2-1) := by
    have w := zero_lt_one.trans h
    have j : 0 < r^2-1 := by nlinarith
    rw [show r*π/(r^2-1) = (1/(r^2-1)*r)*|π-0| by rw [sub_zero,abs_of_pos Real.pi_pos]; ring]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    rw [norm_mul,deriv_circleMap,norm_mul,norm_I,mul_one,norm_circleMap_zero,abs_of_pos w,
      cauchyKernel,norm_div,norm_one]
    apply mul_le_mul_of_nonneg_right _ w.le
    apply div_le_div_of_nonneg_left zero_le_one j
    have a := norm_sub_norm_le (circleMap 0 r t ^ 2) (-1)
    simpa [norm_pow,abs_of_pos w,add_comm] using a
  refine ⟨H,squeeze_zero_norm' ?_ (show Tendsto (fun r : ℝ => (2*π)/r) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop tendsto_id)⟩
  filter_upwards [eventually_gt_atTop 2] with r hr
  refine (H r (by linarith)).trans ((div_le_div_iff₀ (by nlinarith) (by linarith)).mpr ?_)
  nlinarith [mul_nonneg (show 0 ≤ r^2-2 by nlinarith) Real.pi_pos.le]
abbrev UpperArcVanishes := p134_l85

lemma splitKernel {γ : ℝ → ℂ} {a b : ℝ} (p : RegularPath γ a b)
    (u : I ∉ γ '' Icc a b) (v : -I ∉ γ '' Icc a b) :
    Line γ a b cauchyKernel =
      I/2*Line γ a b (poleAt (-I)) - I/2*Line γ a b (poleAt I) := by
  have j := Pieces.int p (poleContinuous u)
  have k := Pieces.int p (poleContinuous v)
  unfold Line definition_3_1_3
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (k.const_mul _) (j.const_mul _)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le p.lt.le]
  intro t ht
  have m := mem_image_of_mem γ ht
  dsimp only
  rw [cauchyKernel,p134_l13 (ne_of_mem_of_not_mem m u) (ne_of_mem_of_not_mem m v),
    poleAt,poleAt,sub_neg_eq_add]
  simp only [one_div]
  ring

lemma diameterIntegral (h : 0 < r) :
    side (-r) r cauchyKernel = ((∫ x : ℝ in -r..r, 1/(1+x^2) : ℝ) : ℂ) := by
  let g := fun x : ℝ => 1/(1+x^2)
  have a := intervalIntegral.integral_comp_mul_add g (a := 0) (b := 1)
    (show 2*r ≠ 0 by positivity) (-r)
  rw [mul_zero,zero_add,mul_one,show 2*r+-r = r by ring,smul_eq_mul] at a
  have e : (∫ x in -r..r, g x) = (2*r)*(∫ t in (0:ℝ)..1, g (2*r*t+-r)) := by
    rw [a,mul_inv_cancel_left₀ (by positivity : 2*r ≠ 0)]
  unfold side Line definition_3_1_3
  change _ = Complex.ofReal (∫ x in -r..r, g x)
  rw [e,ofReal_mul,← intervalIntegral.integral_ofReal,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only; rw [(edgeD _ _ _).deriv,cauchyKernel]
  unfold g Edge definition_3_1_12
  push_cast
  ring

theorem example_5_3_6 :
    Tendsto (fun r : ℝ => ∫ x : ℝ in -r..r, 1/(1+x^2)) atTop (𝓝 π) := by
  have E : ∀ᶠ r : ℝ in atTop, side (-r) r cauchyKernel = (π:ℂ)-upperArc r := by
    filter_upwards [eventually_gt_atTop 1] with r h
    have a := zero_lt_one.trans h
    have e : -(r:ℂ) ≠ r := by
      intro j
      have t := congrArg re j
      simp at t
      linarith
    have b : I ∉ Edge (-r) r '' Icc 0 1 := by
      rintro ⟨t,_,k⟩
      have j := diameterReal r t
      rw [k,I_im] at j
      exact one_ne_zero j
    have c : -I ∉ Edge (-r) r '' Icc 0 1 := by
      rintro ⟨t,_,k⟩
      have j := diameterReal r t
      simp [k] at j
    have v (z : ℂ) (n : ‖z‖ = 1) : z ∉ circleMap 0 r '' Icc 0 π := by
      rintro ⟨t,_,rfl⟩
      rw [norm_circleMap_zero,abs_of_pos a] at n
      exact h.ne n.symm
    have P := Pieces.sub (p056_l47 0 a).1.1.1 le_rfl Real.pi_pos (by linarith [Real.pi_pos])
    obtain ⟨j₀,k₀⟩ := exercise_5_3_3 h
    have j := congrArg (τ * ·) j₀
    have k := congrArg (τ * ·) k₀
    rw [mul_inv_cancel_left₀ tau_ne,mul_one] at j
    rw [mul_inv_cancel_left₀ tau_ne,mul_zero] at k
    unfold UpperSemicircleIntegral p134_l09 side at j k
    unfold side upperArc
    rw [splitKernel (p060_l03 e) b c,splitKernel P (v I norm_I) (v (-I) (by simp))]
    unfold τ at j
    linear_combination (I/2)*k - (I/2)*j - (π:ℂ)*I_sq
  have L : Tendsto (fun r : ℝ => side (-r) r cauchyKernel) atTop (𝓝 (π:ℂ)) := by
    simpa using (tendsto_const_nhds (x := (π:ℂ)) |>.sub p134_l85.2).congr' (E.mono fun _ h => h.symm)
  apply (continuous_re.continuousAt.tendsto.comp L).congr'
  filter_upwards [eventually_gt_atTop 0] with r h
  rw [Function.comp_apply,diameterIntegral h,ofReal_re]
abbrev SymmetricCauchyIntegral := example_5_3_6

theorem p134_l118 :
    Tendsto (fun q : ℝ × ℝ => ∫ x : ℝ in q.1..q.2, 1/(1+x^2))
      (atBot ×ˢ atTop) (𝓝 π) := by
  have a : Tendsto Real.arctan atBot (𝓝 (-(π/2))) :=
    Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  have b : Tendsto Real.arctan atTop (𝓝 (π/2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  simpa [integral_one_div_one_add_sq,Function.comp_def,show π/2 - -(π/2) = π by ring]
    using (b.comp (tendsto_snd (f := atBot))).sub (a.comp (tendsto_fst (g := atTop)))
abbrev IndependentCauchyTails := p134_l118

lemma evenTails {f : ℝ → ℝ} {L : ℝ} (c : Continuous f) (e : ∀ x, f (-x) = f x)
    (s : Tendsto (fun r : ℝ => ∫ x in -r..r, f x) atTop (𝓝 L)) :
    Tendsto (fun q : ℝ × ℝ => ∫ x in q.1..q.2, f x) (atBot ×ˢ atTop) (𝓝 L) := by
  have half (r : ℝ) : (∫ x in -r..0, f x) = ∫ x in 0..r, f x := by
    simpa only [neg_zero,e] using (intervalIntegral.integral_comp_neg f (a := 0) (b := r)).symm
  have H : Tendsto (fun r : ℝ => ∫ x in 0..r, f x) atTop (𝓝 (L/2)) := by
    apply (s.div_const 2).congr'
    filter_upwards with r
    rw [← intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable (-r) 0)
      (c.intervalIntegrable 0 r),half]; ring
  have J : Tendsto (fun r : ℝ => ∫ x in r..0, f x) atBot (𝓝 (L/2)) := by
    apply (H.comp tendsto_neg_atBot_atTop).congr'
    filter_upwards with r
    simpa only [Function.comp_apply,neg_neg] using! (half (-r)).symm
  have T := (J.comp (tendsto_fst (g := atTop))).add (H.comp (tendsto_snd (f := atBot)))
  rw [add_halves] at T
  exact T.congr' (Eventually.of_forall fun q =>
    intervalIntegral.integral_add_adjacent_intervals (c.intervalIntegrable q.1 0)
      (c.intervalIntegrable 0 q.2))

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
