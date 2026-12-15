import Bartle.RealAnalysis.Chapter10.DirichletIntegral

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter07 Set Real Filter Topology MeasureTheory
open scoped Classical
variable {a t s : ℝ}

abbrev damped := Laplace sinc

theorem hint_10_4_10_a (p : 0 < a) (q : a ≤ t) (x : ℝ) (i : 0 ≤ x) : |lap sinc t x| ≤ exp (-a*x) :=
  (kernelBound (p.le.trans q) i).1.trans (exp_le_exp.mpr (by nlinarith))

theorem exercise_10_4_10_a (p : 0 < a) : (∀ t > a, HasRay (lap sinc t) 0 (damped t)) ∧
    ContinuousOn damped (Ioi a) ∧ Tendsto damped atTop (𝓝 0) := by
  have A := example_10_4_6_d continuous_sinc.continuousOn (fun x _ => abs_sinc_le_one x) p
  refine ⟨A.1,A.2,?_⟩
  apply squeeze_zero_norm' _ (tendsto_const_nhds.div_atTop tendsto_id (a := (1:ℝ)))
  filter_upwards [eventually_gt_atTop a] with t i
  have H := rayBridge.mp (exercise_10_3_9_a (p.trans i)).1
  have E := rayUnique (rayFromInt H) (exercise_10_3_9_b (p.trans i))
  change ‖damped t‖ ≤ 1/t; rw [← E]; exact norm_integral_le_of_norm_le H ((ae_restrict_mem measurableSet_Ioi).mono fun x j => by
    simpa using (kernelBound (p.trans i).le (le_of_lt j)).1)

theorem exercise_10_4_10_b (p : 0 < t) : HasDerivAt damped (-1/(t^2+1)) t := by
  obtain ⟨H,K⟩ := example_10_4_6_e continuous_sinc.continuousOn (fun x _ => abs_sinc_le_one x)
    (half_pos p) (half_lt_self p)
  have W : lapD sinc t = fun x => (-1)*(exp (-t*x)*sin x) := funext fun x => by
    rw [(lapSlope sinc t x).unique (p317_l55 t x)]; ring
  rw [W] at H K; rw [rayUnique H ((exercise_10_4_9 p).scale (-1))] at K; simpa [div_eq_mul_inv] using K

theorem zeroOnSegment {F : ℝ → ℝ} (i : a < t) (C : ContinuousOn F (Icc a t))
    (D : ∀ x ∈ Ioo a t, HasDerivAt F 0 x) : F t = F a := by
  obtain ⟨_,_,z⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) i C D
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp z.symm).resolve_right (sub_ne_zero.mpr i.ne'))

theorem hint_10_4_10_c (p : 0 < t) (q : 0 < s) : damped s-damped t = arctan t-arctan s := by
  let H x := damped x+arctan x
  have D (x) (i : 0 < x) : HasDerivAt H 0 x := by
    convert! (exercise_10_4_10_b i).add (hasDerivAt_arctan x) using 1; rw [add_comm (x^2)]; ring
  have K {x y : ℝ} (i : 0 < x) (j : x < y) := zeroOnSegment (F := H) j
    (fun _ k => (D _ (i.trans_le k.1)).continuousAt.continuousWithinAt) (fun _ k => D _ (i.trans k.1))
  rcases lt_trichotomy s t with i|i|i
  · have W := K q i; unfold H at W; linarith
  · simp [i]
  have W := K p i; unfold H at W; linarith

theorem exercise_10_4_10_c (p : 0 < t) : damped t = π/2-arctan t := by
  have T := ((exercise_10_4_10_a p).2.2.sub_const (damped t))
  have K := (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_sub (arctan t)
  have E := tendsto_nhds_unique T (K.congr' ((eventually_gt_atTop 0).mono fun x i => (hint_10_4_10_c p i).symm)); linarith

theorem exercise_10_4_10_d (c : ℝ) : ∃ F : ℝ → ℝ, EqOn F damped (Ioi 0) ∧ F 0 = c ∧
    Tendsto F (𝓝[>] 0) (𝓝 (π/2)) := by
  refine ⟨fun x => if 0 < x then damped x else c,fun x i => if_pos i,by simp,?_⟩
  have T := (continuous_arctan.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.const_sub (π/2)
  simp at T; exact T.congr' ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).mono fun x i => by dsimp only; rw [if_pos i,exercise_10_4_10_c i])

def bell (x : ℝ) := exp (-(x^2))
def bellArea (t : ℝ) := J bell 0 t
def auxKernel (t x : ℝ) := exp (-(t^2)*(x^2+1))/(x^2+1)
def auxG (t : ℝ) := ∫ x, auxKernel t x ∂localVol 0 1

theorem bellD (t : ℝ) : HasDerivAt bellArea (bell t) t := by
  have H : Continuous bell := by unfold bell; fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (H.intervalIntegrable ..) (H.stronglyMeasurableAtFilter _ _) H.continuousAt

theorem auxBound (t x : ℝ) : |auxKernel t x| ≤ 1/(1+x^2) := by
  rw [auxKernel,abs_div,abs_of_pos (exp_pos _),abs_of_pos (by positivity : 0<x^2+1),add_comm 1]
  exact div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by nlinarith [sq_nonneg (t*x)])) (by positivity)

theorem p322_l84 (t x : ℝ) : HasDerivAt (fun r => auxKernel r x) (-2*t*exp (-(t^2)*(x^2+1))) t ∧
    |-2*t*exp (-(t^2)*(x^2+1))| ≤ 2 := by
  constructor
  · convert! (((((hasDerivAt_id' t).pow 2).neg.mul_const (x^2+1)).exp).div_const (x^2+1)) using 1
    simp only [Pi.neg_apply,Pi.pow_apply]; field_simp; ring
  rw [abs_mul,abs_mul,abs_of_pos (exp_pos _),abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),neg_mul,exp_neg,
    ← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  nlinarith [add_one_le_exp (t^2*(x^2+1)),sq_nonneg (|t|-1),sq_abs t,sq_nonneg (t*x)]

theorem auxDerivative (t : ℝ) : HasDerivAt auxG (∫ x, -2*t*exp (-(t^2)*(x^2+1)) ∂localVol 0 1) t := by
  let d (s x : ℝ) := -2*s*exp (-(s^2)*(x^2+1))
  have J (s : ℝ) : Continuous (auxKernel s) := by unfold auxKernel; fun_prop (disch := first | positivity | intro x; positivity)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := auxKernel) (F' := d)
    (Ioo_mem_nhds (by linarith : t-1<t) (by linarith : t<t+1)) (Eventually.of_forall fun r => (J r).aestronglyMeasurable)
    ((J t).continuousOn.integrableOn_Icc) (show Continuous (d t) by unfold d; fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun x r _ => by simpa [d] using (p322_l84 r x).2)
    (integrable_const (μ := localVol 0 1) (2:ℝ)) (Eventually.of_forall fun x r _ => (p322_l84 r x).1)).2

theorem exercise_10_4_11_a : ContinuousOn auxG (Ici 0) ∧ auxG 0 = π/4 ∧ Tendsto auxG atTop (𝓝 0) := by
  have C (t : ℝ) : Continuous (auxKernel t) := by unfold auxKernel; fun_prop (disch := first | positivity | intro x; positivity)
  refine ⟨fun t _ => (auxDerivative t).continuousAt.continuousWithinAt,?_,?_⟩
  · have H := theorem_10_1_2 zero_le_one (fromBochner zero_lt_one ((C 0).continuousOn.integrableOn_Icc))
      ((atanPrefix zero_lt_one).congr (g := auxKernel 0) (fun _ _ => by simp [auxKernel]))
    simpa [auxG,arctan_one] using H
  have H := tendsto_integral_filter_of_dominated_convergence (μ := localVol 0 1) (l := atTop) (F := auxKernel)
    (f := fun _ => 0) (fun x => 1/(1+x^2)) (Eventually.of_forall fun t => (C t).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun x => by simpa using auxBound t x)
    ((show Continuous (fun x : ℝ => 1/(1+x^2)) by fun_prop (disch := first | positivity | intro x; positivity)).continuousOn.integrableOn_Icc)
    (Eventually.of_forall fun x => by
      have W := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0) (α := ℝ)).atTop_mul_const (by positivity : 0<x^2+1)
      simpa [auxKernel,neg_mul] using (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp W)).div_const (x^2+1))
  unfold auxG; simpa using H

theorem exercise_10_4_11_b (i : 0 ≤ t) : HasDerivAt auxG (-2*bell t*(t*J (fun x => bell (t*x)) 0 1)) t ∧
    t*J (fun x => bell (t*x)) 0 1 = bellArea t := by
  have C : Continuous (fun x => bell (t*x)) := by unfold bell; fun_prop
  have H := ofR zero_lt_one (theorem_7_2_6 zero_lt_one C.continuousOn)
  have J₁ := (H.scale t).val zero_le_one
  have J₂ := interiorFTC zero_lt_one (F := fun x => bellArea (t*x)) (f := fun x => t*bell (t*x))
    (fun x _ => ((bellD _).comp x ((hasDerivAt_id' x).const_mul t)).continuousAt.continuousWithinAt)
    (fun x _ => by simpa [Function.comp_def,mul_comm] using (bellD _).comp x ((hasDerivAt_id' x).const_mul t))
  refine ⟨?_,by simpa [bellArea,J] using (J₁.symm.trans (J₂.val zero_le_one))⟩
  convert auxDerivative t using 1
  have V := (H.scale t).scale (-2*bell t)
  apply theorem_10_1_2 zero_le_one _ (fromBochner zero_lt_one
    ((show Continuous (fun x : ℝ => -2*t*exp (-(t^2)*(x^2+1))) by fun_prop).continuousOn.integrableOn_Icc))
  apply V.congr; intro x _; unfold bell; dsimp only; rw [show -(t^2)*(x^2+1) = -(t^2)+ -((t*x)^2) by ring,exp_add]; ring

theorem exercise_10_4_11_c (i : 0 ≤ t) : HasDerivAt (fun x => bellArea x^2) (2*bell t*bellArea t) t ∧
    HasDerivAt (fun x => bellArea x^2+auxG x) 0 t ∧ bellArea t^2+auxG t = π/4 := by
  have A (x : ℝ) : HasDerivAt (fun x => bellArea x^2) (2*bell x*bellArea x) x := by
    convert! (bellD x).pow 2 using 1; ring
  have B (x : ℝ) (j : 0 ≤ x) : HasDerivAt (fun r => bellArea r^2+auxG r) 0 x := by
    obtain ⟨D,E⟩ := exercise_10_4_11_b j; rw [E] at D; convert! (A x).add D using 1; ring
  refine ⟨A _,B _ i,?_⟩
  have Z : bellArea 0 = 0 := by simp [bellArea,J]
  rcases i.eq_or_lt with rfl|h
  · simp [Z,exercise_10_4_11_a.2.1]
  rw [zeroOnSegment h (F := fun x => bellArea x^2+auxG x) (fun _ j => (B _ j.1).continuousAt.continuousWithinAt)
    (fun _ j => B _ j.1.le),Z,exercise_10_4_11_a.2.1]; ring

theorem exercise_10_4_11_d : Tendsto (fun t => bellArea t^2) atTop (𝓝 (π/4)) ∧ HasRay bell 0 (√π/2) := by
  have H : Tendsto (fun t => bellArea t^2) atTop (𝓝 (π/4)) := by
    have z := exercise_10_4_11_a.2.2.const_sub (π/4); rw [sub_zero] at z
    exact z.congr' ((eventually_ge_atTop 0).mono fun t i => by linarith [(exercise_10_4_11_c i).2.2])
  have C : Continuous bell := by unfold bell; fun_prop
  have T (t : ℝ) (i : 0 < t) := ofR i (theorem_7_2_6 i C.continuousOn)
  refine ⟨H,theorem_10_3_2.mpr ⟨fun _ j => ⟨_,T _ j⟩,?_⟩⟩
  have W := H.sqrt; rw [sqrt_div pi_pos.le,show √(4:ℝ)=2 by rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num] at W
  apply W.congr'; filter_upwards [eventually_gt_atTop 0] with t i
  have K : 0 ≤ GI bell 0 t := G.pos ⟨_,T _ i⟩ i.le (fun _ _ => (exp_pos _).le)
  rw [bellArea,← (T _ i).val i.le,sqrt_sq K]

abbrev DampedSincContinuity := @exercise_10_4_10_a
abbrev DampedSincDerivative := @exercise_10_4_10_b
abbrev DampedSincFormula := @exercise_10_4_10_c
abbrev MissingZeroContinuity := @exercise_10_4_10_d
abbrev GaussianAuxiliaryLimits := @exercise_10_4_11_a
abbrev GaussianKernelDerivativeBound := @p322_l84
abbrev GaussianAuxiliaryDerivative := @exercise_10_4_11_b
abbrev GaussianConstantSum := @exercise_10_4_11_c
abbrev GaussianHalfLine := @exercise_10_4_11_d
abbrev DampedSincMajorant := @hint_10_4_10_a
abbrev DampedSincDifferences := @hint_10_4_10_c

end
end Bartle.RealAnalysis.Chapter10
