import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Means
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Convergence
import Mathlib.Analysis.Complex.Poisson

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Complex Filter Bornology Chapter02 Chapter03
open scoped Real
open Real (circleAverage)
open scoped Topology ComplexConjugate
variable {U : Set ℂ} {u v : ℂ → ℝ} {f : ℂ → ℂ} {p : ℂ} {R r : ℝ}

theorem exercise_7_2_1 (t : ℝ) (h : ∀ ε > 0, ∃ δ > 0, ∀ r θ : ℝ,
    |θ-t| < δ → 1-δ < r → r ≤ 1 →
    |u (circleMap 0 r θ)-u (circleMap 0 1 t)| < ε) :
    ContinuousWithinAt u (closedBall 0 1) (circleMap 0 1 t) := by
  let z := circleMap 0 1 t
  have n : ‖z‖ = 1 := by simp [z,circleMap,norm_exp]
  have b : z ≠ 0 := norm_pos_iff.mp (n.symm ▸ one_pos)
  have c : ContinuousAt (fun w => arg (w/z)) z :=
    (continuousAt_arg (by simpa [div_self b] using one_mem_slitPlane)).comp
      (continuousAt_id.div_const z)
  apply Metric.tendsto_nhds.mpr
  intro ε a
  obtain ⟨δ,d,k⟩ := h ε a
  have A : |arg (z/z)| < δ := by simpa [div_self b]
  have B : 1-δ < ‖z‖ := by linarith
  filter_upwards [self_mem_nhdsWithin, (c.abs.continuousWithinAt.eventually (gt_mem_nhds A)),
    (continuous_norm.continuousWithinAt.eventually (lt_mem_nhds B))] with w hw l j
  have e : circleMap 0 ‖w‖ (arg (w/z)+t) = w := by
    have s := norm_mul_exp_arg_mul_I (w/z)
    rw [norm_div,n,div_one] at s
    simp only [circleMap,zero_add,ofReal_add,add_mul,Complex.exp_add,← mul_assoc,s]
    simpa [z,circleMap] using div_mul_cancel₀ w b
  rw [Real.dist_eq]
  simpa only [e] using k ‖w‖ (arg (w/z)+t) (by simpa using l) j
    (by simpa [mem_closedBall] using hw)
abbrev PolarContinuityAtRim := @exercise_7_2_1

theorem exercise_7_2_3 (k : ContinuousOn f (sphere 0 1)) :
    ∃ F : ℂ → ℂ, Holomorphic F (ball 0 1) ∧ ∃ g : ℂ → ℝ, ContinuousOn g (closedBall 0 1) ∧
      EqOn (re ∘ F) g (ball 0 1) ∧ EqOn g (re ∘ f) (sphere 0 1) := by
  obtain ⟨d,e⟩ := schwarzData one_pos (continuous_re.comp_continuousOn k)
  obtain ⟨_,c,t⟩ := theorem_7_2_3 (continuous_re.comp_continuousOn k)
  exact ⟨_,d,_,c,e,t⟩
abbrev PrescribeRealTrace := @exercise_7_2_3

def p175_l21 (p : ℂ) (r : ℝ) (f : ℂ → ℂ) :=
  pair (extension p r (re ∘ f)) (extension p r (im ∘ f))
abbrev ComplexPoisson := p175_l21

theorem p175_l25 (a : 0 < r) (k : ContinuousOn f (sphere p r)) :
    ContinuousOn (ComplexPoisson p r f) (closedBall p r) ∧
    EqOn (ComplexPoisson p r f) f (sphere p r) ∧
    ∀ z ∈ ball p r, ComplexPoisson p r f z = circleAverage (poissonKernel p z • f) p r := by
  obtain ⟨_,c,e⟩ := corollary_7_2_4 a (continuous_re.comp_continuousOn k)
  obtain ⟨_,d,t⟩ := corollary_7_2_4 a (continuous_im.comp_continuousOn k)
  refine ⟨(continuous_ofReal.comp_continuousOn c).add
    ((continuous_ofReal.comp_continuousOn d).mul continuousOn_const),?_,?_⟩
  · intro z hz
    simp [ComplexPoisson,p175_l21,pair,e hz,t hz]
  intro z hz
  have j := ((kernelCont hz).smul k).circleIntegrable a.le
  apply Complex.ext
  · rw [← reCLM_apply,← reCLM_apply,← reCLM.circleAverage_comp_comm j]
    simp [ComplexPoisson,p175_l21,pair,extension,hz,Function.comp_def,Pi.mul_def]
  · rw [← imCLM_apply,← imCLM_apply,← imCLM.circleAverage_comp_comm j]
    simp [ComplexPoisson,p175_l21,pair,extension,hz,Function.comp_def,Pi.mul_def]
abbrev ComplexBoundaryContinuity := @p175_l25

theorem p175_l23 (a : 0 < r) (k : ContinuousOn f (closedBall p r))
    (d : DifferentiableOn ℂ f (ball p r)) :
    EqOn (ComplexPoisson p r f) f (ball p r) ∧
    EqOn (ComplexPoisson p r f) (transform p r f) (ball p r) := by
  have D : DiffContOnCl ℂ f (ball p r) := ⟨d,k.mono closure_ball_subset_closedBall⟩
  have t : EqOn (ComplexPoisson p r f) f (ball p r) := fun z hz =>
    ((p175_l25 a (k.mono sphere_subset_closedBall)).2.2 z hz).trans
      (D.circleAverage_poissonKernel_smul hz)
  exact ⟨t,fun z hz => (t hz).trans (exercise_3_2_27 k d hz)⟩
abbrev TwoReproducingTransforms := @p175_l23

theorem p175_l26 (a : 0 < r) (k : ContinuousOn f (sphere p r))
    (n : ¬∃ F, ContinuousOn F (closedBall p r) ∧ Holomorphic F (ball p r) ∧
      EqOn F f (sphere p r)) :
    ¬EqOn (ComplexPoisson p r f) (transform p r f) (ball p r) :=
  fun e => n ⟨_,(p175_l25 a k).1,fun z hz => (corollary_3_4_3 k z hz).congr_of_eventuallyEq
    (e.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)),(p175_l25 a k).2.1⟩
abbrev DistinguishNonanalyticTrace := @p175_l26

theorem p175_l28 (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) :
    ComplexPoisson 0 1 (fun w => w+conj w) z = z+conj z ∧
    transform 0 1 (fun w => w+conj w) z = z := by
  have k : ContinuousOn re (closedBall (0:ℂ) 1) := continuous_re.continuousOn
  have h := p169_l48.1.mono (subset_univ (ball (0:ℂ) 1))
  constructor
  · have t := p175_l04 (h.add h) (k.add k) (ball_subset_closedBall hz)
    have q := p175_l04 (p169_l48.1.mono (subset_univ (ball (0:ℂ) 1)) |>.sub h)
      (k.sub k) (ball_subset_closedBall hz)
    have A : re ∘ (fun w => w+conj w) = re + re := by ext; simp
    have B : im ∘ (fun w => w+conj w) = re - re := by ext; simp
    simp only [ComplexPoisson,p175_l21,pair,A,B,t,q,Complex.ext_iff]
    simp [extension,hz,show (0 : ℂ → ℝ) = (fun _ => 0) from rfl,Real.circleAverage_const]
  · have j (w) (hw : w ∈ sphere (0:ℂ) 1) : w-z ≠ 0 :=
      sub_ne_zero.mpr fun e => (mem_ball.mp hz).ne (e ▸ mem_sphere.mp hw)
    have A := exercise_3_2_27 (f := id) continuousOn_id differentiableOn_id hz
    have B := exercise_3_4_1.1 hz
    unfold transform at A B ⊢
    simp_rw [add_div]
    erw [circleIntegral.integral_add
      ((continuousOn_id.div (continuousOn_id.sub continuousOn_const) j).circleIntegrable zero_le_one)
      ((continuous_conj.continuousOn.div (continuousOn_id.sub continuousOn_const) j).circleIntegrable zero_le_one),
      mul_add,B,Pi.zero_apply,add_zero]
    exact A.symm
abbrev TwoModeTrace := p175_l28

def p176_l18 (U : Set ℂ) (u : ℂ → ℝ) :=
  ContinuousOn u (closure U) ∧ Harmonic u U ∧ (∀ z ∈ U, 0 < u z) ∧ EqOn u 0 (frontier U)
abbrev Martin := p176_l18

theorem exercise_7_2_7_a : Martin {z | 0 < z.im} im :=
  ⟨continuous_im.continuousOn,fun _ _ => (analyticAt_id (𝕜 := ℂ)).harmonicAt_im,
    fun _ h => h,fun _ hz => (show (0:ℝ) = _ from
      frontier_lt_subset_eq continuous_const continuous_im hz).symm⟩
abbrev HeightMartin := exercise_7_2_7_a

theorem exercise_7_2_5 : ∃ f g, Dirichlet {z | 0 < z.im} 0 f ∧
    Dirichlet {z | 0 < z.im} 0 g ∧ f I ≠ g I :=
  ⟨im,0,⟨continuousOn_const,exercise_7_2_7_a.1,exercise_7_2_7_a.2.1,exercise_7_2_7_a.2.2.2⟩,
    ⟨continuousOn_const,continuousOn_const,hc 0,fun _ _ => rfl⟩,by simp⟩
abbrev HalfPlaneNonuniqueness := exercise_7_2_5

def stripEnd : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ z.im < 1}

theorem exercise_7_2_7_b :
    Martin stripEnd (fun z => (Real.exp (π*z.re) - Real.exp (-π*z.re))*Real.sin (π*z.im)) := by
  let G := fun z : ℂ => exp (π*z) + exp (-π*z)
  refine ⟨by fun_prop,?_,?_,?_⟩
  · intro z _
    apply (InnerProductSpace.harmonicAt_congr_nhds _).mp
      (show AnalyticAt ℂ G z by unfold G; fun_prop).harmonicAt_im
    filter_upwards with w
    simp [G,exp_im,neg_mul,sub_mul]; ring
  · rintro z ⟨x,y,b⟩
    exact mul_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])))
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos y)
        (mul_lt_of_lt_one_right Real.pi_pos b))
  intro z hz
  have e : z.re = 0 ∨ z.im = 0 ∨ z.im = 1 := by
    have j : stripEnd = {w | 0 < w.re} ∩ ({w | 0 < w.im} ∩ {w | w.im < 1}) := rfl
    rw [j] at hz
    rcases frontier_inter_subset _ _ hz with h | h
    · exact Or.inl (Eq.symm (frontier_lt_subset_eq continuous_const continuous_re h.1))
    right
    rcases frontier_inter_subset _ _ h.2 with t | t
    · exact Or.inl (Eq.symm (frontier_lt_subset_eq continuous_const continuous_im t.1))
    exact Or.inr (frontier_lt_subset_eq continuous_im continuous_const t.2)
  rcases e with e | e | e <;> simp [e]
abbrev StripMartin := exercise_7_2_7_b

theorem exercise_7_2_7_c_corrected (o : IsOpen U) (b : IsBounded U) (n : U.Nonempty) :
    ¬∃ u, Martin U u := by
  rintro ⟨u,k,h,l,e⟩
  obtain ⟨p,hp⟩ := n
  exact (l p hp).ne' (proposition_7_2_1 o b k h continuousOn_const (hc 0) e (subset_closure hp))
abbrev NoBoundedMartinDomain := @exercise_7_2_7_c_corrected

theorem exercise_7_2_8 (a : 0 < r) (b : r < R) (x y : ℝ) :
    let u := fun z : ℂ => x + ((y-x)/(Real.log R-Real.log r))*(Real.log ‖z‖-Real.log r)
    ContinuousOn u {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} ∧ Harmonic u {z | r < ‖z‖ ∧ ‖z‖ < R} ∧
      (∀ z, ‖z‖ = r → u z = x) ∧ (∀ z, ‖z‖ = R → u z = y) := by
  have k : Harmonic (fun z => Real.log ‖z‖) {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ R} :=
    p167_l25.1.mono fun z hz => norm_pos_iff.mp (a.trans_le hz.1)
  have l := (hc x).add ((k.sub (hc (Real.log r))).const_smul
    (c := (y-x)/(Real.log R-Real.log r)))
  exact ⟨l.contDiffOn.continuousOn,l.mono (fun z hz => ⟨hz.1.le,hz.2.le⟩),
    fun z hz => by simp [hz],fun z hz => by
      dsimp only; rw [hz,div_mul_cancel₀ _ (sub_ne_zero.mpr (Real.log_lt_log a b).ne')]; ring⟩
abbrev AnnularInterpolation := @exercise_7_2_8

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
