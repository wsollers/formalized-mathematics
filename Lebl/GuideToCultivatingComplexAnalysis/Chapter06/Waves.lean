import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Ascoli
import Lebl.BasicAnalysis2.Chapter11.FourierExercises
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Set Metric Filter MeasureTheory Complex
open scoped Topology Real FourierTransform

variable {a b : ℝ} {σ : ℕ → ℕ} {f : ℝ → ℝ}

private lemma oscillate {ω : ℕ → ℝ} (w : Tendsto ω atTop atTop) :
    Tendsto (fun n => ∫ x in Icc a b, exp (↑(ω n*x)*I)*(f x : ℂ)) atTop (𝓝 0) := by
  have t : Tendsto (fun n => -(ω n / (2*π))) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp (w.atTop_div_const
      (by positivity : 0 < 2*π))).mono_right atBot_le_cocompact
  apply ((Real.tendsto_integral_exp_smul_cocompact
    ((Icc a b).indicator fun x => (f x : ℂ))).comp t).congr'
  filter_upwards with n
  rw [Function.comp_apply,← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Icc a b
  · simp only [indicator_of_mem hx,Circle.smul_def,smul_eq_mul,Real.fourierChar_apply,
      show 2*π * -(x * -(ω n/(2*π))) = ω n*x by field_simp <;> ring]
  simp [hx]

private lemma phaseInt {μ : Measure ℝ} (k : Integrable f μ) (r : ℝ) :
    Integrable (fun x => exp (↑(r*x)*I)*(f x : ℂ)) μ := by
  apply k.norm.mono' (((show Continuous (fun x : ℝ => exp (↑(r*x)*I)) by
    fun_prop).aestronglyMeasurable.mul k.ofReal.aestronglyMeasurable))
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul,norm_exp_ofReal_mul_I,one_mul]
  exact le_of_eq (norm_real _)

private lemma sineLimitData (s : StrictMono σ)
    (t : ∀ x ∈ Icc a b, Tendsto (fun n => Real.sin (σ n*x)) atTop (𝓝 (f x))) :
    IntegrableOn f (Icc a b) ∧ ∀ᵐ x ∂volume.restrict (Icc a b), ‖f x‖ ≤ 1 := by
  have h : ∀ᵐ x ∂volume.restrict (Icc a b), Tendsto
      (fun n => Real.sin (σ n*x)) atTop (𝓝 (f x)) :=
    (ae_restrict_mem measurableSet_Icc).mono t
  have u := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (show Continuous (fun x : ℝ => Real.sin (σ n*x)) by fun_prop).aestronglyMeasurable) h
  have v := h.mono fun x hx => le_of_tendsto hx.norm
    (Eventually.of_forall fun n => Real.abs_sin_le_one _)
  exact ⟨(integrableOn_const (s := Icc a b) (C := (1:ℝ)) (hs := measure_Icc_lt_top.ne)).mono' u v,v⟩

theorem exercise_6_1_4_hint (s : StrictMono σ)
    (t : ∀ x ∈ Icc a b, Tendsto (fun n => Real.sin (σ n*x)) atTop (𝓝 (f x))) :
    f =ᵐ[volume.restrict (Icc a b)] 0 := by
  let μ := volume.restrict (Icc a b)
  obtain ⟨k,v⟩ := sineLimitData s t
  have l : Tendsto (fun n => ∫ x, Real.sin (σ n*x)*f x ∂μ) atTop (𝓝 0) := by
    have q := (Complex.continuous_im.tendsto 0).comp
      (oscillate (a := a) (b := b) (f := f) (tendsto_natCast_atTop_atTop.comp s.tendsto_atTop))
    rw [Complex.zero_im] at q
    apply q.congr'
    filter_upwards with n
    have e := integral_im (phaseInt (μ := μ) k (σ n))
    simpa [Function.comp_def,RCLike.im_to_complex,Complex.mul_im,Complex.exp_im,μ]
      using e.symm
  have d : Tendsto (fun n => ∫ x, Real.sin (σ n*x)*f x ∂μ) atTop
      (𝓝 (∫ x, f x*f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun n => (show Continuous (fun x : ℝ => Real.sin (σ n*x)) by
        fun_prop).aestronglyMeasurable.mul k.aestronglyMeasurable) k.norm ?_
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx => (t x hx).mul_const _)
    intro n
    filter_upwards with x
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  have i : Integrable (fun x => f x*f x) μ :=
    k.norm.mono' (k.aestronglyMeasurable.mul k.aestronglyMeasurable) (v.mono fun x hx =>
      by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hx)
  have z := (integral_eq_zero_iff_of_nonneg (fun x => mul_self_nonneg (f x)) i).mp
    (tendsto_nhds_unique d l)
  filter_upwards [z] with x hx
  simpa using hx
abbrev SineLimitVanishes := @exercise_6_1_4_hint

theorem exercise_6_1_4_nondegenerate (ab : a < b) (s : StrictMono σ) :
    ¬∃ f : ℝ → ℝ, ∀ x ∈ Icc a b, Tendsto (fun n => Real.sin (σ n*x)) atTop (𝓝 (f x)) := by
  rintro ⟨g,t⟩
  let μ := volume.restrict (Icc a b)
  have k : Integrable (fun _ => (1:ℝ)) μ := integrable_const _
  have w := (tendsto_natCast_atTop_atTop (R := ℝ)).comp s.tendsto_atTop
  have q := (Complex.continuous_re.tendsto 0).comp
    (oscillate (a := a) (b := b) (f := fun _ => 1) (w.const_mul_atTop (by norm_num : (0:ℝ)<2)))
  have l : Tendsto (fun n => ∫ x, Real.cos (2*(σ n*x)) ∂μ) atTop (𝓝 0) := by
    rw [Complex.zero_re] at q
    apply q.congr'
    filter_upwards with n
    simpa [Function.comp_def,RCLike.re_to_complex,Complex.exp_re,μ,← mul_assoc] using
      (integral_re (phaseInt k (2*σ n))).symm
  have r : Tendsto (fun n => ∫ x, Real.cos (2*(σ n*x)) ∂μ) atTop (𝓝 (∫ _, (1:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence _ (fun n =>
      (show Continuous (fun x : ℝ => Real.cos (2*(σ n*x))) by fun_prop).aestronglyMeasurable)
      k (fun n => ae_of_all _ fun x => Real.abs_cos_le_one _) ?_
    filter_upwards [exercise_6_1_4_hint s t,ae_restrict_mem measurableSet_Icc] with x hx h
    have u := t x h
    rw [hx,Pi.zero_apply] at u
    simpa [Real.cos_two_mul_eq_one_sub] using
      (tendsto_const_nhds (x := (1:ℝ))).sub ((u.pow 2).const_mul 2)
  have e := tendsto_nhds_unique r l
  simpa [μ,Real.volume_real_Icc,ab.le,sub_ne_zero.mpr ab.ne'] using e
abbrev NoPointwiseSineSubsequence := @exercise_6_1_4_nondegenerate

theorem exercise_6_1_4_counterexample :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ x ∈ Icc (0:ℝ) 0,
      Tendsto (fun n => Real.sin (σ n*x)) atTop (𝓝 0) := by
  refine ⟨fun n => n+1,strictMono_nat_of_lt_succ (by intro; omega),?_⟩
  intro x h
  rw [le_antisymm h.2 h.1]
  simp
abbrev DegenerateSineInterval := exercise_6_1_4_counterexample

theorem p149_l03 :
    JointBound (fun (n : ℕ) (x : ℝ) => Real.sin ((n+1:ℕ)*x)) ∧
    ∀ s : ℕ → ℕ, StrictMono s → ¬∃ g : ℝ → ℝ, ∀ x,
      Tendsto (fun n => Real.sin ((s n+1:ℕ)*x)) atTop (𝓝 (g x)) :=
  ⟨⟨1,fun _ _ => Real.abs_sin_le_one _⟩,fun s h ⟨g,t⟩ =>
    exercise_6_1_4_nondegenerate (a := 0) (b := 1) (σ := fun n => s n+1)
      one_pos (fun _ _ e => Nat.succ_lt_succ (h e))
      ⟨g,fun x _ => t x⟩⟩
abbrev SineObstruction := p149_l03

theorem exercise_6_1_9 (f d : ℕ → ℝ → ℂ)
    (h : ∀ n x, x ∈ Icc (0:ℝ) 1 → HasDerivWithinAt (f n) (d n x) (Icc 0 1) x)
    {M : ℝ} (m : 0 < M) (b : ∀ n x, x ∈ Icc (0:ℝ) 1 → ‖d n x‖ ≤ M)
    (p : PointBound fun n (x : Icc (0:ℝ) 1) => f n x) :
    ∃ g : C(Icc (0:ℝ) 1,ℂ), ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoUniformly (fun i x => f (σ i) x.val) g atTop := by
  let a : Icc (0:ℝ) 1 := ⟨0,by simp⟩
  obtain ⟨L,l⟩ := p a
  exact BasicAnalysis2.Chapter11.corollary_11_6_11 f d h ⟨M,m.le⟩ b a L l
abbrev BoundedDerivativeSelection := @exercise_6_1_9

open BasicAnalysis2.Chapter11 in
theorem exercise_6_1_10 :
    JointBound (fun i => pinch (i+1)) ∧ (∀ x, Tendsto (fun n => pinch (n+1) x) atTop (𝓝 0)) ∧
    ¬ TendstoUniformly (fun n => pinch (n+1)) 0 atTop ∧
    ¬ Equicontinuous (fun n => pinch (n+1)) := by
  obtain ⟨⟨M,b⟩,t,_,s⟩ := exercise_11_6_1
  have u := s (fun n => n+1) (strictMono_nat_of_lt_succ fun _ => by omega)
  refine ⟨⟨M,fun i => b (i+1)⟩,fun x => (t x).comp (tendsto_add_atTop_nat 1),
    fun h => u ⟨_,h⟩,fun h => ?_⟩
  exact u ⟨0,exercise_11_6_7 (proposition_6_1_4 h) (fun x =>
    (t x).comp (tendsto_add_atTop_nat 1))⟩
abbrev ShrinkingPeakFailure := exercise_6_1_10

def integralFamily (F : ℕ → ℂ → ℂ) (g : ℂ × ℂ → ℂ)
    (n : ℕ) (z : closedBall (0:ℂ) 1) := ∮ w in C(0,1), F n w * g (z,w)

theorem exercise_6_1_11 (F : ℕ → ℂ → ℂ) (g : ℂ × ℂ → ℂ)
    (h : ∀ n, ContinuousOn (F n) (sphere 0 1))
    (b : JointBound fun n (w : sphere (0:ℂ) 1) => F n w)
    (k : ContinuousOn g (closedBall 0 1 ×ˢ sphere 0 1)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ G, TendstoUniformly (integralFamily F g ∘ σ) G atTop := by
  have c := (isCompact_closedBall (0:ℂ) 1).prod (isCompact_sphere (0:ℂ) 1)
  obtain ⟨K,u⟩ := c.exists_bound_of_continuousOn k
  obtain ⟨B,v⟩ := b
  let M := |B|+1
  have m : 0 < M := by unfold M; positivity
  have l (n) (w) (hw : w ∈ sphere (0:ℂ) 1) : ‖F n w‖ ≤ M :=
    (v n ⟨w,hw⟩).trans (by unfold M; linarith [le_abs_self B])
  have i (n) (z : closedBall (0:ℂ) 1) : CircleIntegrable (fun w => F n w*g (z,w)) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one ((h n).mul
      (k.comp (continuousOn_const.prodMk continuousOn_id) fun _ hw => ⟨z.property,hw⟩))
  apply And.right (theorem_6_1_6 (f := integralFamily F g) ?_ ?_)
  · intro z
    refine ⟨2*π*1*(M*K),fun n => circleIntegral.norm_integral_le_of_norm_le_const
      zero_le_one fun w hw => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (l n w hw) (u (z,w) ⟨z.property,hw⟩) (norm_nonneg _) m.le
  apply UniformEquicontinuous.equicontinuous
  refine Metric.uniformEquicontinuous_iff.mpr fun ε e => ?_
  let η := ε/(4*π*M)
  obtain ⟨δ,d,q⟩ := Metric.uniformContinuousOn_iff.mp (c.uniformContinuousOn_of_continuous k)
    η (by unfold η; positivity)
  refine ⟨δ,d,fun x y r n => ?_⟩
  rw [dist_eq_norm,integralFamily,integralFamily,← circleIntegral.integral_sub (i n x) (i n y)]
  refine lt_of_le_of_lt (circleIntegral.norm_integral_le_of_norm_le_const
    (C := M*η) zero_le_one ?_) ?_
  · intro w hw
    rw [← mul_sub,norm_mul,← dist_eq_norm]
    exact mul_le_mul (l n w hw) (q (x.val,w) ⟨x.property,hw⟩
      (y.val,w) ⟨y.property,hw⟩ (by simp [Prod.dist_eq,d,show dist x.val y.val < δ from r])).le
      dist_nonneg m.le
  unfold η
  field_simp
  <;> linarith
abbrev CompactCircleTransform := @exercise_6_1_11

theorem exercise_6_1_12 {X E : Type*} [MetricSpace X] [CompactSpace X] [MetricSpace E]
    {F : ℕ → X → E} {g : X → E} (h : Equicontinuous F)
    (t : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x))) : TendstoUniformly F g atTop :=
  UniformFun.tendsto_iff_tendstoUniformly.mp
    ((h.tendsto_uniformFun_iff_pi atTop g).mpr (tendsto_pi_nhds.mpr t))
abbrev EquicontinuousUpgrade := @exercise_6_1_12

open BasicAnalysis2.Chapter11
private lemma selectAngle (δ : ℝ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, 0 < s n) ∧
      Tendsto (fun i => phase (s i)) atTop (𝓝 (phase δ)) := by
  obtain ⟨s,h,t⟩ := p177_l62 δ
  exact ⟨fun n => s (n+1),fun _ _ e => h (Nat.succ_lt_succ e),
    fun n => lt_of_lt_of_le (Nat.succ_pos n) (h.id_le _),t.comp (tendsto_add_atTop_nat 1)⟩

theorem exercise_6_1_13_hint :
    closure ((fun n : ℕ => phase (n:ℝ)) '' {n : ℕ | 0 < n}) = sphere (0:ℂ) 1 ∧
    ∀ δ : ℝ, ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ n, 0 < s n) ∧
      Tendsto (fun i => phase (s i)) atTop (𝓝 (phase δ)) := by
  refine ⟨Subset.antisymm (closure_minimal ?_ isClosed_sphere) ?_,selectAngle⟩
  · rintro _ ⟨n,_,rfl⟩
    simpa [mem_sphere] using phaseNorm (n:ℝ)
  intro z hz
  obtain ⟨δ,_,rfl⟩ := proposition_11_4_2_xiii.surjOn
    (show ‖z‖ = 1 by simpa [mem_sphere] using hz)
  obtain ⟨s,_,h,l⟩ := selectAngle δ
  exact mem_closure_of_tendsto l (Eventually.of_forall fun i => ⟨s i,h i,rfl⟩)
abbrev IntegerAngleSelection := exercise_6_1_13_hint

theorem exercise_6_1_13_a : UniformEquicontinuous (fun n : ℕ => rotating (n+1:ℕ)) ∧
    JointBound (fun n : ℕ => rotating (n+1:ℕ)) := by
  obtain ⟨e,⟨M,m⟩,_⟩ := exercise_11_6_10 0
  exact ⟨e.comp fun n => n+1,M,fun n => m (n+1)⟩
abbrev RotatingWaveBounds := exercise_6_1_13_a

theorem exercise_6_1_13_b (δ : ℝ) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ (∀ i, 0 < s i) ∧
      TendstoUniformly (fun i => rotating (s i)) (rotating δ) atTop := by
  obtain ⟨s,h,p,t⟩ := exercise_6_1_13_hint.2 δ
  refine ⟨s,h,p,Metric.tendstoUniformly_iff.mpr fun ε e => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp t ε e] with i hi x
  rw [dist_comm]
  simpa [rotating,phaseAdd,← mul_sub,norm_mul,phaseNorm,dist_eq_norm] using hi
abbrev PrescribedRotation := exercise_6_1_13_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
