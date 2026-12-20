import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Examples
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Parameters

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Complex Filter InnerProductSpace Bornology Chapter02 Chapter03
open scoped Real
open Real (circleAverage)
open scoped Topology ComplexConjugate
variable {U : Set ℂ} {u v : ℂ → ℝ} {p z w : ℂ} {R r : ℝ}

def p170_l43 (U : Set ℂ) (f u : ℂ → ℝ) :=
  ContinuousOn f (frontier U) ∧ ContinuousOn u (closure U) ∧ Harmonic u U ∧ EqOn u f (frontier U)
abbrev Dirichlet := p170_l43

theorem proposition_7_2_1 (o : IsOpen U) (b : IsBounded U)
    (a : ContinuousOn u (closure U)) (h : Harmonic u U)
    (k : ContinuousOn v (closure U)) (g : Harmonic v U)
    (e : EqOn u v (frontier U)) : EqOn u v (closure U) := by
  rcases U.eq_empty_or_nonempty with rfl | n
  · simp
  obtain ⟨⟨x,hx,l⟩,y,hy,j⟩ := exercise_7_1_11 o b n (a.sub k) (h.sub g)
  intro z hz
  apply sub_eq_zero.mp
  exact le_antisymm (by simpa [e hx] using l z hz) (by simpa [e hy] using j z hz)
abbrev DirichletUnique := @proposition_7_2_1

def p171_l14 (r θ : ℝ) := (2*π)⁻¹ * ((1-r^2)/(1+r^2-2*r*Real.cos θ))
abbrev Density := p171_l14

lemma denomPos (a : 0 ≤ r) (b : r < 1) (θ : ℝ) :
    0 < 1+r^2-2*r*Real.cos θ := by
  nlinarith [mul_le_mul_of_nonneg_left (Real.cos_le_one θ) a,sq_pos_of_pos (sub_pos.mpr b)]

theorem proposition_7_2_2_i (a : 0 ≤ r) (b : r < 1) (θ : ℝ) : 0 < Density r θ :=
  mul_pos (inv_pos.mpr Real.two_pi_pos) (div_pos (by nlinarith) (denomPos a b θ))
abbrev PositiveDensity := @proposition_7_2_2_i

theorem p171_l17 (r θ : ℝ) : Density r θ =
    (2*π)⁻¹ * ((1+circleMap 0 r θ)/(1-circleMap 0 r θ)).re := by
  have h : ((1+circleMap 0 r θ)/(1-circleMap 0 r θ)).re =
      poissonKernel 0 (circleMap 0 r θ) 1 := by
    simp [poissonKernel_eq_re_herglotzRieszKernel,herglotzRieszKernel]
  rw [h,poissonKernel_def]
  simp only [sub_zero,norm_one,one_pow,← normSq_eq_norm_sq,normSq_sub,normSq_one]
  have j : normSq (circleMap 0 r θ) = r^2 := by
    rw [normSq_eq_norm_sq]; simp [circleMap,norm_mul,norm_exp]
  simp [j,show (circleMap 0 r θ).re = r*Real.cos θ by simp [circleMap,exp_ofReal_mul_I,← ofReal_cos],
    Density,p171_l14,mul_assoc]
abbrev DensityAsRealPart := p171_l17

theorem p172_l65 (r t : ℝ) : Density r (-t) = Density r t := by simp [Density,p171_l14]
abbrev EvenDensity := p172_l65

theorem p172_l66 (a : 0 < r) (b : r < 1) : StrictAntiOn (Density r) (Icc 0 π) := by
  intro x hx y hy l
  apply mul_lt_mul_of_pos_left _ (inv_pos.mpr Real.two_pi_pos)
  apply div_lt_div_of_pos_left (by nlinarith) (denomPos a.le b x)
  nlinarith [Real.strictAntiOn_cos hx hy l]
abbrev DecreasingDensity := @p172_l66

theorem proposition_7_2_2_iii {δ : ℝ} (a : 0 < δ) :
    Tendsto (fun r => sSup (Density r '' {t | δ ≤ |t| ∧ |t| ≤ π})) (𝓝[<] 1) (𝓝 0) := by
  by_cases h : δ ≤ π
  · have m := Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) (show δ ∈ Icc 0 π from ⟨a.le,h⟩) a
    rw [Real.cos_zero] at m
    have c : ContinuousAt (fun r => Density r δ) 1 := by
      unfold Density p171_l14
      exact continuousAt_const.mul ((continuousAt_const.sub (continuousAt_id.pow 2)).div
        (by fun_prop) (by linarith))
    have l : Tendsto (fun r => Density r δ) (𝓝[<] 1) (𝓝 0) := by
      simpa [show Density 1 δ = 0 by simp [Density,p171_l14]] using (c.continuousWithinAt (s := Iio 1)).tendsto
    apply l.congr'
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with r hr
    symm
    apply IsGreatest.csSup_eq
    refine ⟨⟨δ,by simp [abs_of_pos a,h],rfl⟩,?_⟩
    rintro _ ⟨x,⟨lx,ux⟩,rfl⟩
    have t := (p172_l66 hr.1 hr.2).antitoneOn ⟨a.le,h⟩ ⟨abs_nonneg x,ux⟩ lx
    simpa [Density,p171_l14,Real.cos_abs] using t
  · simp [show {t : ℝ | δ ≤ |t| ∧ |t| ≤ π} = ∅ by ext; simp; grind]
abbrev UniformTailDecay := @proposition_7_2_2_iii

lemma symmetricAverage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (p : ℂ) (R : ℝ) :
    circleAverage f p R = (2*π)⁻¹ • ∫ t in -π..π, f (circleMap p R t) := by
  rw [Real.circleAverage_eq_integral_add (-π),
    intervalIntegral.integral_comp_add_right (fun t => f (circleMap p R t))]
  ring_nf

theorem p173_l04 (h : 0 < R) (p : ℂ) (r θ t : ℝ) :
    (2*π)⁻¹ * poissonKernel p (circleMap p r θ) (circleMap p R t) = Density (r/R) (θ-t) := by
  rw [p171_l17,poissonKernel_eq_re_herglotzRieszKernel,Function.comp_apply,herglotzRieszKernel_def]
  congr 2
  have k : circleMap 0 (r/R) (θ-t) =
      (circleMap p r θ-p)/(circleMap p R t-p) := by
    simp [circleMap,sub_mul,Complex.exp_sub]; ring
  have n : circleMap p R t-p ≠ 0 := sub_ne_zero.mpr (circleMap_ne_center h.ne')
  rw [k,← div_self n] -- normalize both occurrences of the scalar unit
  rw [← add_div,← sub_div,div_div_div_cancel_right₀ n]
abbrev ScaledAngularKernel := @p173_l04

open scoped Classical in
def extension (p : ℂ) (R : ℝ) (u : ℂ → ℝ) (z : ℂ) :=
  if z ∈ ball p R then circleAverage (poissonKernel p z • u) p R else u z

theorem p172_l78 (h : 0 < R) (a : 0 ≤ r) (b : r < R) (u : ℂ → ℝ) (θ : ℝ) :
    extension p R u (circleMap p r θ) =
      ∫ t in -π..π, u (circleMap p R t) * Density (r/R) (θ-t) := by
  have m : circleMap p r θ ∈ ball p R := by
    simpa [mem_ball,dist_eq_norm,circleMap,norm_mul,norm_exp,abs_of_nonneg a] using b
  rw [extension,if_pos m,symmetricAverage,smul_eq_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [Pi.smul_apply]; rw [← p173_l04 h p]; simp [mul_comm,mul_left_comm,mul_assoc]
abbrev AngularPoissonIntegral := @p172_l78

theorem proposition_7_2_2_ii (a : 0 ≤ r) (b : r < 1) :
    (∫ t in -π..π, Density r t) = 1 := by
  have m : circleMap 0 r 0 ∈ ball (0:ℂ) 1 := by simpa [circleMap,mem_ball,abs_of_nonneg a]
  have e := p172_l78 (p := 0) one_pos a b (fun _ => 1) 0
  rw [extension,if_pos m,(harmonicContOnCl_const (c := (1:ℝ))).circleAverage_poissonKernel_smul m] at e
  simpa [p172_l65] using e.symm
abbrev TotalMassOne := @proposition_7_2_2_ii

lemma offCircle (m : z ∈ ball p R) (s : w ∈ sphere p R) : (w-p)-(z-p) ≠ 0 := by
  rw [sub_sub_sub_cancel_right,sub_ne_zero]
  rintro rfl
  exact (mem_ball.mp m).ne (mem_sphere.mp s)

lemma kernelCont (m : z ∈ ball p R) : ContinuousOn (poissonKernel p z) (sphere p R) := by
  simp only [poissonKernel_eq_re_herglotzRieszKernel,herglotzRieszKernel_fun_def]
  exact continuous_re.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop)
    (fun _ hw => offCircle m hw))

def schwarz (p : ℂ) (R : ℝ) (u : ℂ → ℝ) (z : ℂ) :=
  circleAverage (fun w => herglotzRieszKernel p z w * u w) p R

lemma schwarzData (a : 0 < R) (k : ContinuousOn u (sphere p R)) :
    Holomorphic (schwarz p R u) (ball p R) ∧
    EqOn (re ∘ schwarz p R u) (extension p R u) (ball p R) := by
  let G := fun z w => herglotzRieszKernel p z w * u w
  have s (t) : circleMap p R t ∈ sphere p R := by simpa [abs_of_pos a] using circleMap_mem_sphere' p R t
  have c (z) (hz : z ∈ ball p R) : ContinuousOn (G z) (sphere p R) :=
    (ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ hw => offCircle hz hw)).mul
      (continuous_ofReal.comp_continuousOn k)
  constructor
  · let B := fun z t => G z (circleMap p R t)
    have b : Holomorphic (fun z => ∫ t in 0..2*π, B z t) (ball p R) := by
      apply lemma_3_4_1 (F := B) isOpen_ball Real.two_pi_pos.le
      · unfold Function.uncurry B G herglotzRieszKernel
        exact (ContinuousOn.div (by fun_prop) (by fun_prop)
          (fun x hx => offCircle hx.1 (s x.2))).mul (continuous_ofReal.comp_continuousOn
            (k.comp (by fun_prop) (fun x _ => s x.2)))
      · intro t _ z hz
        exact (((differentiableAt_const _).add (differentiableAt_id.sub_const p)).div
          ((differentiableAt_const _).sub (differentiableAt_id.sub_const p))
          (offCircle hz (s t))).mul_const _ |>.differentiableWithinAt
    intro z hz
    exact (b z hz).const_smul ((2*π)⁻¹ : ℝ)
  · intro z hz
    rw [extension,if_pos hz,Function.comp_apply,schwarz,← reCLM_apply,
      ← reCLM.circleAverage_comp_comm ((c z hz).circleIntegrable a.le)]
    apply Real.circleAverage_congr_sphere
    intro w _
    simp [G,poissonKernel_eq_re_herglotzRieszKernel,mul_re]

lemma poissonMono (a : 0 < R) (m : z ∈ ball p R)
    (k : ContinuousOn u (sphere p R)) (l : ContinuousOn v (sphere p R))
    (e : ∀ w ∈ sphere p R, u w ≤ v w) : extension p R u z ≤ extension p R v z := by
  simp only [extension,if_pos m]
  apply Real.circleAverage_mono (((kernelCont m).smul k).circleIntegrable a.le)
    (((kernelCont m).smul l).circleIntegrable a.le)
  intro w hw
  rw [abs_of_pos a] at hw
  have j : 0 ≤ poissonKernel p z w := by
    rw [poissonKernel_def,← dist_eq_norm,mem_sphere.mp hw,← dist_eq_norm]
    exact div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg (mem_ball.mp m).le _)) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (e w hw) j

theorem p175_l04 (h : Harmonic u (ball p R)) (k : ContinuousOn u (closedBall p R)) :
    EqOn (extension p R u) u (closedBall p R) := by
  intro z _
  unfold extension
  split
  · exact (HarmonicContOnCl.mk_ball h k).circleAverage_poissonKernel_smul ‹_›
  · rfl
abbrev ReproduceHarmonic := @p175_l04

lemma boundaryUpper (a : 0 < R) (k : ContinuousWithinAt u (sphere p R) w)
    (bound : BddAbove (u '' sphere p R))
    (mono : ∀ z ∈ ball p R, ∀ v : ℂ → ℝ, ContinuousOn v (sphere p R) →
      (∀ y ∈ sphere p R, u y ≤ v y) → extension p R u z ≤ extension p R v z)
    (m : w ∈ sphere p R) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z in 𝓝[closedBall p R] w, extension p R u z < u w + ε := by
  obtain ⟨δ,d,l⟩ := Metric.continuousWithinAt_iff.mp k (ε/2) (half_pos he)
  obtain ⟨M,b⟩ := bound
  let C := (|M-u w|+1)/δ^2
  have n : 0 < C := by unfold C; positivity
  let G := fun z => 2 * (z-p) * conj (w-p)
  let B := fun z => u w + ε/2 + C * (2*R^2 - (G z).re)
  have t (z) (hz : z ∈ sphere p R) : B z = u w + ε/2 + C * dist z w ^ 2 := by
    have h (x) (hx : x ∈ sphere p R) : normSq (x-p) = R^2 := by
      rw [normSq_eq_norm_sq,← dist_eq_norm,mem_sphere.mp hx]
    rw [dist_eq_norm,show z-w = (z-p)-(w-p) by ring,← normSq_eq_norm_sq,normSq_sub,h z hz,h w m]
    simp [B,G,mul_re,mul_im]; ring <;> simp
  have g : Harmonic B (ball p R) :=
    (hc _).add (((hc _).sub (p166_l60 isOpen_ball (F := G)
      (fun z _ => by unfold G; fun_prop)).1).const_smul (c := C))
  have cb : Continuous B := by unfold B G; fun_prop
  have j (z) (hz : z ∈ sphere p R) : u z ≤ B z := by
    rw [t z hz]
    by_cases h : dist z w < δ
    · have h' := l hz h
      rw [Real.dist_eq] at h'
      linarith [(abs_lt.mp h').2,mul_nonneg n.le (sq_nonneg (dist z w))]
    · have q : |M-u w|+1 = C * δ^2 := (div_mul_cancel₀ _ (by positivity : δ^2 ≠ 0)).symm
      linarith [b (mem_image_of_mem _ hz), le_abs_self (M-u w),
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d.le (le_of_not_gt h) 2) n.le]
  have f : B w < u w + ε := by rw [t w m,dist_self]; nlinarith
  filter_upwards [self_mem_nhdsWithin, (cb.continuousWithinAt.eventually (gt_mem_nhds f))] with z hz h
  refine lt_of_le_of_lt ?_ h
  by_cases y : z ∈ ball p R
  · exact (mono z y B cb.continuousOn j).trans_eq (p175_l04 g cb.continuousOn hz)
  · rw [extension,if_neg y]
    exact j z (mem_sphere.mpr (le_antisymm (mem_closedBall.mp hz)
      (le_of_not_gt (mt mem_ball.mpr y))))

theorem corollary_7_2_4 (a : 0 < R) (k : ContinuousOn u (sphere p R)) :
    Harmonic (extension p R u) (ball p R) ∧ ContinuousOn (extension p R u) (closedBall p R) ∧
      EqOn (extension p R u) u (sphere p R) := by
  obtain ⟨d,e⟩ := schwarzData a k
  have h := harmCongr isOpen_ball (p166_l60 isOpen_ball d).1 e
  have t : EqOn (extension p R u) u (sphere p R) :=
    fun z hz => if_neg (fun v => (mem_ball.mp v).ne (mem_sphere.mp hz))
  refine ⟨h,fun z hz => ?_,t⟩
  by_cases m : z ∈ ball p R
  · exact (p167_l15 h z m).continuousAt.continuousWithinAt
  have s := mem_sphere.mpr (le_antisymm (mem_closedBall.mp hz) (le_of_not_gt (mt mem_ball.mpr m)))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have upper {v : ℂ → ℝ} (b : ContinuousOn v (sphere p R)) :=
    boundaryUpper a (b z s) ((isCompact_sphere p R).bddAbove_image b)
      (fun _ y _ => poissonMono a y b) s he
  filter_upwards [upper k,upper k.neg] with w l j
  have g : extension p R (-u) w = -extension p R u w := by
    have f : poissonKernel p w • (-u) = (-1:ℝ) • (poissonKernel p w • u) := by ext; simp
    unfold extension; rw [f]; split
    · rw [Real.circleAverage_smul]; simp
    rfl
  rw [g,Pi.neg_apply] at j
  rw [t s,Real.dist_eq,abs_lt]; constructor <;> linarith
abbrev DiscDirichlet := @corollary_7_2_4
abbrev exercise_7_2_2 := @corollary_7_2_4
abbrev TranslatedDiscExercise := @exercise_7_2_2

theorem theorem_7_2_3 (k : ContinuousOn u (sphere 0 1)) :
    Harmonic (extension 0 1 u) (ball 0 1) ∧ ContinuousOn (extension 0 1 u) (closedBall 0 1) ∧
      EqOn (extension 0 1 u) u (sphere 0 1) := corollary_7_2_4 one_pos k
abbrev UnitPoissonSolution := @theorem_7_2_3

theorem equation_7_1 (a : 0 < R) (u : ℂ → ℝ) :
    extension p R u p = (2*π)⁻¹ * ∫ t in -π..π, u (circleMap p R t) := by
  rw [extension,if_pos (mem_ball_self a),← smul_eq_mul,← symmetricAverage]
  apply Real.circleAverage_congr_sphere
  intro z hz
  have n : ‖z-p‖ = R := by simpa [abs_of_pos a,mem_sphere,dist_eq_norm] using hz
  simp [poissonKernel_def,n,a.ne']
abbrev AverageAtCenter := @equation_7_1

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
