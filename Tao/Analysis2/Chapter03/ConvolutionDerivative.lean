import Tao.Analysis2.Chapter03.ApproximationBound
import Tao.Analysis1.Chapter11.UnboundedDerivative
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Remark 3.8.12 (PDF 74). The derivatives need not be continuous or even bounded.
We supply the missing regularity for the positive result and prove a uniform
first-order estimate by the mean value theorem. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Set Filter Topology Tao.Analysis1.Chapter10 Tao.Analysis1.Chapter11

variable {f g : ℝ → ℝ}

theorem derivativeSupport (hs : CompactlySupported f) : CompactlySupported (deriv f) := by
  obtain ⟨a,b,hs⟩ := hs
  refine ⟨a,b,fun x hx => ?_⟩
  have he : f =ᶠ[𝓝 x] (fun _ => 0) :=
    (isClosed_Icc.isOpen_compl.eventually_mem hx).mono (fun y hy => hs y hy)
  exact ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq he).deriv

theorem orientedChord (hg : Differentiable ℝ g) (p q : ℝ) :
    ∃ z, |z-p| ≤ |q-p| ∧ g q - g p = deriv g z * (q-p) := by
  have hd : Antiderivative univ (deriv g) g :=
    fun x _ => wholeD.mpr (hg x).hasDerivAt
  rcases lt_trichotomy p q with h|rfl|h
  · obtain ⟨z,hz,he⟩ := hd.chord h (subset_univ _)
    refine ⟨z,?_,he⟩
    rw [abs_of_pos (sub_pos.mpr hz.1),abs_of_pos (sub_pos.mpr h)]
    linarith [hz.2]
  · exact ⟨p,by simp,by simp⟩
  · obtain ⟨z,hz,he⟩ := hd.chord h (subset_univ _)
    refine ⟨z,?_,by linarith⟩
    rw [abs_of_neg (sub_neg.mpr hz.2),abs_of_neg (sub_neg.mpr h)]
    linarith [hz.1]

theorem rightConvolutionSlope (hf : Continuous f) (hg : Differentiable ℝ g)
    (hd : Continuous (deriv g)) (hs : CompactlySupported f) (ht : CompactlySupported g)
    (x : ℝ) : HasSlope univ (Convolution f g) x (Convolution f (deriv g) x) := by
  obtain ⟨M,hM,hb⟩ := (exercise_3_8_3 hf hs).1
  obtain ⟨a,b,hab,hs⟩ := enlargeToProperInterval hs
  have hu := (exercise_3_8_3 hd (derivativeSupport ht)).2
  apply (proposition_10_1_7 (mem_univ _) (Tao.Analysis1.Chapter09.punctureAdheres _)).mpr
  intro ε hε
  obtain ⟨η,hη,he⟩ := exists_pos_mul_lt hε (M * (b-a))
  obtain ⟨δ,hδ,h⟩ := hu _ hη
  refine ⟨δ/2,half_pos hδ,fun y _ hy => ?_⟩
  rw [mul_comm (Convolution f (deriv g) x)]
  have hi := (convolutionOn hf hg.continuous hs y).sub
    ((convolutionOn hf hg.continuous hs x).add ((convolutionOn hf hd hs x).scale (y-x)))
  apply le_trans (absoluteIntegralBound hi (RIcc hab.le (M*η*|y-x|)) ?_)
  · rw [show M*η*|y-x| * (b-a) = (M*(b-a)*η)*|y-x| by ring]
    exact mul_le_mul_of_nonneg_right he.le (abs_nonneg _)
  · intro t _
    obtain ⟨z,hz,hz'⟩ := orientedChord hg (x-t) (y-t)
    rw [sub_sub_sub_cancel_right] at hz hz'
    have hm : |deriv g z - deriv g (x-t)| < η := h z (x-t)
      (show |z-(x-t)| < δ by linarith)
    change |f t*g (y-t) - (f t*g (x-t) + (y-x)*(f t*deriv g (x-t)))| ≤ M*η*|y-x|
    rw [show f t*g (y-t) - (f t*g (x-t) + (y-x)*(f t*deriv g (x-t))) =
        f t*(deriv g z - deriv g (x-t))*(y-x) by
          rw [show g (y-t) = deriv g z*(y-x) + g (x-t) by linarith]
          ring,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hb t) hm.le (abs_nonneg _) hM.le) (abs_nonneg _)

theorem remark_3_8_12_derivative_corrected (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hdf : Continuous (deriv f)) (hdg : Continuous (deriv g))
    (hs : CompactlySupported f) (ht : CompactlySupported g) :
    Differentiable ℝ (Convolution f g) ∧
    deriv (Convolution f g) = Convolution (deriv f) g ∧
    deriv (Convolution f g) = Convolution f (deriv g) := by
  have h (x) := wholeD.mp (rightConvolutionSlope hf.continuous hg hdg hs ht x)
  refine ⟨fun x => (h x).differentiableAt,?_,funext fun x => (h x).deriv⟩
  rw [convolutionCommutativeForEstimates hf.continuous hg.continuous hs ht,
    convolutionCommutativeForEstimates hdf hg.continuous (derivativeSupport hs) ht]
  exact funext fun x => (wholeD.mp (rightConvolutionSlope hg.continuous hf hdf ht hs x)).deriv

abbrev ContinuouslyDifferentiableConvolution := @remark_3_8_12_derivative_corrected

theorem remark_3_8_12_derivative_counterexample :
    ∃ f g : ℝ → ℝ, Differentiable ℝ f ∧ Differentiable ℝ g ∧
      CompactlySupported f ∧ CompactlySupported g ∧
      ¬ ∃ t, CompactIntegral (integrand (deriv f) g 0) t := by
  let g : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩
  let f (x : ℝ) := rapid x * g x
  have hg : Differentiable ℝ g := (g.contDiff (n := 1)).differentiable one_ne_zero
  have hf : Differentiable ℝ f := fun x =>
    (wholeD.mp (p316_l33 x)).differentiableAt.mul (hg x)
  have hs : SupportedOn (-3) 3 g := by
    intro x hx
    apply g.zero_of_le_dist
    rw [Real.dist_eq,sub_zero]
    exact le_of_not_gt (fun h => hx (abs_le.mp h.le))
  refine ⟨f,g,hf,hg,⟨-3,3,fun x hx => by simp [f,hs x hx]⟩,⟨-3,3,hs⟩,?_⟩
  rintro ⟨t,hI⟩
  obtain ⟨A,hA⟩ := corollary_11_5_2 (hI.1.continuousOn (s := Icc (-1) 1))
  apply p316_l35
  apply Has.bound (t := A) (α := id)
  apply hA.congr
  intro x hx
  have hb : x ∈ Metric.ball (0:ℝ) g.rIn := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (abs_le.mpr hx).trans_lt (by norm_num [g])
  have he : f =ᶠ[𝓝 x] rapid := (g.eventuallyEq_one_of_mem_ball hb).mono
    (fun z hz => by change g z = 1 at hz; simp [f,hz])
  have hd : deriv f x = rapidD x := ((wholeD.mp (p316_l33 x)).congr_of_eventuallyEq he).deriv
  have hm : 0-x ∈ Metric.closedBall (0:ℝ) g.rIn := by
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,zero_sub,abs_neg]
    exact (abs_le.mpr hx).trans (by norm_num [g])
  rw [integrand,hd,g.one_of_mem_closedBall hm,mul_one]

abbrev UnboundedDerivativeConvolutionInput := remark_3_8_12_derivative_counterexample

end

end Tao.Analysis2.Chapter03
