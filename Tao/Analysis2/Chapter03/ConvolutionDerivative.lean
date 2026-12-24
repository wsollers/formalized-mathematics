import Tao.Analysis2.Chapter03.ConvolutionLinearity
import Tao.Analysis2.Chapter03.DerivativeConvolutionObstruction

/-! Remark 3.8.12 (PDF 74). The derivatives need not be continuous or even bounded.
We supply the missing regularity for the positive result and prove a uniform
first-order estimate by the mean value theorem. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Set Filter Topology

variable {f g : ℝ → ℝ}

theorem derivativeSupport (hs : CompactlySupported f) : CompactlySupported (deriv f) := by
  obtain ⟨a,b,hs⟩ := hs
  refine ⟨a,b,fun x hx => ?_⟩
  have he : f =ᶠ[𝓝 x] (fun _ => 0) :=
    (isClosed_Icc.isOpen_compl.eventually_mem hx).mono (fun y hy => hs y hy)
  exact ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq he).deriv

theorem orientedChord (hg : Differentiable ℝ g) (p q : ℝ) :
    ∃ z, |z-p| ≤ |q-p| ∧ g q - g p = deriv g z * (q-p) := by
  have chord {u v : ℝ} (before : u < v) :
      ∃ z ∈ Ioo u v, g v - g u = deriv g z * (v-u) := by
    obtain ⟨z, inside, slope⟩ := exists_hasDerivAt_eq_slope g (deriv g) before
      hg.continuous.continuousOn (fun x _ => (hg x).hasDerivAt)
    exact ⟨z, inside, ((eq_div_iff (sub_pos.mpr before).ne').mp slope).symm⟩
  rcases lt_trichotomy p q with h|rfl|h
  · obtain ⟨z,hz,he⟩ := chord h
    refine ⟨z,?_,he⟩
    rw [abs_of_pos (sub_pos.mpr hz.1),abs_of_pos (sub_pos.mpr h)]
    linarith [hz.2]
  · exact ⟨p,by simp,by simp⟩
  · obtain ⟨z,hz,he⟩ := chord h
    refine ⟨z,?_,by linarith⟩
    rw [abs_of_neg (sub_neg.mpr hz.2),abs_of_neg (sub_neg.mpr h)]
    linarith [hz.1]

lemma RiemannArea.scaleContinuous {a b A : ℝ} (area : RiemannArea f a b A)
    (continuous : ContinuousOn f (Icc a b)) (r : ℝ) :
    RiemannArea (fun t => r * f t) a b (r * A) := by
  have scaled : ContinuousOn (fun t => r * f t) (Icc a b) := continuousOn_const.mul continuous
  obtain ⟨B, value⟩ := continuousIntervalArea scaled
  rw [ClosedIntervalArea, if_pos area.ordered] at value
  rw [← area.scaleValue value r (fun _ _ => rfl)]
  exact value

lemma RiemannArea.absDifference {a b A B K : ℝ}
    (first : RiemannArea f a b A) (second : RiemannArea g a b B)
    (bound : ∀ z ∈ Icc a b, |f z - g z| ≤ K) : |A-B| ≤ K * (b-a) := by
  have above := compareAreas first second (δ := K) fun z hz => (abs_le.mp (bound z hz)).2
  have below := compareAreas second first (δ := K) fun z hz =>
    by linarith only [(abs_le.mp (bound z hz)).1]
  exact abs_le.mpr ⟨by linarith only [below], above⟩

theorem rightConvolutionSlope (hf : Continuous f) (hg : Differentiable ℝ g)
    (hd : Continuous (deriv g)) (hs : CompactlySupported f) (ht : CompactlySupported g)
    (x : ℝ) : HasDerivAt (DarbouxConvolution f g) (DarbouxConvolution f (deriv g) x) x := by
  obtain ⟨M,hM,hb⟩ := (exercise_3_8_3 hf hs).1
  obtain ⟨a,b,hab,hs⟩ := enlargeToProperInterval hs
  have hu := (exercise_3_8_3 hd (derivativeSupport ht)).2
  have original := convolutionAreaOn hf hg.continuous hs x
  have derivative := convolutionAreaOn hf hd hs x
  rw [ClosedIntervalArea, if_pos hab.le] at original derivative
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  obtain ⟨η,hη,he⟩ := exists_pos_mul_lt hε (M * (b-a))
  obtain ⟨δ,hδ,h⟩ := hu _ hη
  refine ⟨δ, hδ, fun y distinct near => ?_⟩
  have nonzero : y-x ≠ 0 := sub_ne_zero.mpr (show y ≠ x from distinct)
  rw [Real.dist_eq] at near
  have translated := convolutionAreaOn hf hg.continuous hs y
  rw [ClosedIntervalArea, if_pos hab.le] at translated
  have linear := original.add (derivative.scaleContinuous
    (p073_l43 hf hd hs x).1.continuousOn (y-x))
  have error : |DarbouxConvolution f g y -
      (DarbouxConvolution f g x + (y-x)*DarbouxConvolution f (deriv g) x)| ≤
      M*η*|y-x| * (b-a) := by
    apply translated.absDifference linear
    intro t _
    obtain ⟨z,hz,hz'⟩ := orientedChord hg (x-t) (y-t)
    rw [sub_sub_sub_cancel_right] at hz hz'
    have hm : |deriv g z - deriv g (x-t)| < η := h z (x-t) (hz.trans_lt near)
    change |f t*g (y-t) - (f t*g (x-t) + (y-x)*(f t*deriv g (x-t)))| ≤ M*η*|y-x|
    rw [show f t*g (y-t) - (f t*g (x-t) + (y-x)*(f t*deriv g (x-t))) =
        f t*(deriv g z - deriv g (x-t))*(y-x) by
          rw [show g (y-t) = deriv g z*(y-x) + g (x-t) by linarith]
          ring,abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hb t) hm.le (abs_nonneg _) hM.le) (abs_nonneg _)
  rw [Real.dist_eq, slope_def_field]
  rw [show (DarbouxConvolution f g y - DarbouxConvolution f g x)/(y-x) -
      DarbouxConvolution f (deriv g) x =
      (DarbouxConvolution f g y - (DarbouxConvolution f g x +
        (y-x)*DarbouxConvolution f (deriv g) x))/(y-x) by field_simp; ring, abs_div]
  apply (div_lt_iff₀ (abs_pos.mpr nonzero)).mpr
  rw [show M*η*|y-x| * (b-a) = (M*(b-a)*η)*|y-x| by ring] at error
  exact error.trans_lt (mul_lt_mul_of_pos_right he (abs_pos.mpr nonzero))

theorem remark_3_8_12_derivative_corrected (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hdf : Continuous (deriv f)) (hdg : Continuous (deriv g))
    (hs : CompactlySupported f) (ht : CompactlySupported g) :
    Differentiable ℝ (DarbouxConvolution f g) ∧
    deriv (DarbouxConvolution f g) = DarbouxConvolution (deriv f) g ∧
    deriv (DarbouxConvolution f g) = DarbouxConvolution f (deriv g) := by
  have h (x) := rightConvolutionSlope hf.continuous hg hdg hs ht x
  refine ⟨fun x => (h x).differentiableAt,?_,funext fun x => (h x).deriv⟩
  rw [proposition_3_8_11_b hf.continuous hg.continuous hs ht,
    proposition_3_8_11_b hdf hg.continuous (derivativeSupport hs) ht]
  exact funext fun x => (rightConvolutionSlope hg.continuous hf hdf ht hs x).deriv

abbrev ContinuouslyDifferentiableConvolution := @remark_3_8_12_derivative_corrected

end
end Tao.Analysis2.Chapter03
