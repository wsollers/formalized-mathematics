import Tao.Analysis2.Chapter03.ConvolutionLinearity
import Tao.Analysis2.Chapter03.KernelMass

/-! Lemma 3.8.14 and Exercise 3.8.6(b) (PDF 75, 78).
Compare the central integral with f(x) times the mass in part (a),
and bound the integrals on the two tails separately. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Set

variable {a b ε δ M A : ℝ} {f g : ℝ → ℝ}

lemma RiemannArea.absoluteBound (area : RiemannArea f a b A)
    (bounded : ∀ y ∈ Icc a b, |f y| ≤ M) : |A| ≤ M * (b - a) := by
  apply abs_le.mpr
  constructor
  · rw [← neg_mul]
    exact (RiemannArea.constant area.ordered (-M)).mono area fun y hy =>
      (abs_le.mp (bounded y hy)).1
  · exact area.mono (.constant area.ordered M) fun y hy =>
      (abs_le.mp (bounded y hy)).2

theorem lemma_3_8_14 (hf : Continuous f) (hs : SupportedOn 0 1 f)
    (hM : 0 < M) (bounded : ∀ x, |f x| ≤ M)
    (near : ∀ x y, |x-y| < δ → |f x - f y| < ε)
    (hg : ApproximationToIdentity ε δ g) (x : ℝ) :
    |DarbouxConvolution f g x - f x| ≤ (1 + 4*M)*ε := by
  obtain ⟨m, mass, lower, upper⟩ := exercise_3_8_6_a hg
  obtain ⟨hε, hδ, small, support, nonneg, continuous, _, tail⟩ := hg
  rw [proposition_3_8_11_b hf continuous ⟨0, 1, hs⟩ ⟨-1, 1, support⟩]
  have whole := convolutionAreaOn continuous hf support x
  rw [ClosedIntervalArea, if_pos (by norm_num : (-1 : ℝ) ≤ 1)] at whole
  obtain ⟨l, u, r, left, center, right, total⟩ :=
    splitAreaAtRadius (p073_l43 continuous hf support x).1 whole hδ small
  have tailBound (y : ℝ) (away : δ ≤ |y|) (inside : |y| ≤ 1) :
      |integrand g f x y| ≤ M*ε := by
    rw [integrand, abs_mul, mul_comm M]
    exact mul_le_mul (tail y away inside) (bounded _) (abs_nonneg _) hε.le
  have leftBound := left.absoluteBound (M := M*ε) fun y hy =>
    tailBound y (by linarith [hy.2, neg_le_abs y]) (abs_le.mpr ⟨hy.1, by linarith [hy.2]⟩)
  have rightBound := right.absoluteBound (M := M*ε) fun y hy =>
    tailBound y (hy.1.trans (le_abs_self _)) (abs_le.mpr ⟨by linarith [hy.1], hy.2⟩)
  -- The strict hypothesis only applies in the open central interval.
  have inside (y : ℝ) (hy : y ∈ Ioo (-δ) δ) : |f (x-y) - f x| ≤ ε := by
    apply le_of_lt
    apply near
    rw [sub_right_comm, sub_self, zero_sub, abs_neg]
    exact abs_lt.mpr hy
  have atCenter (y : ℝ) (hy : y ∈ Icc (-δ) δ) :
      f x - ε ≤ f (x-y) ∧ f (x-y) ≤ f x + ε := by
    have close : |f (x-y) - f x| ≤ ε := by
      apply le_on_closure (g := fun _ => ε) (f := fun z => |f (x-z)-f x|) inside
        (by fun_prop) continuousOn_const
      rwa [closure_Ioo (show -δ ≠ δ by linarith)]
    obtain ⟨below, above⟩ := abs_le.mp close
    constructor <;> linarith only [below, above]
  have positive (y : ℝ) (hy : y ∈ Icc (-δ) δ) : 0 ≤ g y :=
    nonneg y (Icc_subset_Icc (neg_le_neg small.le) small.le hy)
  have centerLower : (f x - ε)*m ≤ u := by
    apply (mass.scaleContinuous continuous.continuousOn (f x - ε)).mono center
    intro y hy
    rw [integrand, mul_comm (g y)]
    exact mul_le_mul_of_nonneg_right (atCenter y hy).1 (positive y hy)
  have centerUpper : u ≤ (f x + ε)*m := by
    apply center.mono (mass.scaleContinuous continuous.continuousOn (f x + ε))
    intro y hy
    rw [integrand, mul_comm (g y)]
    exact mul_le_mul_of_nonneg_right (atCenter y hy).2 (positive y hy)
  have missing : |f x - f x*m| ≤ M*(2*ε) := by
    rw [show f x - f x*m = f x * (1-m) by ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr upper)]
    exact mul_le_mul (bounded _) (by linarith only [lower]) (sub_nonneg.mpr upper) hM.le
  have shortened := mul_nonneg (mul_nonneg hM.le hε.le) hδ.le
  have weight := mul_le_of_le_one_right hε.le upper
  obtain ⟨leftLower, leftUpper⟩ := abs_le.mp leftBound
  obtain ⟨rightLower, rightUpper⟩ := abs_le.mp rightBound
  obtain ⟨lostLower, lostUpper⟩ := abs_le.mp missing
  rw [← total, abs_le]
  constructor
  · linarith only [leftLower, rightLower, centerLower, lostUpper, weight, shortened]
  · linarith only [leftUpper, rightUpper, centerUpper, lostLower, weight, shortened]

abbrev ApproximateConvolutionError := @lemma_3_8_14
abbrev exercise_3_8_6_b := @lemma_3_8_14
abbrev VerifyApproximateConvolutionError := @exercise_3_8_6_b

end

end Tao.Analysis2.Chapter03
