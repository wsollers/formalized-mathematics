import Tao.Analysis2.Chapter05.ComplexParts
import Tao.Analysis2.Chapter05.IncreasingSubstitution
import Tao.Analysis2.Chapter03.ConvolutionReflection

/-! Remark 5.2.2 (PDF 110). Reflect the image interval and substitute
the nondecreasing function −φ. Its derivative gives the change of sign. -/

namespace Tao.Analysis2.Chapter05

open Chapter03 Set

variable {a b s : ℝ} {φ D : ℝ → ℝ} {f : ℝ → ℂ} {u : ℂ}

private lemma reflectArea (area : RiemannArea D a b s) :
    RiemannArea (fun t => D (-t)) (-b) (-a) s := by
  have back {t : ℝ} (inside : t ∈ Icc (-b) (-a)) : -t ∈ Icc a b :=
    ⟨by linarith [inside.2], by linarith [inside.1]⟩
  have forward {t : ℝ} (inside : t ∈ Icc a b) : -t ∈ Icc (-b) (-a) :=
    ⟨neg_le_neg inside.2, neg_le_neg inside.1⟩
  obtain ⟨M, bound⟩ := area.bounded
  refine ⟨neg_le_neg area.ordered, ⟨M, fun _ ht => bound _ (back ht)⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro r ⟨g, step, below⟩
    have reflected : StepArea (fun t => g (-t)) a b r := by
      simpa only [zero_sub, neg_neg] using step.reflect 0
    exact area.lower.1 ⟨_, reflected, fun t ht => by simpa using below (-t) (forward ht)⟩
  · intro r upper
    apply area.lower.2
    rintro v ⟨g, step, below⟩
    have reflected : StepArea (fun t => g (-t)) (-b) (-a) v := by
      simpa only [zero_sub] using step.reflect 0
    exact upper ⟨_, reflected, fun t ht => below (-t) (back ht)⟩
  · rintro r ⟨g, step, above⟩
    have reflected : StepArea (fun t => g (-t)) a b r := by
      simpa only [zero_sub, neg_neg] using step.reflect 0
    exact area.upper.1 ⟨_, reflected, fun t ht => by simpa using above (-t) (forward ht)⟩
  · intro r lower
    apply area.upper.2
    rintro v ⟨g, step, above⟩
    have reflected : StepArea (fun t => g (-t)) (-b) (-a) v := by
      simpa only [zero_sub] using step.reflect 0
    exact lower ⟨_, reflected, fun t ht => above (-t) (back ht)⟩

private lemma negateArea (area : ClosedIntervalArea D a b s) :
    ClosedIntervalArea (fun t => -D t) a b (-s) := by
  by_cases ordered : a ≤ b
  · simp only [ClosedIntervalArea, if_pos ordered] at area ⊢
    simpa only [neg_one_mul] using area.scale (-1)
  · simp only [ClosedIntervalArea, if_neg ordered] at area ⊢
    rw [area, neg_zero]

lemma ComplexArea.neg (area : ComplexArea a b f u) : ComplexArea a b (fun t => -f t) (-u) :=
  ⟨negateArea area.1, negateArea area.2⟩

theorem p110_l36_decreasing (ordered : a ≤ b) (decreasing : AntitoneOn φ (Icc a b))
    (primitive : IntervalPrimitive a b D φ) (area : ClosedIntervalArea D a b s)
    (integral : ComplexArea (φ b) (φ a) f u) :
    ComplexArea a b (fun t => f (φ t) * (D t : ℂ)) (-u) := by
  have image := decreasing (left_mem_Icc.mpr ordered) (right_mem_Icc.mpr ordered) ordered
  have reflected : ComplexArea (-(φ a)) (-(φ b)) (fun t => f (-t)) u := by
    simp only [ComplexArea, remark_5_2_2, ClosedIntervalArea, if_pos image,
      if_pos (neg_le_neg image)] at integral ⊢
    exact ⟨reflectArea integral.1, reflectArea integral.2⟩
  have increasing : MonotoneOn (fun t => -φ t) (Icc a b) :=
    fun _ hx _ hy before => neg_le_neg (decreasing hx hy before)
  have derivative : IntervalPrimitive a b (fun t => -D t) (fun t => -φ t) :=
    fun t ht => ⟨(primitive t ht).1, (primitive t ht).2.neg⟩
  have result := p110_l36_increasing ordered increasing derivative (negateArea area) reflected
  simpa only [neg_neg, Complex.ofReal_neg, mul_neg] using result.neg

abbrev ComplexDecreasingSubstitution := @p110_l36_decreasing

end Tao.Analysis2.Chapter05
