import Tao.Analysis2.Chapter03.PolynomialApproximationIdentity

/-! The support and integral conventions of §3.8 (PDF 72–73).
The moment calculation and convolution estimates now use a common
Darboux integral, including its zero value on an empty interval. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Set

variable {a b c d t u : ℝ} {f : ℝ → ℝ}

abbrev CompactIntegral := CompactArea
abbrev ApproximateIdentity := ApproximationToIdentity

theorem integralEnlargement (support : SupportedOn a b f) (included : Icc a b ⊆ Icc c d)
    (area : ClosedIntervalArea f a b t) : ClosedIntervalArea f c d t := by
  by_cases ordered : a ≤ b
  · have left := (included (left_mem_Icc.mpr ordered)).1
    have right := (included (right_mem_Icc.mpr ordered)).2
    have larger := left.trans (ordered.trans right)
    rw [ClosedIntervalArea, if_pos ordered] at area
    rw [ClosedIntervalArea, if_pos larger]
    have bounded : ∃ M, ∀ x ∈ Icc c d, |f x| ≤ M := by
      obtain ⟨M, bound⟩ := area.bounded
      refine ⟨max M 0, fun x _ => ?_⟩
      by_cases inside : x ∈ Icc a b
      · exact (bound x inside).trans (le_max_left _ _)
      · rw [support x inside, abs_zero]
        exact le_max_right _ _
    obtain ⟨lower, upper, order⟩ := darbouxBounds larger bounded
    have below : t ≤ lowerDarboux f c d := by
      apply area.lower.2
      rintro s ⟨h, step, minorant⟩
      apply lower.1
      refine ⟨_, step.extendByZero left right, fun x _ => ?_⟩
      by_cases inside : x ∈ Icc a b
      · rw [indicator_of_mem inside]
        exact minorant x inside
      · rw [indicator_of_notMem inside, support x inside]
    have above : upperDarboux f c d ≤ t := by
      apply area.upper.2
      rintro s ⟨h, step, majorant⟩
      apply upper.1
      refine ⟨_, step.extendByZero left right, fun x _ => ?_⟩
      by_cases inside : x ∈ Icc a b
      · rw [indicator_of_mem inside]
        exact majorant x inside
      · rw [indicator_of_notMem inside, support x inside]
    rw [le_antisymm (order.trans above) below] at lower
    rw [le_antisymm above (below.trans order)] at upper
    exact ⟨larger, bounded, lower, upper⟩
  · have vanish : f = fun _ => 0 := funext fun x =>
      support x fun hx => ordered (hx.1.trans hx.2)
    rw [ClosedIntervalArea, if_neg ordered] at area
    rw [area, vanish, ClosedIntervalArea]
    split
    · exact RiemannArea.zero (by assumption)
    · rfl

abbrev supportIndependence := @supportedAreaUnique
abbrev compactIntegralOn := @compactAreaOn

theorem compactIntegralUnique (first : CompactIntegral f t) (second : CompactIntegral f u) :
    t = u := by
  obtain ⟨_, a, b, h, area⟩ := first
  obtain ⟨_, c, d, k, other⟩ := second
  exact supportedAreaUnique h k area other

end

end Tao.Analysis2.Chapter03
