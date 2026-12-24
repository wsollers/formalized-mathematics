import Tao.Analysis2.Chapter03.StepArea
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! For the continuous variant in Example 3.2.6, compare a continuous
derivative on [0,1] with the slopes of a sufficiently fine subdivision. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Set

variable {a b L : ℝ} {f g F : ℝ → ℝ}

lemma StepArea.congrOpen (area : StepArea f a b L) (same : EqOn f g (Ioo a b)) :
    StepArea g a b L := by
  induction area with
  | constant ordered value =>
    exact .constant ordered fun x inside => (same inside).symm.trans (value x inside)
  | join first second left right =>
    exact .join (left fun _ inside => same ⟨inside.1, inside.2.trans_le second.ordered⟩)
      (right fun _ inside => same ⟨first.ordered.trans_lt inside.1, inside.2⟩)

lemma StepArea.addConstant (area : StepArea f a b L) (c : ℝ) :
    StepArea (fun x => f x + c) a b (L + c * (b - a)) := by
  induction area with
  | constant ordered value =>
    rw [← add_mul]
    exact .constant ordered fun x inside => congrArg (· + c) (value x inside)
  | @join a b m u v _ _ left right =>
    rw [show u + v + c * (b - a) = u + c * (m - a) + (v + c * (b - m)) by ring]
    exact left.join right

private lemma approximateBySlopes (continuous : Continuous f)
    (derivative : ∀ x, HasDerivAt F (f x) x) (ε : ℝ) (positive : 0 < ε) :
    ∃ g, StepArea g 0 1 (F 1 - F 0) ∧ ∀ x ∈ Icc (0 : ℝ) 1, |f x - g x| ≤ ε := by
  have uniform : UniformContinuousOn f (Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous continuous.continuousOn
  obtain ⟨δ, radius, controls⟩ := Metric.uniformContinuousOn_iff.mp uniform ε positive
  have onPiece (a b : ℝ) (left : 0 ≤ a) (right : b ≤ 1) (ordered : a < b)
      (short : b - a < δ) :
      ∃ g, StepArea g a b (F b - F a) ∧ ∀ x ∈ Icc a b, |f x - g x| ≤ ε := by
    obtain ⟨c, between, slope⟩ := exists_hasDerivAt_eq_slope F f ordered
      (fun x _ => (derivative x).continuousAt.continuousWithinAt) (fun x _ => derivative x)
    refine ⟨fun _ => f c, ?_, ?_⟩
    · rw [← (eq_div_iff (sub_pos.mpr ordered).ne').mp slope]
      exact .constant ordered.le fun _ _ => rfl
    · intro x inside
      have near : dist x c < δ := by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [inside.1, inside.2, between.1, between.2]
      exact (controls x ⟨left.trans inside.1, inside.2.trans right⟩ c
        ⟨left.trans between.1.le, between.2.le.trans right⟩ near).le
  -- Bisect until the length is less than the uniform radius.
  have subdivision (n : ℕ) (a b : ℝ) (left : 0 ≤ a) (right : b ≤ 1) (ordered : a < b)
      (length : b - a < (n + 1 : ℝ) * δ) :
      ∃ g, StepArea g a b (F b - F a) ∧ ∀ x ∈ Icc a b, |f x - g x| ≤ ε := by
    induction n generalizing a b with
    | zero => exact onPiece a b left right ordered (by simpa using length)
    | succ n previous =>
      let m := (a + b) / 2
      have before : a < m := by unfold m; linarith
      have after : m < b := by unfold m; linarith
      rw [Nat.cast_succ] at length
      have nonnegative : 0 ≤ (n : ℝ) * δ := by positivity
      obtain ⟨u, first, firstBound⟩ := previous a m left (after.le.trans right) before
        (by unfold m; linarith)
      obtain ⟨v, second, secondBound⟩ := previous m b (left.trans before.le) right after
        (by unfold m; linarith)
      let g := fun x => if x ≤ m then u x else v x
      refine ⟨g, ?_, ?_⟩
      · have firstArea : StepArea g a m (F m - F a) :=
          first.congrOpen fun x inside => (if_pos inside.2.le).symm
        have secondArea : StepArea g m b (F b - F m) :=
          second.congrOpen fun x inside => (if_neg inside.1.not_ge).symm
        rw [show F b - F a = F m - F a + (F b - F m) by ring]
        exact firstArea.join secondArea
      · intro x inside
        by_cases beforeMidpoint : x ≤ m
        · simpa [g, beforeMidpoint] using firstBound x ⟨inside.1, beforeMidpoint⟩
        · simpa [g, beforeMidpoint] using secondBound x ⟨(not_le.mp beforeMidpoint).le, inside.2⟩
  obtain ⟨n, large⟩ := exists_nat_gt (1 / δ)
  exact subdivision n 0 1 le_rfl le_rfl zero_lt_one
    (by linarith [(div_lt_iff₀ radius).mp large])

/-- On [0,1], a continuous derivative has Riemann integral F(1) − F(0). -/
lemma RiemannArea.ofDerivative (continuous : Continuous f)
    (derivative : ∀ x, HasDerivAt F (f x) x) : RiemannArea f 0 1 (F 1 - F 0) := by
  have sandwich (ε : ℝ) (positive : 0 < ε) :
      (∃ u, StepArea u 0 1 (F 1 - F 0 - ε) ∧ ∀ x ∈ Icc (0 : ℝ) 1, u x ≤ f x) ∧
      (∃ v, StepArea v 0 1 (F 1 - F 0 + ε) ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x ≤ v x) := by
    obtain ⟨g, area, near⟩ := approximateBySlopes continuous derivative ε positive
    constructor
    · refine ⟨fun x => g x + -ε, ?_, fun x inside => ?_⟩
      · rw [sub_eq_add_neg (F 1 - F 0) ε]
        simpa only [sub_zero, mul_one] using area.addConstant (-ε)
      · linarith [(abs_le.mp (near x inside)).1]
    · refine ⟨fun x => g x + ε, ?_, fun x inside => ?_⟩
      · simpa only [sub_zero, mul_one] using area.addConstant ε
      · linarith [(abs_le.mp (near x inside)).2]
  refine ⟨zero_le_one, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · obtain ⟨M, bound⟩ := isCompact_Icc.bddAbove_image
      (continuous.abs.continuousOn (s := Icc (0 : ℝ) 1))
    exact ⟨M, fun x inside => bound (mem_image_of_mem _ inside)⟩
  · rintro s ⟨u, lower, below⟩
    apply le_of_forall_pos_le_add
    intro ε positive
    obtain ⟨v, upper, above⟩ := (sandwich ε positive).2
    exact lower.mono upper fun x inside => (below x inside).trans (above x inside)
  · intro s upperBound
    apply le_of_forall_pos_le_add
    intro ε positive
    have estimate : F 1 - F 0 - ε ≤ s := upperBound (sandwich ε positive).1
    linarith
  · rintro t ⟨v, upper, above⟩
    apply le_of_forall_pos_le_add
    intro ε positive
    obtain ⟨u, lower, below⟩ := (sandwich ε positive).1
    have estimate := lower.mono upper fun x inside => (below x inside).trans (above x inside)
    linarith
  · intro t lowerBound
    exact le_of_forall_pos_le_add fun ε positive => lowerBound (sandwich ε positive).2

end
end Tao.Analysis2.Chapter03
