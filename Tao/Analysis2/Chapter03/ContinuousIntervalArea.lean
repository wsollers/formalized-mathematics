import Tao.Analysis2.Chapter03.UniformRiemannLimit

/-! A continuous function has a Riemann integral on every closed interval.
For Lemma 3.8.5, use uniform continuity to construct a step function with
arbitrarily small error. Its two vertical translates bound the Darboux gap. -/

namespace Tao.Analysis2.Chapter03

open Set

variable {f : ℝ → ℝ} {a b : ℝ}

private lemma approximateBySteps (ordered : a ≤ b) (continuous : ContinuousOn f (Icc a b))
    {ε : ℝ} (positive : 0 < ε) :
    ∃ g s, StepArea g a b s ∧ ∀ x ∈ Icc a b, |f x - g x| ≤ ε := by
  obtain ⟨δ, radius, controls⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous continuous) ε positive
  have divide (n : ℕ) (u v : ℝ) (left : a ≤ u) (right : v ≤ b) (proper : u ≤ v)
      (short : v - u < (n+1 : ℝ) * δ) :
      ∃ g s, StepArea g u v s ∧ ∀ x ∈ Icc u v, |f x - g x| ≤ ε := by
    induction n generalizing u v with
    | zero =>
      refine ⟨fun _ => f u, _, .constant proper (fun _ _ => rfl), ?_⟩
      intro x hx
      have close : dist x u < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
        exact (sub_le_sub_right hx.2 u).trans_lt (by simpa using short)
      rw [← Real.dist_eq]
      exact (controls x ⟨left.trans hx.1, hx.2.trans right⟩ u ⟨left, proper.trans right⟩ close).le
    | succ n previous =>
      let m := (u+v)/2
      have first : u ≤ m := by unfold m; linarith
      have last : m ≤ v := by unfold m; linarith
      rw [Nat.cast_succ] at short
      have nonnegative : 0 ≤ (n : ℝ) * δ := by positivity
      obtain ⟨g, s, start, nearLeft⟩ := previous u m left (last.trans right) first
        (by unfold m; linarith)
      obtain ⟨h, t, finish, nearRight⟩ := previous m v (left.trans first) right last
        (by unfold m; linarith)
      let step := fun x => if x ≤ m then g x else h x
      refine ⟨step, s+t, .join (m := m) (start.congrOpen ?_) (finish.congrOpen ?_), ?_⟩
      · exact fun _ hx => (if_pos hx.2.le).symm
      · exact fun _ hx => (if_neg hx.1.not_ge).symm
      · intro x hx
        by_cases before : x ≤ m
        · simpa [step, before] using nearLeft x ⟨hx.1, before⟩
        · simpa [step, before] using nearRight x ⟨(not_le.mp before).le, hx.2⟩
  obtain ⟨n, large⟩ := exists_nat_gt ((b-a)/δ)
  exact divide n a b le_rfl le_rfl ordered (by linarith [(div_lt_iff₀ radius).mp large])

theorem continuousIntervalArea (continuous : ContinuousOn f (Icc a b)) :
    ∃ L, ClosedIntervalArea f a b L := by
  by_cases ordered : a ≤ b
  · simp only [ClosedIntervalArea, if_pos ordered]
    obtain ⟨M, bound⟩ := isCompact_Icc.bddAbove_image continuous.abs
    have bounded : ∃ M, ∀ x ∈ Icc a b, |f x| ≤ M :=
      ⟨M, fun x inside => bound (mem_image_of_mem _ inside)⟩
    obtain ⟨lower, upper, order⟩ := darbouxBounds ordered bounded
    have equal : upperDarboux f a b = lowerDarboux f a b := by
      refine le_antisymm ?_ order
      by_contra! gap
      obtain ⟨ε, positive, small⟩ := exists_pos_mul_lt (sub_pos.mpr gap) (2 * (b-a))
      obtain ⟨g, s, step, close⟩ := approximateBySteps ordered continuous positive
      have below : s + -ε * (b-a) ≤ lowerDarboux f a b := lower.1
        ⟨_, step.addConstant (-ε), fun x hx => by linarith [(abs_le.mp (close x hx)).1]⟩
      have above : upperDarboux f a b ≤ s + ε * (b-a) := upper.1
        ⟨_, step.addConstant ε, fun x hx => by linarith [(abs_le.mp (close x hx)).2]⟩
      linarith only [small, below, above]
    rw [equal] at upper
    exact ⟨_, ordered, bounded, lower, upper⟩
  · exact ⟨0, by simp [ClosedIntervalArea, ordered]⟩

end Tao.Analysis2.Chapter03
