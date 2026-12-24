import Tao.Analysis2.Chapter03.FunctionSeries
import Tao.Analysis2.Chapter03.UniformRiemannLimit

/-! Corollary 3.6.2 and Exercise 3.6.1 (PDF 68–69).
Integrate the partial sums, then apply Theorem 3.6.1. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Set Filter Topology

variable {a b L M : ℝ} {f g : ℝ → ℝ} {F : ℕ → ℝ → ℝ} {s : ℕ → ℝ}

/-- Insert the cuts of the first subdivision into the second one. -/
lemma StepArea.add (left : StepArea f a b L) (right : StepArea g a b M) :
    StepArea (fun x => f x + g x) a b (L + M) := by
  induction left generalizing M with
  | @constant a b c _ value =>
    rw [add_comm]
    apply (right.addConstant c).congrOpen
    intro x hx
    change g x + c = f x + g x
    rw [value x hx, add_comm]
  | join first second addLeft addRight =>
    obtain ⟨u, v, start, finish, total⟩ := right.cut ⟨first.ordered, second.ordered⟩
    rw [← total, add_add_add_comm]
    exact (addLeft start).join (addRight finish)

lemma RiemannArea.add (hf : RiemannArea f a b L) (hg : RiemannArea g a b M) :
    RiemannArea (fun x => f x + g x) a b (L + M) := by
  have bounded : ∃ B : ℝ, ∀ x ∈ Icc a b, |f x + g x| ≤ B := by
    obtain ⟨U, left⟩ := hf.bounded
    obtain ⟨V, right⟩ := hg.bounded
    exact ⟨U+V, fun x hx => (abs_add_le ..).trans (add_le_add (left x hx) (right x hx))⟩
  let sum := fun x => f x + g x
  obtain ⟨lower, upper, order⟩ := darbouxBounds (f := sum) hf.ordered bounded
  have below : L + M ≤ lowerDarboux sum a b := by
    apply le_sub_iff_add_le.mp
    apply hf.lower.2
    rintro u ⟨p, hp, left⟩
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    apply hg.lower.2
    rintro v ⟨q, hq, right⟩
    rw [le_sub_iff_add_le, add_comm]
    exact lower.1 ⟨_, hp.add hq, fun x hx => add_le_add (left x hx) (right x hx)⟩
  have above : upperDarboux sum a b ≤ L + M := by
    apply sub_le_iff_le_add.mp
    apply hf.upper.2
    rintro u ⟨p, hp, left⟩
    rw [sub_le_iff_le_add, add_comm u, ← sub_le_iff_le_add]
    apply hg.upper.2
    rintro v ⟨q, hq, right⟩
    rw [sub_le_iff_le_add, add_comm v]
    exact upper.1 ⟨_, hp.add hq, fun x hx => add_le_add (left x hx) (right x hx)⟩
  rw [le_antisymm (order.trans above) below] at lower
  rw [le_antisymm above (below.trans order)] at upper
  exact ⟨hf.ordered, bounded, lower, upper⟩

lemma ClosedIntervalArea.add (hf : ClosedIntervalArea f a b L) (hg : ClosedIntervalArea g a b M) :
    ClosedIntervalArea (fun x => f x + g x) a b (L + M) := by
  by_cases ordered : a ≤ b
  · simp only [ClosedIntervalArea, if_pos ordered] at hf hg ⊢
    exact hf.add hg
  · simp only [ClosedIntervalArea, if_neg ordered] at hf hg ⊢
    rw [hf, hg, zero_add]

theorem areaOfPartialSum (h : ∀ n, 0 < n → ClosedIntervalArea (F n) a b (s n)) (N : ℕ) :
    ClosedIntervalArea (FunctionSum F N) a b (∑ i ∈ Finset.range N, s (i+1)) := by
  induction N with
  | zero =>
    rw [show FunctionSum F 0 = fun _ => 0 by funext x; simp [FunctionSum, p065_l12]]
    simp only [Finset.range_zero, Finset.sum_empty, ClosedIntervalArea]
    split
    · exact RiemannArea.zero ‹a ≤ b›
    · trivial
  | succ N previous =>
    rw [functionSumSucc, Finset.sum_range_succ]
    exact previous.add (h (N+1) (Nat.succ_pos N))

theorem corollary_3_6_2 (h : ∀ n, 0 < n → ClosedIntervalArea (F n) a b (s n))
    (ht : UniformSeries (fun n (x : ↥(Icc a b)) => F n x) (fun x => f x)) :
    ∃ A, ClosedIntervalArea f a b A ∧
      Tendsto (fun N => ∑ i ∈ Finset.range N, s (i+1)) atTop (𝓝 A) := by
  obtain ⟨A, area, limit⟩ := theorem_3_6_1 (F := FunctionSum F) (f := f)
    (s := fun N => ∑ i ∈ Finset.range N, s (i+1)) (fun n _ => areaOfPartialSum h n) ht
  exact ⟨A, area, convergenceBridge.mp limit⟩

abbrev IntegrateUniformSeries := @corollary_3_6_2
abbrev exercise_3_6_1 := @corollary_3_6_2
abbrev VerifyTermwiseIntegration := @exercise_3_6_1

end

end Tao.Analysis2.Chapter03
