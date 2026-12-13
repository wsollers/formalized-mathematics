import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-! §7.13.4–5. Mean-value points under endpoint normalization. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set

private theorem reciprocalPoint {f : ℝ → ℝ} {a b δ : ℝ} (hδ : 0 < δ) (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (he : f b - f a = δ) :
    ∃ x ∈ Ioo a b, 0 < deriv f x ∧ 1 / deriv f x = (b - a) / δ := by
  obtain ⟨x, hx, h⟩ := exists_deriv_eq_slope f hab hc hd
  rw [he] at h
  refine ⟨x, hx, ?_, ?_⟩
  · rw [h]
    exact div_pos hδ (sub_pos.mpr hab)
  · rw [h, one_div, inv_div]

/-- Cut off one rise of height `δ` at a time. We need no global monotonicity
of `f`: each remaining interval starts at the newly attained level. -/
private theorem reciprocalBlocks {f : ℝ → ℝ} {a b δ : ℝ} (hδ : 0 < δ) (n : ℕ)
    (hab : a < b) (hc : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (he : f b - f a = (n.succ : ℝ) * δ) :
    ∃ ξ : Fin n.succ → ℝ, Function.Injective ξ ∧
      (∀ i, ξ i ∈ Ioo a b ∧ 0 < deriv f (ξ i)) ∧
      (∑ i, 1 / deriv f (ξ i)) = (b - a) / δ := by
  induction n generalizing a with
  | zero =>
    obtain ⟨x, hx, hpos, hs⟩ := reciprocalPoint hδ hab hc hd (by simpa using he)
    refine ⟨fun _ => x, Function.injective_of_subsingleton _, fun _ => ⟨hx, hpos⟩, ?_⟩
    rw [Fin.sum_univ_one]
    exact hs
  | succ n ih =>
    have hpos : 0 < (n.succ : ℝ) * δ := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hδ
    rw [Nat.cast_succ, add_mul, one_mul] at he
    have hlevel : f a + δ ∈ Ioo (f a) (f b) := ⟨by linarith, by linarith⟩
    obtain ⟨c, hcin, hfc⟩ := intermediate_value_Ioo hab.le hc hlevel
    obtain ⟨x, hx, hxpos, hxs⟩ := reciprocalPoint hδ hcin.1
      (hc.mono (Icc_subset_Icc le_rfl hcin.2.le))
      (hd.mono (Ioo_subset_Ioo le_rfl hcin.2.le)) (by linarith)
    obtain ⟨ξ, hinj, hξ, hs⟩ := ih (a := c) hcin.2
      (hc.mono (Icc_subset_Icc hcin.1.le le_rfl))
      (hd.mono (Ioo_subset_Ioo hcin.1.le le_rfl)) (by linarith)
    have hnew : x ∉ Set.range ξ := by
      rintro ⟨i, hi⟩
      exact (hx.2.trans (hξ i).1.1).ne hi.symm
    refine ⟨Fin.cons (α := fun _ => ℝ) x ξ, Fin.cons_injective_of_injective hnew hinj, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero =>
        rw [Fin.cons_zero]
        exact ⟨⟨hx.1, hx.2.trans hcin.2⟩, hxpos⟩
      | succ i =>
        rw [Fin.cons_succ]
        exact ⟨⟨hcin.1.trans (hξ i).1.1, (hξ i).1.2⟩, (hξ i).2⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hxs, hs]
      ring

/-- `Fin n` labels the `n` points in order of construction, starting at
index zero. All reciprocals are taken at strictly positive derivatives. -/
theorem exercise_7_13_4 {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hd : DifferentiableOn ℝ f (Ioo 0 1)) (h₀ : f 0 = 0) (h₁ : f 1 = 1) (n : ℕ) :
    ∃ ξ : Fin n → ℝ, Function.Injective ξ ∧
      (∀ i, ξ i ∈ Ioo 0 1 ∧ 0 < deriv f (ξ i)) ∧
      (∑ i, 1 / deriv f (ξ i)) = (n : ℝ) := by
  cases n with
  | zero =>
    exact ⟨Fin.elim0, Function.injective_of_subsingleton _, fun i => Fin.elim0 i, by simp⟩
  | succ n =>
    have hn : 0 < (n.succ : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    obtain ⟨ξ, hinj, hξ, hs⟩ := reciprocalBlocks (one_div_pos.mpr hn) n zero_lt_one hc hd
      (by rw [h₁, h₀, sub_zero, one_div, mul_inv_cancel₀ hn.ne'])
    exact ⟨ξ, hinj, hξ, by simpa only [sub_zero, one_div, inv_inv] using hs⟩

abbrev DistinctPointsWithPrescribedReciprocalDerivativeSum := @exercise_7_13_4

theorem exercise_7_13_5 :
    let P := fun α : ℝ => ∀ f : ℝ → ℝ, DifferentiableOn ℝ f (Icc 0 1) →
      f 0 = 0 → f 1 = 1 → ∃ ξ ∈ Ioo (0 : ℝ) 1, deriv f ξ = α * ξ
    P 2 ∧ ∃! α, P α := by
  intro P
  have hs : Differentiable ℝ (fun t : ℝ => t ^ 2) :=
    fun x => (hasDerivAt_pow 2 x).differentiableAt
  have hds (x : ℝ) : deriv (fun t : ℝ => t ^ 2) x = 2 * x := by
    simpa using (hasDerivAt_pow 2 x).deriv
  have htwo : P 2 := by
    intro f hd h₀ h₁
    obtain ⟨ξ, hξ, he⟩ := exists_ratio_deriv_eq_ratio_slope f zero_lt_one hd.continuousOn
      (hd.mono Ioo_subset_Icc_self) (fun t => t ^ 2) hs.continuous.continuousOn hs.differentiableOn
    exact ⟨ξ, hξ, by simpa [h₀, h₁, hds] using he⟩
  refine ⟨htwo, 2, htwo, ?_⟩
  intro α hα
  obtain ⟨ξ, hξ, he⟩ := hα (fun t => t ^ 2) hs.differentiableOn (by norm_num) (by norm_num)
  rw [hds] at he
  exact mul_right_cancel₀ hξ.1.ne' he.symm

abbrev UniqueUniversalDerivativeCoefficientIsTwo := exercise_7_13_5

/-- The identity forces the midpoint, which fails for the cube. -/
theorem exercise_7_13_5_dependence :
    ¬ ∃ ξ ∈ Ioo (0 : ℝ) 1, ∀ f : ℝ → ℝ, DifferentiableOn ℝ f (Icc 0 1) →
      f 0 = 0 → f 1 = 1 → deriv f ξ = 2 * ξ := by
  rintro ⟨ξ, _, h⟩
  have hi := h id differentiable_id.differentiableOn rfl rfl
  rw [(hasDerivAt_id ξ).deriv] at hi
  have he : ξ = 1 / 2 := by linarith
  have hc := h (fun t => t ^ 3)
    (fun t _ => (hasDerivAt_pow 3 t).differentiableAt.differentiableWithinAt)
    (by norm_num) (by norm_num)
  rw [(hasDerivAt_pow 3 ξ).deriv, he] at hc
  norm_num at hc

abbrev MeanValuePointDependsOnTheFunction := exercise_7_13_5_dependence

end Bruckner.ElementaryRealAnalysis.Chapter07
