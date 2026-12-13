import Bruckner.ElementaryRealAnalysis.Chapter07.DerivedNumbersExamples

/-! Exercise 7.8.4 (PDF 465). Addition of finite secants commutes with
coercion, but the upper limit inequality needs a defined sum of limits. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter DerivedNumbers
open scoped Topology

private theorem slopes_sum (f g : ℝ → ℝ) (x : ℝ) :
    (fun y => (slope (f + g) x y : EReal)) =
      (fun y => (slope f x y : EReal)) + (fun y => (slope g x y : EReal)) := by
  funext y
  simp only [Pi.add_apply, slope_def_field, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  ring

private theorem zero_upper_right :
    UpperRightDini (0 : ℝ → ℝ) 0 = 0 := by
  have hz : Tendsto (fun y => (slope (0 : ℝ → ℝ) 0 y : EReal)) (𝓝[>] 0) (𝓝 0) := by
    simp only [slope_def_field, Pi.zero_apply, sub_self, zero_div, EReal.coe_zero]
    exact tendsto_const_nhds
  exact hz.limsup_eq

/-- Part (a), corrected: neither order of the pair of opposite infinities
is an admissible right-hand side. No continuity or finite bound is needed. -/
theorem exercise_7_8_4_a_corrected (f g : ℝ → ℝ) (x : ℝ)
    (h : UpperRightDini f x ≠ ⊥ ∨ UpperRightDini g x ≠ ⊤)
    (h' : UpperRightDini f x ≠ ⊤ ∨ UpperRightDini g x ≠ ⊥) :
    UpperRightDini (f + g) x ≤ UpperRightDini f x + UpperRightDini g x := by
  unfold UpperRightDini
  rw [slopes_sum]
  exact EReal.limsup_add_le (f := 𝓝[>] x) (u := fun y => (slope f x y : EReal))
    (v := fun y => (slope g x y : EReal)) h h'

abbrev UpperRightDiniSubadditiveForDefinedSums := exercise_7_8_4_a_corrected

/-- Even continuous summands can give `+∞` and `-∞`. Their pointwise sum
vanishes, whereas `EReal` totalizes this particular sum of limits to `⊥`. -/
theorem exercise_7_8_4_a_counterexample :
    ∃ f g : ℝ → ℝ, Continuous f ∧ Continuous g ∧
      UpperRightDini f 0 = ⊤ ∧ UpperRightDini g 0 = ⊥ ∧
      ¬ UpperRightDini (f + g) 0 ≤ UpperRightDini f 0 + UpperRightDini g 0 := by
  have hf : UpperRightDini Real.sqrt 0 = ⊤ := sqrt_right.limsup_eq
  have hl : LowerRightDini Real.sqrt 0 = ⊤ := sqrt_right.liminf_eq
  have hg : UpperRightDini (-Real.sqrt) 0 = ⊥ := by
    rw [(neg_right Real.sqrt).2, hl, EReal.neg_top]
  refine ⟨Real.sqrt, -Real.sqrt, Real.continuous_sqrt, Real.continuous_sqrt.neg, hf, hg, ?_⟩
  rw [add_neg_cancel, zero_upper_right, hf, hg, EReal.add_bot]
  exact EReal.bot_lt_zero.not_ge

abbrev OppositeInfiniteUpperRightDiniValuesInvalidateSubadditivity :=
  exercise_7_8_4_a_counterexample

/-- A bounded oscillation and its negative have different maximizing phases. -/
theorem exercise_7_8_4_b :
    ∃ f g : ℝ → ℝ, UpperRightDini f 0 = 1 ∧ UpperRightDini g 0 = 0 ∧
      UpperRightDini (f + g) 0 < UpperRightDini f 0 + UpperRightDini g 0 := by
  let f := fun x : ℝ => |x * Real.cos x⁻¹|
  have hl : LowerRightDini f 0 = 0 := exercise_7_8_3_a.2.2.1
  have hf : UpperRightDini f 0 = 1 := exercise_7_8_3_a.2.2.2.1
  have hg : UpperRightDini (-f) 0 = 0 := by rw [(neg_right f).2, hl, neg_zero]
  refine ⟨f, -f, hf, hg, ?_⟩
  rw [add_neg_cancel, zero_upper_right, hf, hg, add_zero]
  exact zero_lt_one

abbrev StrictUpperRightDiniSubadditivityExample := exercise_7_8_4_b

/-- Part (c). This includes every ordinarily defined sum. In the indeterminate
case `EReal` makes the left side bottom, so the inequality is then vacuous. -/
theorem exercise_7_8_4_c (f g : ℝ → ℝ) (x : ℝ) :
    LowerRightDini f x + LowerRightDini g x ≤ LowerRightDini (f + g) x := by
  unfold LowerRightDini
  rw [slopes_sum]
  exact EReal.le_liminf_add

abbrev LowerRightDiniSuperadditive := exercise_7_8_4_c

end Bruckner.ElementaryRealAnalysis.Chapter07
