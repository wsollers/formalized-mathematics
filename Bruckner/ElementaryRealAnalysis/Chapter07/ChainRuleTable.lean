import Bruckner.ElementaryRealAnalysis.Chapter07.ChainRule
import Bruckner.ElementaryRealAnalysis.Chapter07.DerivativeAlgebraTable
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! §7.3.2. Figure 7.5 repeats all five rows of Figure 7.3. To show that a
value is undetermined, keep the whole table fixed and vary only `g` above 5½. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

abbrev figure_7_5 := figure_7_3
abbrev ChainRuleFunctionAndDerivativeData := figure_7_5

variable {f g : ℝ → ℝ}

theorem exercise_7_3_16 (h : figure_7_5 f g) :
    HasDerivAt (f ∘ g) 8 1 ∧ HasDerivAt (g ∘ f) 0 1 := by
  obtain ⟨⟨hf₁, hf₂, _⟩, ⟨hg₁, _, hg₃, _⟩⟩ := h
  exact ⟨(hf₂.2.comp_of_eq 1 hg₁.2 hg₁.1.symm).congr_deriv (by norm_num),
    (hg₃.2.comp_of_eq 1 hf₁.2 hf₁.1.symm).congr_deriv (by norm_num)⟩

abbrev BothCompositeDerivativesAtOne := @exercise_7_3_16

theorem exercise_7_3_16_fg_three (h : figure_7_5 f g) : HasDerivAt (f ∘ g) 0 3 := by
  have hf₁ := h.1.1
  have hg₃ := h.2.2.2.1
  exact (hf₁.2.comp_of_eq 3 hg₃.2 hg₃.1.symm).congr_deriv (mul_zero _)

abbrev FirstAfterSecondDerivativeAtThree := @exercise_7_3_16_fg_three

private theorem replaceBeyondTable {x y a d : ℝ} (hx : x < 11 / 2)
    (h : g x = y ∧ HasDerivAt g a x) :
    (if x < 11 / 2 then g x else d * x) = y ∧
    HasDerivAt (fun t => if t < 11 / 2 then g t else d * t) a x := by
  refine ⟨(if_pos hx).trans h.1, h.2.congr_of_eventuallyEq ?_⟩
  filter_upwards [gt_mem_nhds hx] with t ht
  exact if_pos ht

theorem exercise_7_3_16_gf_three :
    ∃ f : ℝ → ℝ, ∀ d : ℝ, ∃ g : ℝ → ℝ, figure_7_5 f g ∧
      HasDerivAt g d 6 ∧ HasDerivAt (g ∘ f) d 3 := by
  obtain ⟨g, h⟩ := exercise_7_3_2_second
  obtain ⟨f, ⟨hf, hg₁, hg₂, hg₃, hg₄, hg₅⟩, _⟩ := h 0
  refine ⟨f, fun d => ?_⟩
  let k : ℝ → ℝ := fun t => if t < 11 / 2 then g t else d * t
  have hk : HasDerivAt k d 6 := by
    refine (hasDerivAt_const_mul d).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show (11 : ℝ) / 2 < 6 by norm_num)] with t ht
    exact if_neg (not_lt.mpr (le_of_lt ht))
  have hf₃ := hf.2.2.1
  refine ⟨k, ⟨hf, ?_, ?_, ?_, ?_, ?_⟩, hk,
    (hk.comp_of_eq 3 hf₃.2 hf₃.1.symm).congr_deriv (mul_one _)⟩
  · exact replaceBeyondTable (d := d) (by norm_num) hg₁
  · exact replaceBeyondTable (d := d) (by norm_num) hg₂
  · exact replaceBeyondTable (d := d) (by norm_num) hg₃
  · exact replaceBeyondTable (d := d) (by norm_num) hg₄
  · exact replaceBeyondTable (d := d) (by norm_num) hg₅

abbrev MissingSlopeAtSixAllowsAnyCompositeDerivative := exercise_7_3_16_gf_three

theorem exercise_7_3_16_square (h : figure_7_5 f g) :
    HasDerivAt (fun t => f t ^ 2) 18 1 := by
  exact (h.1.1.2.fun_pow 2).congr_deriv (by norm_num [h.1.1.1])

abbrev PointwiseSquareDerivativeAtOne := @exercise_7_3_16_square

theorem exercise_7_3_16_self (h : figure_7_5 f g) : HasDerivAt (f ∘ f) 3 1 := by
  have hf₁ := h.1.1
  have hf₃ := h.1.2.2.1
  exact (hf₃.2.comp_of_eq 1 hf₁.2 hf₁.1.symm).congr_deriv (one_mul _)

abbrev SelfCompositionDerivativeAtOne := @exercise_7_3_16_self

end Bruckner.ElementaryRealAnalysis.Chapter07
