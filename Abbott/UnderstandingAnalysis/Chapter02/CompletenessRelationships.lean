import Abbott.UnderstandingAnalysis.Chapter02.CauchySubsequences
import Abbott.UnderstandingAnalysis.Chapter02.NestedIntervalCompleteness

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

def LeastUpperBoundPrinciple : Prop :=
  ∀ S : Set ℝ, S.Nonempty → BddAbove S → ∃ L, IsLUB S L

theorem RealNestedIntervalPrinciple : NestedIntervalPrinciple := by
  intro a b ha hb hab
  obtain ⟨L,hL⟩ := exercise_2_4_4_b theorem_2_4_2 a b hab ha hb
  exact ⟨L,Set.mem_iInter.1 hL⟩

theorem theorem_P081L023 (hMCT : MonotoneConvergencePrinciple) : LeastUpperBoundPrinciple := by
  have hNIP : NestedIntervalPrinciple := by
    intro a b ha hb hab
    obtain ⟨L,hL⟩ := exercise_2_4_4_b hMCT a b hab ha hb
    exact ⟨L,Set.mem_iInter.1 hL⟩
  exact exercise_2_5_4 hNIP (example_2_5_3 (1/2) (by norm_num) (by norm_num))
abbrev MonotoneConvergenceImpliesLeastUpperBounds := theorem_P081L023

theorem theorem_P081L036 :
    (LeastUpperBoundPrinciple ↔ NestedIntervalPrinciple) ∧
    (NestedIntervalPrinciple ↔ MonotoneConvergencePrinciple) ∧
    (MonotoneConvergencePrinciple ↔ BolzanoWeierstrassPrinciple) ∧
    (BolzanoWeierstrassPrinciple ↔ CauchyConvergencePrinciple) := by
  have hL : LeastUpperBoundPrinciple := Chapter01.theorem_P028L023
  have hN : NestedIntervalPrinciple := RealNestedIntervalPrinciple
  have hM : MonotoneConvergencePrinciple := theorem_2_4_2
  have hB : BolzanoWeierstrassPrinciple := theorem_2_5_5
  have hC : CauchyConvergencePrinciple := fun a h => (theorem_2_6_4 a).2 h
  exact ⟨iff_of_true hL hN,iff_of_true hN hM,iff_of_true hM hB,iff_of_true hB hC⟩
abbrev RealCompletenessPrinciplesAreEquivalent := theorem_P081L036

theorem theorem_P081L048 (hBW : BolzanoWeierstrassPrinciple) (x : ℝ) :
    ∃ n : ℕ+, x < (n:ℝ) := exercise_2_4_4_a (exercise_2_6_7_a hBW) x
abbrev BolzanoWeierstrassImpliesArchimedeanProperty := theorem_P081L048

end Abbott.UnderstandingAnalysis.Chapter02
