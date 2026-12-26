import Tao.Analysis2.Chapter04.ComplexConvergence
import Tao.Analysis2.Chapter04.ExponentialSeries

/-! Exercise 4.6.12, first part (PDF 101). Use both strict ratio
conditions of Volume I. Convergence means convergence of ordered
partial sums. The absolute series is the real series of moduli. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07

variable {u : ℕ → ℂ}

def complexRatios (u : ℕ → ℂ) (n : ℕ) := ‖u (n+1) / u n‖

theorem complexRatiosEq (u : ℕ → ℂ) :
    complexRatios u = ratios (fun n => ‖u n‖) := by
  funext n
  rw [complexRatios,ratios,norm_div]

theorem exercise_4_6_12_ratio (hn : ∀ n, u n ≠ 0) :
    (UpperLimit (complexRatios u) < 1 →
      Summable (fun n => ‖u n‖) ∧ ∃ z, complexSumsTo u z) ∧
    (1 < LowerLimit (complexRatios u) →
      (¬∃ z, complexSumsTo u z) ∧ ¬Summable (fun n => ‖u n‖)) := by
  have hp (n : ℕ) : 0 < ‖u n‖ := (p099_l17 (hn n)).1
  have he : magnitude (fun n => ‖u n‖) = fun n => ‖u n‖ := by
    funext n
    exact abs_of_pos (hp n)
  rw [complexRatiosEq]
  constructor
  · intro h
    have ha := (corollary_7_5_3_a 0 (a := fun n => ‖u n‖)
      (fun n => (hp n).ne') (by rwa [he])).1
    have hs := (Tao.Analysis1.Chapter08.AbsoluteSummabilityBridge _).mp ha
    exact ⟨hs,_,hs.of_norm.hasSum.tendsto_sum_nat⟩
  · intro h
    obtain ⟨hl,hm,_⟩ := lemma_7_5_2 0 (a := fun n => ‖u n‖) hp
    have hu := h.trans_le (hl.trans hm)
    constructor
    · rintro ⟨z,hz⟩
      exact (p195_l35_corrected 0 hu).2
        ((definition_6_1_5_iff _ _).mp (complexTermsNull hz) 1 one_pos)
    · intro hs
      exact (theorem_7_5_1_b 0 _ hu).1 ⟨_,hs.hasSum.tendsto_sum_nat⟩

abbrev ComplexRatioTest := @exercise_4_6_12_ratio

end

end Tao.Analysis2.Chapter04
