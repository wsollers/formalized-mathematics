import Tao.Analysis2.Chapter04.AbelLimit
import Tao.Analysis2.Chapter04.RealAnalytic

/-! Theorem 4.3.1 (PDF 86–89). Use a signed radius to combine the
coefficient substitution and the reflection in the left endpoint proof. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter07

open scoped Classical

variable {c : ℕ → ℝ} {a R L : ℝ}

theorem theorem_4_3_1_left (hR : 0 < R) (h : SumsTo (fun n => c n*(-R)^n) L) :
    Tendsto (PowerSeriesSum a c) (𝓝[centered a R] (a-R)) (𝓝 L) := by
  rw [sub_eq_add_neg a R]
  exact abelEndpoint hR ((abs_neg R).trans (abs_of_pos hR)) h

abbrev AbelLeftEndpoint := @theorem_4_3_1_left

theorem theorem_4_3_1 (a : ℝ) (hR : 0 < R) (hr : Radius c = ENNReal.ofReal R) :
    (∀ x ∈ centered a R, SumsTo (terms a c x) (PowerSeriesSum a c x)) ∧
    (SeriesConverges (terms a c (a+R)) →
      Tendsto (PowerSeriesSum a c) (𝓝[centered a R] (a+R)) (𝓝 (PowerSeriesSum a c (a+R)))) ∧
    (SeriesConverges (terms a c (a-R)) →
      Tendsto (PowerSeriesSum a c) (𝓝[centered a R] (a-R)) (𝓝 (PowerSeriesSum a c (a-R)))) := by
  refine ⟨fun x hx => p080_l49 ?_,?_,?_⟩
  · change ENNReal.ofReal |x-a| < Radius c
    rw [hr,ENNReal.ofReal_lt_ofReal_iff hR]
    exact memCentered.mp hx
  · rintro ⟨L,hL⟩
    rw [sumOfConvergentTerms hL]
    apply theorem_4_3_1_right hR
    unfold terms PowerTerm definition_4_1_1 at hL
    rwa [add_sub_cancel_left] at hL
  · rintro ⟨L,hL⟩
    rw [sumOfConvergentTerms hL]
    apply theorem_4_3_1_left hR
    unfold terms PowerTerm definition_4_1_1 at hL
    rwa [sub_right_comm a R a,sub_self,zero_sub] at hL

abbrev AbelTheorem := @theorem_4_3_1

end

end Tao.Analysis2.Chapter04
