import Tao.Analysis2.Chapter04.AbelLimit
import Tao.Analysis2.Chapter04.RealAnalytic

/-! Theorem 4.3.1 (PDF 86–89). Use a signed radius to combine the
coefficient substitution and the reflection in the left endpoint proof. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter07

open scoped Classical

variable {c : ℕ → ℝ} {a R q L : ℝ}

theorem p087_l57 (hq : q ≠ 0) (a x : ℝ) (c : ℕ → ℝ) :
    terms 0 (fun n => c n * q^n) ((x-a)/q) = terms a c x := by
  funext n
  unfold terms PowerTerm definition_4_1_1
  rw [sub_zero,mul_assoc,← mul_pow,mul_div_cancel₀ _ hq]

abbrev RescalePowerSeriesTerms := @p087_l57

theorem abelEndpoint (hR : 0 < R) (hq : |q| = R)
    (h : SumsTo (fun n => c n*q^n) L) :
    Tendsto (PowerSeriesSum a c) (𝓝[centered a R] (a+q)) (𝓝 L) := by
  have hn := abs_pos.mp (hq.trans_gt hR)
  have ht : Tendsto (fun x => (x-a)/q) (𝓝[centered a R] (a+q))
      (𝓝[Ioo (-1:ℝ) 1] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : Continuous (fun x => (x-a)/q) := by fun_prop
      simpa only [add_sub_cancel_left,div_self hn] using
        (hc.tendsto (a+q)).mono_left (nhdsWithin_le_nhds (s := centered a R))
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [mem_Ioo,← abs_lt,abs_div,hq,div_lt_one hR]
      exact memCentered.mp hx
  apply ((p087_l60 h).comp ht).congr
  intro x
  exact congrArg (fun s => if H : SeriesConverges s then SeriesValue _ H else 0)
    (p087_l57 hn a x c)

theorem theorem_4_3_1_right (hR : 0 < R) (h : SumsTo (fun n => c n*R^n) L) :
    Tendsto (PowerSeriesSum a c) (𝓝[centered a R] (a+R)) (𝓝 L) :=
  abelEndpoint hR (abs_of_pos hR) h

abbrev AbelRightEndpoint := @theorem_4_3_1_right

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
