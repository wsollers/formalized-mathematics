import Tao.Analysis2.Chapter04.ComplexConvergence
import Tao.Analysis2.Chapter04.ExponentialSeries

/-! PDF 100. Convergence at any point supplies a geometric
majorant on every strictly smaller disk. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07
open scoped ENNReal

variable {c : ℕ → ℂ} {a z : ℂ}

theorem p100_l53_outside (h : Radius (coefficientNorms c) < ENNReal.ofReal ‖z-a‖) :
    ¬ ∃ L, complexSumsTo (complexPowerTerms a c z) L := by
  rintro ⟨L,hL⟩
  obtain ⟨r,hr,h₁,h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hlt := (ENNReal.ofReal_lt_ofReal_iff'.mp h₂).1
  have hp := hr.trans_lt hlt
  have hq : |r / ‖z-a‖| < 1 := by
    rw [abs_of_nonneg (div_nonneg hr hp.le),div_lt_one hp]
    exact hlt
  obtain ⟨M,_,hb⟩ := ConvergentMajorant _ ⟨0,complexTermsNull hL⟩
  have hg := proposition_7_2_14_b ((lemma_7_3_3 _).2 hq).2 M
  have hm (n : ℕ) : |terms 0 (coefficientNorms c) r n| ≤ M * (r / ‖z-a‖)^n := by
    have ht := mul_le_mul_of_nonneg_right (hb n) (pow_nonneg (div_nonneg hr hp.le) n)
    rw [abs_norm,normPowerTerms] at ht
    apply le_trans _ ht
    simp only [terms,PowerTerm,definition_4_1_1,coefficientNorms,sub_zero,abs_mul,abs_norm,
      abs_pow,abs_of_nonneg hr,div_pow]
    have he : ‖z-a‖^n ≠ 0 := pow_ne_zero _ hp.ne'
    exact le_of_eq (by field_simp)
  obtain ⟨S,_,hS,_⟩ := exercise_7_3_1 hm hg
  exact theorem_4_1_6_a (a := 0) (c := coefficientNorms c) (x := r)
    (by rwa [sub_zero,abs_of_nonneg hr]) ⟨S,hS⟩

abbrev ComplexDivergenceOutsideRadius := @p100_l53_outside

end

end Tao.Analysis2.Chapter04
