import Tao.Analysis2.Chapter04.RadiusTests
import Tao.Analysis2.Chapter04.PowerSeriesMTest
import Tao.Analysis2.Chapter03.DerivativeSeries

/-! Theorem 4.1.6(c). On a closed interval inside the radius, the series of
absolute values at the right endpoint gives a majorant (PDF 80–81). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set
open scoped ENNReal Classical

variable {a x r : ℝ} {c : ℕ → ℝ}

theorem smallerRadius (hx : x ∈ convergenceInterval a c) :
    ∃ r > 0, ENNReal.ofReal r < Radius c ∧ x ∈ Ioo (a-r) (a+r) := by
  obtain ⟨r,_,hr,hR⟩ := ENNReal.lt_iff_exists_real_btwn.mp hx
  obtain ⟨hu,hp⟩ := ENNReal.ofReal_lt_ofReal_iff'.mp hr
  obtain ⟨hl,hh⟩ := abs_lt.mp hu
  exact ⟨r,hp,hR,by constructor <;> linarith⟩

theorem theorem_4_1_6_c (a : ℝ) (c : ℕ → ℝ) :
    ContinuousOn (PowerSeriesSum a c) (convergenceInterval a c) := by
  intro x hx
  obtain ⟨r,hr,hR,hx⟩ := smallerRadius hx
  have hn := Icc_mem_nhds hx.1 hx.2
  exact (((theorem_4_1_6_c_uniform a hr hR).2 x
    (Ioo_subset_Icc_self hx)).continuousAt hn).continuousWithinAt

abbrev ContinuousPowerSeriesSum := theorem_4_1_6_c
abbrev exercise_4_1_1_c := theorem_4_1_6_c
abbrev VerifyContinuousPowerSeries := exercise_4_1_1_c

end

end Tao.Analysis2.Chapter04
