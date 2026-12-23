import Tao.Analysis2.Chapter04.RadiusTests
import Tao.Analysis1.Chapter07.Boundary

/-! Example 4.1.7 (PDF 81). Recover the radius from convergence and
divergence, having established them independently by the ratio test. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Filter Topology Set Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07
open scoped ENNReal

theorem p081_l15 (a : ℝ) (c : ℕ → ℝ) (R : ℝ≥0∞)
    (inside : ∀ x, ENNReal.ofReal |x-a| < R → SeriesConverges (terms a c x))
    (outside : ∀ x, R < ENNReal.ofReal |x-a| → SeriesDiverges (terms a c x)) :
    Radius c = R := by
  rcases lt_trichotomy (Radius c) R with h|h|h
  · obtain ⟨r,hr,h₁,h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    have he : |a+r-a| = r := by rw [add_sub_cancel_left,abs_of_nonneg hr]
    exact (theorem_4_1_6_a (a := a) (x := a+r) (c := c) (by rwa [he])
      (inside (a+r) (by rwa [he]))).elim
  · exact h
  · obtain ⟨r,hr,h₁,h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
    have he : |a+r-a| = r := by rw [add_sub_cancel_left,abs_of_nonneg hr]
    exact (outside (a+r) (by rwa [he])
      (proposition_7_2_9 (theorem_4_1_6_b (by rwa [he]))).choose).elim

abbrev RecoverRadiusFromConvergence := p081_l15

def indexTail (x : ℝ) := dropTerms 1 (terms 1 (fun n => n) x)

theorem indexTailFormula (x : ℝ) (i : ℕ) :
    indexTail x i = Tao.Analysis1.Chapter06.count i * (x-1)^(i+1) := by
  simp [indexTail,dropTerms,terms,PowerTerm,definition_4_1_1,Tao.Analysis1.Chapter06.count,
    Nat.add_comm 1 i]

theorem indexTailNonzero {x : ℝ} (hx : x ≠ 1) (i : ℕ) : indexTail x i ≠ 0 := by
  rw [indexTailFormula]
  exact mul_ne_zero (countPos i).ne' (pow_ne_zero _ (sub_ne_zero.mpr hx))

theorem example_4_1_7_ratio {x : ℝ} (hx : x ≠ 1) :
    Approaches (ratios (magnitude (indexTail x))) |x-1| := by
  have h := p197_l26.mul_const |x-1|
  rw [one_mul] at h
  apply h.congr
  intro i
  have hp : 0 < |x-1| := abs_pos.mpr (sub_ne_zero.mpr hx)
  rw [ratios,ratios,magnitude,magnitude,indexTailFormula,indexTailFormula,
    abs_mul,abs_mul,abs_pow,abs_pow,abs_of_pos (countPos _),abs_of_pos (countPos _),
    pow_succ _ (i+1)]
  field_simp

abbrev RatioOfWeightedPowers := @example_4_1_7_ratio

theorem example_4_1_7_inner (x : ℝ) (h : |x-1| < 1) :
    SeriesConverges (terms 1 (fun n => n) x) := by
  by_cases hx : x = 1
  · subst x
    exact ⟨_,(p079_l25 _ _).1⟩
  have he := ((EqualEnvelopes ..).mp (example_4_1_7_ratio hx)).1
  exact (drop_iff _ 1).mp (corollary_7_5_3_a 1 (indexTailNonzero hx)
    (he.trans_lt (EReal.coe_lt_coe_iff.mpr h))).2

abbrev WeightedPowersConvergeInside := example_4_1_7_inner

theorem example_4_1_7_outer (x : ℝ) (h : 1 < |x-1|) :
    SeriesDiverges (terms 1 (fun n => n) x) := by
  have hx : x ≠ 1 := by rintro rfl; norm_num at h
  have he := ((EqualEnvelopes ..).mp (example_4_1_7_ratio hx)).2
  exact fun hc => (corollary_7_5_3_b 1 (indexTailNonzero hx)
    ((EReal.coe_lt_coe_iff.mpr h).trans_eq he.symm)).1 ((drop_iff _ 1).mpr hc)

abbrev WeightedPowersDivergeOutside := example_4_1_7_outer

theorem example_4_1_7 : Radius (fun n => n) = 1 := by
  apply p081_l15 1
  · intro x hx
    apply example_4_1_7_inner
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (by simpa using hx)
  · intro x hx
    apply example_4_1_7_outer
    exact (ENNReal.ofReal_lt_ofReal_iff'.mp (by simpa using hx :
      ENNReal.ofReal 1 < ENNReal.ofReal |x-1|)).1

abbrev WeightedPowersUnitRadius := example_4_1_7

end

end Tao.Analysis2.Chapter04
