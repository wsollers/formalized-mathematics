import Tao.Analysis2.Chapter03.IntervalDerivatives
import Tao.Analysis2.Chapter03.UniformMetric

/-! Exercise 3.7.2, PDF 71. Use the mean value theorem on the difference
of two functions, with no continuity hypothesis on their derivatives. -/

namespace Tao.Analysis2.Chapter03

open Chapter01 Set

variable {a b x₀ x δ : ℝ} {f u d v : ℝ → ℝ}

theorem exercise_3_7_2_hint (hd : IntervalPrimitive a b d f) (hv : IntervalPrimitive a b v u)
    (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b) (bound : ∀ z ∈ Icc a b, |d z - v z| ≤ δ) :
    |(f x - u x) - (f x₀ - u x₀)| ≤ δ * |x-x₀| := by
  have derivative (z : ℝ) (hz : z ∈ Icc a b) :
      HasDerivWithinAt (f-u) ((d-v) z) (Icc a b) z :=
    (hd z hz).2.sub (hv z hz).2
  have ordered (p q : ℝ) (hp : p ∈ Icc a b) (hq : q ∈ Icc a b) (proper : p < q) :
      |(f-u) q - (f-u) p| ≤ δ * |q-p| := by
    have subset : Icc p q ⊆ Icc a b := Icc_subset_Icc hp.1 hq.2
    obtain ⟨z, inside, slope⟩ := exists_hasDerivAt_eq_slope (f-u) (d-v) proper
      (fun t ht => (derivative t (subset ht)).continuousWithinAt.mono subset)
      (fun t ht => (derivative t (subset (Ioo_subset_Icc_self ht))).hasDerivAt
        (Icc_mem_nhds (hp.1.trans_lt ht.1) (ht.2.trans_le hq.2)))
    rw [← (eq_div_iff (sub_pos.mpr proper).ne').mp slope, abs_mul]
    exact mul_le_mul_of_nonneg_right (bound z (subset (Ioo_subset_Icc_self inside))) (abs_nonneg _)
  rcases lt_trichotomy x₀ x with before | rfl | after
  · exact ordered _ _ hx₀ hx before
  · simp
  · rw [abs_sub_comm, abs_sub_comm x]
    exact ordered _ _ hx hx₀ after

abbrev MeanValueDifferenceBound := @exercise_3_7_2_hint

/-- When the two derivatives belong to the uniform metric space, the
printed distance bound supplies the pointwise estimate above. -/
lemma meanValueFromUniformDistance (hd : IntervalPrimitive a b d f)
    (hv : IntervalPrimitive a b v u) (hx₀ : x₀ ∈ Icc a b) (hx : x ∈ Icc a b)
    (bd : BoundedRangeIn RealDistance (fun t : ↥(Icc a b) => d t))
    (bv : BoundedRangeIn RealDistance (fun t : ↥(Icc a b) => v t))
    (bound : UniformDistance (X := ↥(Icc a b)) RealDistance
      ⟨fun t => d t, bd⟩ ⟨fun t => v t, bv⟩ ≤ δ) :
    |(f x - u x) - (f x₀ - u x₀)| ≤ δ * |x-x₀| := by
  apply exercise_3_7_2_hint hd hv hx₀ hx
  intro z hz
  exact (valueDistanceLe example_1_1_4 (X := ↥(Icc a b))
    ⟨fun t => d t, bd⟩ ⟨fun t => v t, bv⟩ ⟨z,hz⟩).trans bound

end Tao.Analysis2.Chapter03
