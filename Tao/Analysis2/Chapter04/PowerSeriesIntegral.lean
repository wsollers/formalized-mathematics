import Tao.Analysis2.Chapter04.PowerSeriesMTest
import Tao.Analysis2.Chapter03.TermwiseIntegration
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Theorem 4.1.6(e), Exercise 4.1.1(e) (PDF 80–81). Fit the closed interval
inside a smaller symmetric interval and invoke Corollary 3.6.2. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Chapter03 Set
open scoped ENNReal

variable {a y z : ℝ} {c : ℕ → ℝ}

/-- Evaluate the integral by a primitive, allowing a singleton interval. -/
lemma areaByPrimitive {f F : ℝ → ℝ} (ordered : y ≤ z) (continuous : ContinuousOn f (Icc y z))
    (slope : ∀ x ∈ Icc y z, HasDerivAt F (f x) x) : RiemannArea f y z (F z - F y) := by
  rcases ordered.eq_or_lt with rfl | proper
  · rw [sub_self]
    exact RiemannArea.singleton _ _
  exact RiemannArea.ofDerivativeOn proper continuous slope

theorem integratedPowerTerm (a : ℝ) (c : ℕ → ℝ) (n : ℕ) (hyz : y ≤ z) :
    RiemannArea (PowerTerm a c n) y z
      (c n * ((z-a)^(n+1) - (y-a)^(n+1)) / ((n+1:ℕ):ℝ)) := by
  let F (x : ℝ) := c n / ((n+1:ℕ):ℝ) * (x-a)^(n+1)
  have slope (x : ℝ) (_ : x ∈ Icc y z) : HasDerivAt F (PowerTerm a c n x) x := by
    apply HasDerivAt.congr_deriv ((((hasDerivAt_id' x).sub_const a).fun_pow (n+1)).const_mul
      (c n / ((n+1:ℕ):ℝ)))
    simp only [PowerTerm, definition_4_1_1, Nat.add_sub_cancel]
    field_simp
  have continuous : ContinuousOn (PowerTerm a c n) (Icc y z) := by
    unfold PowerTerm definition_4_1_1
    fun_prop
  have value : F z - F y = c n * ((z-a)^(n+1) - (y-a)^(n+1)) / ((n+1:ℕ):ℝ) := by
    unfold F
    ring
  rw [← value]
  exact areaByPrimitive hyz continuous slope

theorem uniformOnClosedSubinterval (hyz : y ≤ z)
    (h : Icc y z ⊆ convergenceInterval a c) :
    SeriesOnInterval y z (indexedPowers a c) (PowerSeriesSum a c) := by
  obtain ⟨r, positive, below, left, _⟩ := smallerRadius (h (left_mem_Icc.mpr hyz))
  obtain ⟨s, _, smaller, _, right⟩ := smallerRadius (h (right_mem_Icc.mpr hyz))
  have radius : ENNReal.ofReal (max r s) < Radius c := by
    rcases le_total r s with le | ge
    · rwa [max_eq_right le]
    · rwa [max_eq_left ge]
  have subset : Icc y z ⊆ Icc (a-max r s) (a+max r s) :=
    Icc_subset_Icc (by linarith [le_max_left r s]) (by linarith [le_max_right r s])
  intro ε hε
  obtain ⟨N, start, near⟩ := (theorem_4_1_6_c_uniform a (lt_max_of_lt_left positive) radius).1 ε hε
  exact ⟨N, start, fun n hn x => near n hn ⟨x.val, subset x.property⟩⟩

theorem theorem_4_1_6_e (hyz : y ≤ z) (h : Icc y z ⊆ convergenceInterval a c) :
    ∃ A, RiemannArea (PowerSeriesSum a c) y z A ∧
      NumericalSeriesSumsTo (fun n => c n * ((z-a)^(n+1) - (y-a)^(n+1)) / ((n+1:ℕ):ℝ)) A := by
  let area (i : ℕ) := c (i-1) * ((z-a)^i - (y-a)^i) / (i:ℝ)
  have term (i : ℕ) (hi : 0 < i) : ClosedIntervalArea (indexedPowers a c i) y z (area i) := by
    rw [ClosedIntervalArea, if_pos hyz]
    cases i with
    | zero => omega
    | succ n => exact integratedPowerTerm a c n hyz
  obtain ⟨A, integral, limit⟩ := corollary_3_6_2 term (uniformOnClosedSubinterval hyz h)
  rw [ClosedIntervalArea, if_pos hyz] at integral
  exact ⟨A, integral, limit⟩

abbrev IntegratePowerSeries := @theorem_4_1_6_e
abbrev exercise_4_1_1_e := @theorem_4_1_6_e
abbrev VerifyPowerSeriesIntegral := @exercise_4_1_1_e

end

end Tao.Analysis2.Chapter04
