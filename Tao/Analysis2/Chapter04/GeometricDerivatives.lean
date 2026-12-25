import Tao.Analysis2.Chapter04.PolynomialAnalyticity
import Tao.Analysis2.Chapter04.ScaledGeometric
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Exercise 4.2.7 (PDF 85). Differentiate the geometric expansion m times.
The series starting at n=m is indexed by the nonnegative offset i=n−m. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology

variable {r x : ℝ}

theorem geometricDerivative (m : ℕ) (hx : x ∈ centered 0 r) :
    DerivativeOn (centered 0 r) (geometricQuotient r) m x =
      m.factorial * (r / (r-x)^(m+1)) := by
  induction m generalizing x with
  | zero =>
    change geometricQuotient r x = _
    simp [geometricQuotient]
  | succ m ih =>
    have hne : r-x ≠ 0 := by linarith [hx.2]
    have hd : HasDerivAt (fun y => (m.factorial:ℝ) * (r / (r-y)^(m+1)))
        (((m+1).factorial:ℝ) * (r / (r-x)^(m+1+1))) x := by
      apply HasDerivAt.congr_deriv (((hasDerivAt_const x r).fun_div
        (((hasDerivAt_id' x).const_sub r).fun_pow (m+1))
        (pow_ne_zero _ hne)).const_mul _)
      simp only [Nat.factorial_succ,Nat.add_sub_cancel,Nat.cast_mul]
      rw [pow_succ _ (m+1),pow_succ _ m]
      field_simp
      ring
    rw [(p082_l34 _ _ m).2.2.1,derivWithin_of_mem_nhds (Ioo_mem_nhds hx.1 hx.2)]
    apply HasDerivAt.deriv
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact ih hy

def binomialSeries (r x : ℝ) (m i : ℕ) :=
  translated 0 x (i+m) m * r⁻¹^(i+m)

theorem exercise_4_2_7 (hr : 0 < r) (hx : x ∈ Ioo (-r) r) (m : ℕ) :
    NumericalSeriesSumsTo (binomialSeries r x m) (r/(r-x)^(m+1)) ∧
      Chapter03.AbsolutelyConvergentNumericalSeries (binomialSeries r x m) := by
  have hx' : x ∈ centered 0 r := by simpa [centered] using hx
  have differentiated := (proposition_4_2_6 (exercise_4_2_7_geometric hr) m).2.2
  have scaled := differentiated.scale (m.factorial : ℝ)⁻¹
  have he : terms 0 (fun i => (m.factorial:ℝ)⁻¹ *
      derivedCoefficient (fun n => r⁻¹^n) m i) x = binomialSeries r x m := by
    funext i
    simp only [terms,PowerTerm,definition_4_1_1,derivedCoefficient,binomialSeries,
      translated,Nat.add_sub_cancel,sub_zero]
    ring
  have sum := scaled.2.2.2 x hx'
  have absolute := theorem_4_1_6_b (scaled.inside hx')
  have nonzero : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  rw [he] at sum absolute
  dsimp only at sum
  rw [geometricDerivative m hx', inv_mul_cancel_left₀ nonzero] at sum
  exact ⟨sum, absolute⟩

abbrev GeometricDerivativeSeries := @exercise_4_2_7

end

end Tao.Analysis2.Chapter04
