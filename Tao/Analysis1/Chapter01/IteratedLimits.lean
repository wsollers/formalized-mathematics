import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §1.2, Examples 1.2.7, 1.2.8, 1.2.10 (PDF 24–26). Only the inner
limits on a punctured or one-sided neighborhood enter an iterated limit. -/

namespace Tao.Analysis1.Chapter01

noncomputable section

open Filter Set
open scoped Topology

def example_1_2_7_ratio (x y : ℝ) := x ^ 2 / (x ^ 2 + y ^ 2)

abbrev SquaredCoordinateRatio := example_1_2_7_ratio

theorem example_1_2_7_along_axes (t : ℝ) (ht : t ≠ 0) :
    Tendsto (example_1_2_7_ratio t) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun x => example_1_2_7_ratio x t) (𝓝[≠] 0) (𝓝 0) := by
  have hs : Tendsto (fun x : ℝ => x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) := continuousWithinAt_id.tendsto
    simpa using h.pow 2
  have hc : Tendsto (fun _ : ℝ => t ^ 2) (𝓝[≠] 0) (𝓝 (t ^ 2)) := tendsto_const_nhds
  constructor
  · have h := hc.div (hc.add hs) (by simpa using pow_ne_zero 2 ht)
    rw [add_zero, div_self (pow_ne_zero 2 ht)] at h
    exact h
  · have h := hs.div (hs.add hc) (by simpa using pow_ne_zero 2 ht)
    rw [zero_div] at h
    exact h

abbrev CoordinateLimitsOffTheOrigin := example_1_2_7_along_axes

theorem example_1_2_7 :
    Tendsto (fun x => limUnder (𝓝[≠] 0) (example_1_2_7_ratio x)) (𝓝[≠] 0) (𝓝 1) ∧
    Tendsto (fun y => limUnder (𝓝[≠] 0) (fun x => example_1_2_7_ratio x y))
      (𝓝[≠] 0) (𝓝 0) ∧ (1 : ℝ) ≠ 0 := by
  refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_, one_ne_zero⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact (example_1_2_7_along_axes x hx).1.limUnder_eq.symm
  · filter_upwards [self_mem_nhdsWithin] with y hy
    exact (example_1_2_7_along_axes y hy).2.limUnder_eq.symm

abbrev UnequalCoordinateLimits := example_1_2_7

theorem p025_l23_counterexample :
    (-1 : ℝ) < 1 ∧ ¬ Tendsto (fun n : ℕ => (-1 : ℝ) ^ n) atTop (𝓝 0) := by
  rw [tendsto_pow_atTop_nhds_zero_iff]
  norm_num

abbrev LeftOfOneIsNotEnough := p025_l23_counterexample

theorem example_1_2_8_inner :
    (∀ᶠ x : ℝ in 𝓝[<] 1, Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 0)) ∧
    (∀ n : ℕ, Tendsto (fun x : ℝ => x ^ n) (𝓝[<] 1) (𝓝 1)) := by
  constructor
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    exact tendsto_pow_atTop_nhds_zero_of_lt_one hx.1.le hx.2
  · intro n
    have h : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) := continuousWithinAt_id.tendsto
    simpa using h.pow n

abbrev PowerLimitsNearOne := example_1_2_8_inner

theorem example_1_2_8 :
    Tendsto (fun x : ℝ => limUnder atTop (fun n : ℕ => x ^ n)) (𝓝[<] 1) (𝓝 0) ∧
    Tendsto (fun n : ℕ => limUnder (𝓝[<] 1) (fun x : ℝ => x ^ n)) atTop (𝓝 1) ∧
    (0 : ℝ) ≠ 1 := by
  refine ⟨tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr ?_, zero_ne_one⟩
  · filter_upwards [example_1_2_8_inner.1] with x hx
    exact hx.limUnder_eq.symm
  · exact fun n => (example_1_2_8_inner.2 n).limUnder_eq.symm

abbrev UnequalIteratedPowerLimits := example_1_2_8

def example_1_2_10_family (ε x : ℝ) := x ^ 3 / (ε ^ 2 + x ^ 2)

abbrev RegularizedIdentity := example_1_2_10_family

theorem example_1_2_10_derivative (ε x : ℝ) (hε : 0 < ε) :
    HasDerivAt (example_1_2_10_family ε)
      ((3 * x ^ 2 * (ε ^ 2 + x ^ 2) - 2 * x ^ 4) / (ε ^ 2 + x ^ 2) ^ 2) x := by
  unfold example_1_2_10_family
  apply ((hasDerivAt_pow 3 x).fun_div ((hasDerivAt_pow 2 x).const_add (ε ^ 2))
    (by positivity)).congr_deriv
  norm_num <;> ring

abbrev RegularizedIdentityDerivative := example_1_2_10_derivative

theorem example_1_2_10_pointwise (x : ℝ) :
    Tendsto (fun ε => example_1_2_10_family ε x) (𝓝[>] 0) (𝓝 x) ∧
    example_1_2_10_family 0 x = x := by
  by_cases hx : x = 0
  · subst x
    simp [example_1_2_10_family]
  have e : example_1_2_10_family 0 x = x := by
    unfold example_1_2_10_family
    norm_num <;> field_simp <;> ring
  refine ⟨?_, e⟩
  have h : ContinuousAt (fun ε => example_1_2_10_family ε x) 0 := by
    unfold example_1_2_10_family
    fun_prop (disch := simpa using pow_ne_zero 2 hx)
  simpa only [e] using (h.continuousWithinAt (s := Ioi 0)).tendsto

abbrev PointwiseIdentityIncludingZero := example_1_2_10_pointwise

theorem example_1_2_10 :
    (∀ ε : ℝ, 0 < ε → HasDerivAt (example_1_2_10_family ε) 0 0) ∧
    Tendsto (fun ε => deriv (example_1_2_10_family ε) 0) (𝓝[>] 0) (𝓝 0) ∧
    HasDerivAt (fun x => limUnder (𝓝[>] 0) (fun ε => example_1_2_10_family ε x)) 1 0 ∧
    (0 : ℝ) ≠ 1 := by
  have hd (ε : ℝ) (hε : 0 < ε) : HasDerivAt (example_1_2_10_family ε) 0 0 := by
    simpa using example_1_2_10_derivative ε 0 hε
  refine ⟨hd, tendsto_const_nhds.congr' ?_, ?_, zero_ne_one⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hd ε hε).deriv.symm
  · simp_rw [fun x => (example_1_2_10_pointwise x).1.limUnder_eq]
    exact hasDerivAt_id' 0

abbrev DerivativeOfLimitDiffersFromLimitOfDerivatives := example_1_2_10

end

end Tao.Analysis1.Chapter01
