import Zoerich.MathematicalAnalysis1.Chapter05.Rules
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace Zoerich.MathematicalAnalysis1.AppendixA
noncomputable section
open Asymptotics Filter Topology
open Chapter05 (p198_l12)

variable {f : ℝ → ℝ} {x d : ℝ}

-- (A.4) A negative velocity gives negative displacement even in positive time.
theorem p582_l42_obstruction :
    ∃ s : ℝ → ℝ, (∀ t, HasDerivAt s (-1) t) ∧
      ∀ h : ℝ, 0 < h → p198_l12 s 0 h < 0 ∧ p198_l12 s 0 h ≠ dist (s h) (s 0) := by
  refine ⟨fun t => -t, fun t => (hasDerivAt_id' t).neg, fun h hh => ?_⟩
  have neg : p198_l12 (fun t => -t) 0 h < 0 := by simpa [p198_l12] using neg_neg_of_pos hh
  exact ⟨neg, ne_of_lt (neg.trans_le dist_nonneg)⟩
abbrev NegativeDisplacementWitness := @p582_l42_obstruction

theorem p582_l42_corrected (s : ℝ → ℝ) (t h : ℝ) :
    |p198_l12 s t h| = dist (s (t+h)) (s t) ∧
    (p198_l12 s t h = dist (s (t+h)) (s t) ↔ s t ≤ s (t+h)) := by
  simp only [p198_l12, Real.dist_eq, eq_self_iff_true, true_and]
  exact eq_comm.trans (abs_eq_self.trans sub_nonneg)
abbrev SignedCoordinateIncrement := @p582_l42_corrected

theorem p583_l12 :
    HasDerivAt f d x ↔ Tendsto (fun h => p198_l12 f x h/h) (𝓝[≠] 0) (𝓝 d) := by
  simp only [hasDerivAt_iff_tendsto_slope_zero, smul_eq_mul, p198_l12, div_eq_inv_mul]
abbrev InstantaneousRateFromSteps := @p583_l12

-- (A.5) Taking the two base points independently gives different answers.
theorem p583_l22_obstruction :
    let f := fun t : ℝ => t^2
    HasDerivAt f 0 0 ∧ Tendsto (fun h => p198_l12 f 1 h/h) (𝓝[≠] 0) (𝓝 2) ∧
      ¬ Tendsto (fun h => p198_l12 f 1 h/h) (𝓝[≠] 0) (𝓝 0) := by
  intro f
  have one : HasDerivAt f 2 1 := by simpa [f] using hasDerivAt_pow 2 (1 : ℝ)
  have lim := p583_l12.mp one
  exact ⟨by simpa [f] using hasDerivAt_pow 2 (0 : ℝ), lim,
    fun h => (by norm_num : (2:ℝ) ≠ 0) (tendsto_nhds_unique lim h)⟩
abbrev TwoBasePointsDisagree := @p583_l22_obstruction

theorem p583_l22_corrected :
    HasDerivAt f d x ↔
      Tendsto (fun h => (f (x+h)-f x)/((x+h)-x)) (𝓝[≠] 0) (𝓝 d) := by
  simpa only [add_sub_cancel_left, p198_l12] using (p583_l12 (f := f) (x := x) (d := d))
abbrev QuotientAtSameBase := @p583_l22_corrected

-- (A.6), also the precise interpretation of the approximation in (A.4).
theorem p583_l31 :
    (HasDerivAt f d x ↔ (fun h => p198_l12 f x h - d*h) =o[𝓝 0] fun h => h) ∧
    (HasDerivAt f d x ↔
      Tendsto (fun h => (p198_l12 f x h - d*h)/h) (𝓝[≠] 0) (𝓝 0)) := by
  have expansion : HasDerivAt f d x ↔
      (fun h => p198_l12 f x h - d*h) =o[𝓝 0] fun h => h := by
    simp only [hasDerivAt_iff_isLittleO_nhds_zero, p198_l12, smul_eq_mul, mul_comm]
  refine ⟨expansion, fun h => ((expansion.mp h).tendsto_div_nhds_zero).mono_left
    nhdsWithin_le_nhds, fun h => p583_l12.mpr ?_⟩
  have l := h.add_const d
  rw [zero_add] at l
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
  rw [sub_div, mul_div_cancel_right₀ _ hu, sub_add_cancel]
abbrev IncrementErrorCriterion := @p583_l31

theorem calculation_a_4_1 (c x : ℝ) :
    (∀ h, p198_l12 (fun _ => c) x h = 0) ∧ HasDerivAt (fun _ => c) 0 x :=
  ⟨fun _ => sub_self c, p583_l31.1.mpr (by simp [p198_l12, isLittleO_zero])⟩
abbrev ConstantHasNoIncrement := @calculation_a_4_1

theorem calculation_a_4_2 (k x : ℝ) :
    (∀ h, p198_l12 (fun y => k*y) x h = k*h) ∧ HasDerivAt (fun y => k*y) k x := by
  have inc (h) : p198_l12 (fun y => k*y) x h = k*h := by unfold p198_l12; ring
  exact ⟨inc, p583_l31.1.mpr (by simp [inc, isLittleO_zero])⟩
abbrev ProportionalIncrement := @calculation_a_4_2

theorem calculation_a_4_4 (x : ℝ) :
    (∀ h, p198_l12 (fun y => y^2) x h = 2*x*h+h^2) ∧
    ((fun h : ℝ => h^2) =o[𝓝 0] fun h => h) ∧ HasDerivAt (fun y => y^2) (2*x) x := by
  have inc (h) : p198_l12 (fun y => y^2) x h = 2*x*h+h^2 := by unfold p198_l12; ring
  have d : HasDerivAt (fun y => y^2) (2*x) x := by
    apply p583_l31.2.mpr
    have lim : Tendsto (fun h : ℝ => h) (𝓝[≠] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [inc, add_sub_cancel_left, sq, mul_div_cancel_right₀ _ hh]
  exact ⟨inc, by simpa only [inc, add_sub_cancel_left] using p583_l31.1.mp d, d⟩
abbrev SquareErrorAndRate := @calculation_a_4_4

theorem calculation_a_4_5_corrected (x : ℝ) :
    (∀ h, p198_l12 (fun y => y^3) x h = 3*x^2*h+(3*x*h^2+h^3)) ∧
    ((fun h : ℝ => 3*x*h^2+h^3) =o[𝓝 0] fun h => h) ∧
    HasDerivAt (fun y => y^3) (3*x^2) x := by
  have inc (h) : p198_l12 (fun y => y^3) x h = 3*x^2*h+(3*x*h^2+h^3) := by
    unfold p198_l12; ring
  have d : HasDerivAt (fun y => y^3) (3*x^2) x := by
    apply p583_l31.2.mpr
    have c : Continuous (fun h : ℝ => 3*x*h+h^2) := by fun_prop
    have lim : Tendsto (fun h : ℝ => 3*x*h+h^2) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    rw [inc, eq_div_iff hh]
    ring
  exact ⟨inc, by simpa only [inc, add_sub_cancel_left] using p583_l31.1.mp d, d⟩
abbrev CubicErrorAndRate := @calculation_a_4_5_corrected

theorem calculation_a_4_5_obstruction :
    HasDerivAt (fun y : ℝ => y^3) 12 2 ∧ ¬ HasDerivAt (fun y : ℝ => y^3) (3*2) 2 := by
  have d := (calculation_a_4_5_corrected 2).2.2
  norm_num at d
  exact ⟨d, fun h => (by norm_num : (12:ℝ) ≠ 3*2) (d.unique h)⟩
abbrev CubicAtTwo := @calculation_a_4_5_obstruction

theorem calculation_a_4_6 (n : ℕ) (x : ℝ) :
    ((fun h => (x+h)^n - x^n - n*x^(n-1)*h) =o[𝓝 0] fun h => h) ∧
      HasDerivAt (fun y => y^n) (n*x^(n-1)) x :=
  ⟨p583_l31.1.mp (hasDerivAt_pow n x), hasDerivAt_pow n x⟩
abbrev NaturalPowerFirstOrderError := @calculation_a_4_6

-- The last summand of the derivative is zero before dropping the constant.
theorem calculation_a_4_7 (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range (n+1), a j*y^(n-j))
      (∑ j ∈ Finset.range n, ((n-j : ℕ) : ℝ)*a j*x^(n-j-1)) x := by
  have all : HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range (n+1), a j*y^(n-j))
      (∑ j ∈ Finset.range (n+1), a j*(((n-j : ℕ) : ℝ)*x^(n-j-1))) x :=
    HasDerivAt.fun_sum fun j _ => (calculation_a_4_6 (n-j) x).2.const_mul _
  have e : (∑ j ∈ Finset.range (n+1), a j*(((n-j : ℕ) : ℝ)*x^(n-j-1))) =
      ∑ j ∈ Finset.range n, ((n-j : ℕ) : ℝ)*a j*x^(n-j-1) := by
    rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [← e]
  exact all
abbrev DescendingPolynomialRate := @calculation_a_4_7

end
end Zoerich.MathematicalAnalysis1.AppendixA
