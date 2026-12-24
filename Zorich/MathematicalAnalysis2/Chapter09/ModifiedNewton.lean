import Zorich.MathematicalAnalysis2.Chapter09.Contractions
import Zorich.MathematicalAnalysis1.Chapter05.Mean

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology Function
open Zorich.MathematicalAnalysis1

variable {f : ℝ → ℝ} {a b x₀ q : ℝ}

-- PDF 56:8–23. Use the derivative at the starting point throughout.
def p056_l19 (f : ℝ → ℝ) (x₀ x : ℝ) := x - (deriv f x₀)⁻¹ * f x

theorem p056_l08 (f : ℝ → ℝ) (x₀ : ℝ) (n : ℕ) :
    let u := fun k : ℕ => (p056_l19 f x₀)^[k] x₀
    u (n+1) = u n - (deriv f x₀)⁻¹ * f (u n) :=
  iterate_succ_apply' (p056_l19 f x₀) n x₀

-- PDF 56:24–27. With f the identity, A is constant but the displayed
-- multiplier is one at every intermediate point.
theorem p056_l24_obstruction :
    let g := fun t : ℝ => t
    ¬ ∃ ξ ∈ Ioo (0 : ℝ) 1, |p056_l19 g 0 1 - p056_l19 g 0 0| =
      |(deriv g 0)⁻¹ * deriv g ξ| * |1-0| := by
  intro g
  rintro ⟨ξ, _, same⟩
  have derivative (t : ℝ) : deriv g t = 1 := (hasDerivAt_id' t).deriv
  unfold p056_l19 at same
  rw [derivative 0, derivative ξ] at same
  norm_num [g] at same

-- Keep the increment of x as well as the increment of f.
theorem p056_l24_corrected (x₀ : ℝ) {x y : ℝ} (order : x < y)
    (continuous : ContinuousOn f (Icc x y)) (differentiable : DifferentiableOn ℝ f (Ioo x y)) :
    ∃ ξ ∈ Ioo x y, |p056_l19 f x₀ y - p056_l19 f x₀ x| =
      |1 - (deriv f x₀)⁻¹ * deriv f ξ| * |y-x| := by
  obtain ⟨ξ, inside, increment⟩ := Chapter05.theorem_5_3_1 order continuous differentiable
  refine ⟨ξ, inside, ?_⟩
  rw [← abs_mul]
  congr 1
  unfold p056_l19
  linear_combination -(deriv f x₀)⁻¹ * increment

-- PDF 56:28–35. If the interval contains the starting point,
-- the printed bound is impossible there.
theorem p056_l32_incompatible (start : x₀ ∈ Icc a b) (nonzero : deriv f x₀ ≠ 0)
    (less : q < 1) : ¬ ∀ x ∈ Icc a b, |(deriv f x₀)⁻¹ * deriv f x| ≤ q := by
  intro bound
  have impossible := bound x₀ start
  rw [inv_mul_cancel₀ nonzero, abs_one] at impossible
  exact less.not_ge impossible

-- If the interval is elsewhere, (9.28) and the printed (9.29) can
-- both hold while A is the identity on that interval.
theorem p056_l32_obstruction :
    ∃ g : ℝ → ℝ, deriv g 0 = 1 ∧ (∀ x ∈ Icc (3 : ℝ) 4, DifferentiableAt ℝ g x) ∧
      MapsTo (p056_l19 g 0) (Icc 3 4) (Icc 3 4) ∧
      (∀ x ∈ Icc (3 : ℝ) 4, |(deriv g 0)⁻¹ * deriv g x| ≤ 1/2) ∧
      (∀ x ∈ Icc (3 : ℝ) 4, p056_l19 g 0 x = x) ∧
      ¬ ∃ q < (1 : ℝ), ∀ x ∈ Icc (3 : ℝ) 4, ∀ y ∈ Icc (3 : ℝ) 4,
        |p056_l19 g 0 x - p056_l19 g 0 y| ≤ q * |x-y| := by
  let g := fun x : ℝ => if x < 2 then x else 0
  have initial : deriv g 0 = 1 := by
    apply HasDerivAt.deriv ((hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq _)
    filter_upwards [gt_mem_nhds (show (0 : ℝ) < 2 by norm_num)] with x hx using if_pos hx
  have rate (x) (hx : x ∈ Icc (3 : ℝ) 4) : HasDerivAt g 0 x := by
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show 2 < x by linarith [hx.1])] with t ht
    exact if_neg (not_lt.mpr ht.le)
  have fixed (x) (hx : x ∈ Icc (3 : ℝ) 4) : p056_l19 g 0 x = x := by
    have zero : g x = 0 := if_neg (by linarith [hx.1])
    simp [p056_l19, zero]
  refine ⟨g, initial, fun x hx => (rate x hx).differentiableAt,
    fun x hx => by rwa [fixed x hx], ?_, fixed, ?_⟩
  · intro x hx
    rw [(rate x hx).deriv]
    norm_num
  rintro ⟨q, less, contracts⟩
  have impossible := contracts 3 (by norm_num) 4 (by norm_num)
  rw [fixed 3 (by norm_num), fixed 4 (by norm_num)] at impossible
  norm_num at impossible
  linarith

-- PDF 56:28–35. The corrected derivative bound controls the distance
-- of the two outputs, in either order of the inputs.
theorem p056_l32_corrected (differentiable : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (bound : ∀ x ∈ Icc a b, |1 - (deriv f x₀)⁻¹ * deriv f x| ≤ q)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |p056_l19 f x₀ x - p056_l19 f x₀ y| ≤ q * |x-y| := by
  have ordered {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (less : s < t) :
      |p056_l19 f x₀ t - p056_l19 f x₀ s| ≤ q * |t-s| := by
    have sub := Icc_subset_Icc hs.1 ht.2
    obtain ⟨ξ, between, difference⟩ := p056_l24_corrected (f := f) x₀ less
      (fun z hz => (differentiable z (sub hz)).continuousAt.continuousWithinAt)
      (fun z hz => (differentiable z (sub (mem_Icc_of_Ioo hz))).differentiableWithinAt)
    rw [difference]
    exact mul_le_mul_of_nonneg_right (bound ξ (sub (mem_Icc_of_Ioo between))) (abs_nonneg _)
  rcases lt_trichotomy x y with less | rfl | greater
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact ordered hx hy less
  · simp
  exact ordered hy hx greater

-- PDF 56:36–37. A fixed point solves the original equation.
theorem p056_l36 (nonzero : deriv f x₀ ≠ 0) (x : ℝ) :
    definition_9_7_1 (p056_l19 f x₀) x ↔ f x = 0 := by
  simp [definition_9_7_1, p056_l19, nonzero]

-- PDF 56:34–41. Use (9.28) to make the interval the actual space
-- of iteration and take the unique fixed point there.
theorem p056_l38 (start : x₀ ∈ Icc a b) (nonzero : deriv f x₀ ≠ 0)
    (differentiable : ∀ x ∈ Icc a b, DifferentiableAt ℝ f x)
    (invariant : MapsTo (p056_l19 f x₀) (Icc a b) (Icc a b)) (less : q < 1)
    (bound : ∀ x ∈ Icc a b, |1 - (deriv f x₀)⁻¹ * deriv f x| ≤ q) :
    ∃ r ∈ Icc a b, f r = 0 ∧ (∀ y ∈ Icc a b, f y = 0 → y = r) ∧
      Tendsto (fun n => (p056_l19 f x₀)^[n] x₀) atTop (𝓝 r) := by
  let A : Icc a b → Icc a b := fun x => ⟨_, invariant x.property⟩
  let initial : Icc a b := ⟨x₀, start⟩
  letI : Nonempty (Icc a b) := ⟨initial⟩
  have nonnegative := (abs_nonneg _).trans (bound _ start)
  have contracts : p051_l26 A ((1+q)/2) := by
    refine ⟨by linarith, by linarith, fun x y => ?_⟩
    change dist (p056_l19 f x₀ x.val) (p056_l19 f x₀ y.val) ≤
      (1+q)/2 * dist x.val y.val
    rw [Real.dist_eq, Real.dist_eq]
    exact (p056_l32_corrected differentiable bound x.property y.property).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  obtain ⟨r, fixed, unique, limits⟩ := theorem_9_7_corrected contracts
  have solves : f r.val = 0 := (p056_l36 nonzero r.val).mp
    (congrArg Subtype.val (show A r = r from fixed))
  refine ⟨r.val, r.property, solves, ?_, ?_⟩
  · intro y hy zero
    have another : definition_9_7_1 A ⟨y, hy⟩ := Subtype.ext ((p056_l36 nonzero y).mpr zero)
    exact congrArg Subtype.val (unique _ another)
  have iterate (n : ℕ) : (A^[n] initial).val = (p056_l19 f x₀)^[n] x₀ := by
    induction n with
    | zero => rfl
    | succ n previous =>
      rw [iterate_succ_apply', iterate_succ_apply']
      exact congrArg (p056_l19 f x₀) previous
  have converges : Tendsto (fun n => (A^[n] initial).val) atTop (𝓝 r.val) :=
    (continuous_subtype_val.tendsto r).comp (limits initial).1
  simpa only [iterate] using converges

abbrev ModifiedNewtonRecursion := p056_l08
abbrev ModifiedNewtonStep := p056_l19
abbrev IdentityRefutesPrintedIncrement := p056_l24_obstruction
abbrev ModifiedNewtonIncrement := @p056_l24_corrected
abbrev PrintedDerivativeBoundExcludesStart := @p056_l32_incompatible
abbrev PrintedDerivativeBoundAllowsIdentity := p056_l32_obstruction
abbrev ModifiedNewtonContractionEstimate := @p056_l32_corrected
abbrev ModifiedNewtonFixedPointIsZero := @p056_l36
abbrev ModifiedNewtonConvergence := @p056_l38

end
end Zorich.MathematicalAnalysis2.Chapter09
