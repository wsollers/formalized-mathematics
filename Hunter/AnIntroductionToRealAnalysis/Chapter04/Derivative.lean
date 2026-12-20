import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Abs
import Hunter.AnIntroductionToRealAnalysis.Chapter03.Discontinuities

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter04

open Set Filter Topology Chapter02 Chapter03

variable {a b c d : ℝ} {A : Set ℝ} {f g : ℝ → ℝ}

def quotient (f : ℝ → ℝ) (c h : ℝ) := (f (c + h) - f c) / h

theorem definition_4_1 (f : ℝ → ℝ) (c d : ℝ) :
    HasDerivAt f d c ↔ Tendsto (quotient f c) (𝓝[≠] 0) (𝓝 d) := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  unfold quotient
  simp only [smul_eq_mul, div_eq_inv_mul]

abbrev DerivativeByIncrement := definition_4_1

def p043_l14 (f : ℝ → ℝ) (A : Set ℝ) :=
  {x ∈ interior A | DifferentiableAt ℝ f x}

abbrev InteriorDerivativeDomain := p043_l14

theorem p043_l15 (a b : ℝ) (f : ℝ → ℝ) :
    DifferentiableOn ℝ f (Ioo a b) ↔
      ∀ c ∈ Ioo a b, ∃ d, Tendsto (quotient f c) (𝓝[≠] 0) (𝓝 d) := by
  constructor
  · intro h c hc
    exact ⟨_, (definition_4_1 _ _ _).mp
      ((h c hc).differentiableAt (isOpen_Ioo.mem_nhds hc)).hasDerivAt⟩
  · intro h c hc
    obtain ⟨d, hd⟩ := h c hc
    exact ((definition_4_1 _ _ _).mpr hd).differentiableAt.differentiableWithinAt

abbrev OpenIntervalDifferentiability := p043_l15

theorem p043_l16 (f : ℝ → ℝ) (c d : ℝ) :
    HasDerivAt f d c ↔ Tendsto (fun x => (f x - f c) / (x - c)) (𝓝[≠] c) (𝓝 d) := by
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field]

abbrev LimitOfSecants := p043_l16

theorem p043_l26 (c h δ : ℝ) :
    (0 < |c + h - c| ∧ |c + h - c| < δ) ↔ (0 < |h| ∧ |h| < δ) := by simp

abbrev PuncturedIncrementTranslation := p043_l26

theorem p043_l30 (u : ℝ → ℝ) (c d v : ℝ) :
    Tendsto (Function.update u c v) (𝓝[≠] c) (𝓝 d) ↔ Tendsto u (𝓝[≠] c) (𝓝 d) := by
  have e : Function.update u c v =ᶠ[𝓝[≠] c] u :=
    eventually_nhdsWithin_of_forall fun _ hx => Function.update_of_ne hx _ _
  exact tendsto_congr' e

abbrev IrrelevantCenterValue := p043_l30

theorem p043_l32 (hc : c ∈ interior A) (h : EqOn f g A) :
    (HasDerivAt f d c ↔ HasDerivAt g d c) ∧
    (HasDerivWithinAt f d A c ↔ HasDerivAt f d c) ∧
    ∃ a b, c ∈ Ioo a b ∧ Ioo a b ⊆ A := by
  have ha := mem_interior_iff_mem_nhds.mp hc
  have he : f =ᶠ[𝓝 c] g := Filter.mem_of_superset ha fun _ hx => h hx
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ha
  exact ⟨he.hasDerivAt_iff, ⟨fun hf => hf.hasDerivAt ha, fun hf => hf.hasDerivWithinAt⟩,
    a, b, hab, hsub⟩

abbrev InteriorLocality := @p043_l32

theorem example_4_2 (c : ℝ) : HasDerivAt (fun x : ℝ => x ^ 2) (2 * c) c := by
  simpa using hasDerivAt_pow 2 c

abbrev DerivativeOfSquare := example_4_2

theorem p044_l20 (c h : ℝ) (hh : h ≠ 0) :
    quotient (fun x => x ^ 2) c h = 2 * c + h := by
  unfold quotient
  field_simp
  <;> ring

abbrev CancellableSquareIncrement := p044_l20

def positiveSquare (x : ℝ) := if 0 < x then x ^ 2 else 0

theorem example_4_3 (x : ℝ) :
    HasDerivAt positiveSquare (if 0 < x then 2 * x else 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [if_neg hx.not_gt]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      ((gt_mem_nhds hx : ∀ᶠ y in 𝓝 x, y < 0).mono fun y hy => if_neg hy.not_gt)
  · rw [if_neg (lt_irrefl _), definition_4_1, ← nhdsLT_sup_nhdsGT, tendsto_sup]
    constructor
    · apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with h hh
      simp [quotient, positiveSquare, not_lt.mpr (le_of_lt (show h < 0 from hh))]
    · have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      apply hi.congr'
      filter_upwards [self_mem_nhdsWithin] with h hh
      have hp : 0 < h := hh
      simp [quotient, positiveSquare, hp, sq, hp.ne']
  · rw [if_pos hx]
    exact (example_4_2 x).congr_of_eventuallyEq
      ((lt_mem_nhds hx : ∀ᶠ y in 𝓝 x, 0 < y).mono fun y hy => if_pos hy)

abbrev DerivativeOfPositiveSquare := example_4_3

theorem example_4_4 :
    (∀ x : ℝ, x ≠ 0 → HasDerivAt (fun y => 1 / y) (-1 / x ^ 2) x) ∧
    ¬ DifferentiableAt ℝ (fun x : ℝ => 1 / x) 0 ∧
    Tendsto (quotient (fun x => 1 / x) 0) (𝓝[≠] 0) atTop := by
  refine ⟨fun x hx => by simpa [neg_div, one_div] using hasDerivAt_inv hx,
    fun h => example_3_10.2.1 h.continuousAt, ?_⟩
  have h := example_2_14.1
  rw [punctured_line] at h
  exact h.congr' (Eventually.of_forall fun x => by simp [quotient, div_eq_mul_inv, sq])

abbrev ZeroExtendedReciprocal := example_4_4

theorem example_4_5 :
    (∀ x : ℝ, x ≠ 0 → HasDerivAt Real.sign 0 x) ∧
    ¬ DifferentiableAt ℝ Real.sign 0 ∧
    Tendsto (quotient Real.sign 0) (𝓝[≠] 0) atTop := by
  refine ⟨?_, fun h => example_3_9.1 h.continuousAt, ?_⟩
  · intro x hx
    rcases hx.lt_or_gt with h | h
    · apply (hasDerivAt_const x (-1 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Iio_mem_nhds h] with y hy using Real.sign_of_neg hy
    · apply (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds h] with y hy using Real.sign_of_pos hy
  · rw [← nhdsLT_sup_nhdsGT, tendsto_sup]
    constructor
    · apply (tendsto_neg_atBot_atTop.comp example_2_15.2).congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [Function.comp_def, quotient, Real.sign_of_neg (show x < 0 from hx), neg_div]
    · apply example_2_15.1.congr'
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [quotient, Real.sign_of_pos (show 0 < x from hx)]

abbrev SignDerivativeAndEscape := example_4_5

theorem example_4_6 :
    (∀ x : ℝ, x ≠ 0 → HasDerivAt (abs : ℝ → ℝ) (Real.sign x) x) ∧
    ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 ∧ quotient abs 0 = Real.sign := by
  refine ⟨?_, not_differentiableAt_abs_zero, ?_⟩
  · intro x hx
    rcases hx.lt_or_gt with h | h
    · rw [Real.sign_of_neg h]; exact hasDerivAt_abs_neg h
    · rw [Real.sign_of_pos h]; exact hasDerivAt_abs_pos h
  · funext x
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp [quotient, Real.sign_of_neg h, abs_of_neg h, h.ne]
    · simp [quotient]
    · simp [quotient, Real.sign_of_pos h, abs_of_pos h, h.ne']

abbrev AbsoluteValueCorner := example_4_6

end Hunter.AnIntroductionToRealAnalysis.Chapter04
