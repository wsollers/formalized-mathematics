import Lebl.BasicAnalysis1.Chapter03.Continuity
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.TangentCone.DimOne
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter04
open Set Filter Real Chapter03
open scoped Topology

variable {I J : Set ℝ} {f g : ℝ → ℝ} {c d e a b : ℝ}

abbrev p155_l25 (f : ℝ → ℝ) (c x : ℝ) := slope f c x
abbrev DifferenceQuotient := p155_l25

theorem definition_4_1_1 : HasDerivWithinAt f d I c ↔
    Limit I (fun x => (f x - f c) / (x - c)) c d := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  simp only [Limit, punct, funext (slope_def_field f c)]
abbrev RelativeDerivativeCriterion := @definition_4_1_1

abbrev p155_l19 (f : ℝ → ℝ) (I : Set ℝ) := DifferentiableOn ℝ f I
abbrev DifferentiableThroughout := p155_l19

theorem p155_l20 (h : DifferentiableOn ℝ f I) (hc : c ∈ I) (u : Cluster I c) :
    ∃! d, HasDerivWithinAt f d I c :=
  ⟨derivWithin f I c, (h c hc).hasDerivWithinAt,
    fun _ hd => (hd.derivWithin u.uniqueDiffWithinAt).symm⟩
abbrev UniqueRelativeSlope := @p155_l20

theorem p155_l28 (h : HasDerivWithinAt f d I c) (z : ℝ) :
    (∀ x ≠ c, f c + slope f c x * (x-c) = f x) ∧
    Limit I (fun x => f c + slope f c x * (z-c)) c (f c + d * (z-c)) := by
  refine ⟨fun x hx => ?_, tendsto_const_nhds.add
    ((hasDerivWithinAt_iff_tendsto_slope.mp h).mul tendsto_const_nhds)⟩
  rw [slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
  ring
abbrev SecantLinesApproachTangent := @p155_l28

theorem p155_l39 (hab : a < b) :
    (HasDerivWithinAt f d (Icc a b) a ↔ HasDerivWithinAt f d (Ici a) a) ∧
    (HasDerivWithinAt f d (Icc a b) b ↔ HasDerivWithinAt f d (Iic b) b) := by
  constructor
  · refine ⟨fun h => h.mono_of_mem_nhdsWithin ?_, fun h => h.mono Icc_subset_Ici_self⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hab)]
      with x hx hxb using ⟨hx, le_of_lt hxb⟩
  · refine ⟨fun h => h.mono_of_mem_nhdsWithin ?_, fun h => h.mono Icc_subset_Iic_self⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hab)]
      with x hx hxa using ⟨le_of_lt hxa, hx⟩
abbrev EndpointDerivativesAreOneSided := @p155_l39

theorem example_4_1_2 (c : ℝ) : (∀ x ≠ c, (x^2-c^2)/(x-c) = x+c) ∧
    HasDerivAt (fun x : ℝ => x^2) (2*c) c := by
  refine ⟨fun x hx => (div_eq_iff (sub_ne_zero.mpr hx)).mpr (by ring), ?_⟩
  simpa using! (hasDerivAt_id' c).pow 2
abbrev SquareAndItsSecants := example_4_1_2

theorem example_4_1_3 (a b c : ℝ) : (∀ x ≠ c, ((a*x+b)-(a*c+b))/(x-c) = a) ∧
    HasDerivAt (fun x => a*x+b) a c := by
  refine ⟨fun x hx => (div_eq_iff (sub_ne_zero.mpr hx)).mpr (by ring), ?_⟩
  simpa using ((hasDerivAt_id' c).const_mul a).add_const b
abbrev AffineAndItsSecants := example_4_1_3

theorem example_4_1_4 (hc : 0 < c) :
    (∀ x > 0, x ≠ c → (√x-√c)/(x-c) = 1/(√x+√c)) ∧
    HasDerivAt Real.sqrt (1/(2*√c)) c := by
  refine ⟨fun x hx hn => ?_, hasDerivAt_sqrt hc.ne'⟩
  rw [div_eq_div_iff (sub_ne_zero.mpr hn) (by positivity)]
  nlinarith [sq_sqrt hx.le, sq_sqrt hc.le]
abbrev RootAndItsSecants := @example_4_1_4

theorem example_4_1_5 : (∀ x > (0:ℝ), slope abs 0 x = 1) ∧
    (∀ x < (0:ℝ), slope abs 0 x = -1) ∧ ¬ DifferentiableAt ℝ abs (0:ℝ) := by
  refine ⟨fun x h => ?_, fun x h => ?_, not_differentiableAt_abs_zero⟩
  · simp [slope_def_field, abs_of_pos h, h.ne']
  · simp [slope_def_field, abs_of_neg h, neg_div, h.ne]
abbrev CornerAtZero := example_4_1_5

theorem proposition_4_1_6 (h : DifferentiableWithinAt ℝ f I c) :
    ContinuousWithinAt f I c := h.continuousWithinAt
abbrev DerivativeForcesContinuity := @proposition_4_1_6

theorem p157_l48 (f g : ℝ → ℝ) (a c x : ℝ) :
    slope (fun y => a*f y + g y) c x = a * slope f c x + slope g c x := by
  simp only [slope_def_field, div_eq_mul_inv]
  ring
abbrev LinearSecants := p157_l48

theorem proposition_4_1_7 (hf : HasDerivWithinAt f d I c)
    (hg : HasDerivWithinAt g e I c) (a : ℝ) :
    HasDerivWithinAt (fun x => a*f x) (a*d) I c ∧
    HasDerivWithinAt (fun x => f x+g x) (d+e) I c :=
  ⟨hf.const_mul a, hf.add hg⟩
abbrev ScaleAndAddDerivatives := @proposition_4_1_7

theorem p158_l33 : deriv (fun x : ℝ => x*x) 0 ≠ deriv id (0:ℝ) * deriv id (0:ℝ) := by
  rw [((hasDerivAt_id' (0:ℝ)).fun_mul (hasDerivAt_id' _)).deriv]
  simp
abbrev DerivativeNotMultiplicative := p158_l33

theorem p158_l41 (f g : ℝ → ℝ) (c x : ℝ) :
    f x*g x - f c*g c = f x*(g x-g c) + (f x-f c)*g c := by ring
abbrev TwoRectangleIncrement := p158_l41

theorem proposition_4_1_8 (hf : HasDerivWithinAt f d I c)
    (hg : HasDerivWithinAt g e I c) :
    HasDerivWithinAt (fun x => f x*g x) (f c*e+d*g c) I c := by
  have h : Limit I f c (f c) := punctContinuous.mp hf.continuousWithinAt
  rw [definition_4_1_1] at hf hg ⊢
  refine ((h.mul hg).add (hf.mul tendsto_const_nhds)).congr' (Eventually.of_forall fun x => ?_)
  dsimp
  rw [p158_l41]
  simp only [div_eq_mul_inv]
  ring
abbrev ProductByRectangles := @proposition_4_1_8

theorem proposition_4_1_9 (hc : c ∈ I) (hf : HasDerivWithinAt f d I c)
    (hg : HasDerivWithinAt g e I c) (hn : ∀ x ∈ I, g x ≠ 0) :
    HasDerivWithinAt (fun x => f x/g x) ((d*g c - f c*e)/(g c)^2) I c :=
  hf.fun_div hg (hn c hc)
abbrev RelativeQuotientRule := @proposition_4_1_9

def filledSlope (f : ℝ → ℝ) (c d x : ℝ) := if x = c then d else slope f c x

theorem p159_l23 (h : HasDerivWithinAt f d I c) :
    ContinuousWithinAt (filledSlope f c d) I c ∧
    ∀ x, f x - f c = filledSlope f c d x * (x-c) := by
  constructor
  · apply punctContinuous.mpr
    rw [show filledSlope f c d c = d by simp [filledSlope]]
    refine (hasDerivWithinAt_iff_tendsto_slope.mp h).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (if_neg (show x ≠ c from hx.2)).symm
  · intro x
    by_cases he : x = c
    · simp [he]
    simp [filledSlope, he, slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr he)]
abbrev ContinuousFilledSecant := @p159_l23

theorem p159_l41 (hg : HasDerivWithinAt g e I c) (hf : HasDerivWithinAt f d J (g c))
    (x : ℝ) (hn : x ≠ c) :
    slope (f ∘ g) c x = filledSlope f (g c) d (g x) * filledSlope g c e x := by
  rw [slope_def_field, Function.comp_apply, Function.comp_apply, (p159_l23 hf).2,
    (p159_l23 hg).2, ← mul_assoc, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hn)]
abbrev ChainSecantFactorization := @p159_l41

theorem proposition_4_1_10 (m : MapsTo g I J) (hg : HasDerivWithinAt g e I c)
    (hf : HasDerivWithinAt f d J (g c)) :
    HasDerivWithinAt (f ∘ g) (d*e) I c := hf.comp c hg m
abbrev RelativeChainRule := @proposition_4_1_10

theorem p156_l37 (h : HasDerivWithinAt f d I c) :
    Limit I (fun x => |d - slope f c x|) c 0 ∧
    ∀ x, |f c + d*(x-c) - f x| = |d - slope f c x| * |x-c| := by
  constructor
  · simpa using ((tendsto_const_nhds (x := d)).sub
      (hasDerivWithinAt_iff_tendsto_slope.mp h)).abs
  · intro x
    rw [← abs_mul, sub_mul]
    by_cases hx : x = c
    · simp [hx]
    rw [slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]
    congr 1
    ring
abbrev AffineRelativeError := @p156_l37

theorem exercise_4_1_14 (h : HasDerivWithinAt f d I c) :
    ∃ a b : ℝ, (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ I, |x-c| < δ → |a + b*(x-c) - f x| ≤ ε*|x-c|) ∧
      ∃ g, Limit I g c 0 ∧ ∀ x ∈ I, |a + b*(x-c) - f x| = g x * |x-c| := by
  obtain ⟨t, eq⟩ := p156_l37 h
  refine ⟨f c, d, fun ε he => ?_, _, t, fun x _ => eq x⟩
  obtain ⟨δ, hδ, hlt⟩ := Metric.tendsto_nhdsWithin_nhds.mp t ε he
  refine ⟨δ, hδ, fun x hx hxδ => ?_⟩
  by_cases hxc : x = c
  · simp [hxc]
  rw [eq]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  simpa [Real.dist_eq] using (hlt (show x ∈ I \ {c} from ⟨hx,hxc⟩)
    (by simpa [Real.dist_eq] using hxδ)).le
abbrev LinearApproximationWithError := @exercise_4_1_14

end Lebl.BasicAnalysis1.Chapter04
