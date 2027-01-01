import OSearcoid.MetricSpaces.Chapter03.Components
import OSearcoid.MetricSpaces.Chapter01.Geometry
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter03

open Set Metric Real Chapter01 Chapter02

abbrev Plane := Euclidean 2
def hyperbola : Set Plane := {p | p 0 ≠ 0 ∧ p 1 = 1 / p 0}
def sineGraph : Set Plane := {p | 0 < p 0 ∧ p 1 = sin (1 / p 0)}
def axisSegment : Set Plane := {p | p 0 = 0 ∧ p 1 ∈ Icc (-1) 1}

theorem planeGaps (p q : Plane) :
    |q 0 - p 0| ≤ dist p q ∧ |q 1 - p 1| ≤ dist p q := by
  have squared : dist p q ^ 2 = (q 0 - p 0)^2 + (q 1 - p 1)^2 := by
    rw [example_1_1_8.1, Real.sq_sqrt (by positivity)]
  constructor <;> apply abs_le_of_sq_le_sq _ dist_nonneg <;>
    nlinarith [sq_nonneg (q 0 - p 0), sq_nonneg (q 1 - p 1)]

theorem onHyperbola (p : Plane) : p ∈ hyperbola ↔ p 0 * p 1 = 1 := by
  constructor
  · rintro ⟨nonzero, value⟩
    rw [value, one_div, mul_inv_cancel₀ nonzero]
  intro product
  have nonzero : p 0 ≠ 0 := fun zero => by simp [zero] at product
  exact ⟨nonzero, (eq_div_iff nonzero).mpr ((mul_comm _ _).trans product)⟩

theorem p059_l19 {a s : ℝ} (nonzero : a ≠ 0) (positive : 0 < s) :
    (!₂[a+s, 1/a] : Plane) ∉ hyperbola ∧
    dist (!₂[a, 1/a] : Plane) !₂[a+s, 1/a] = s := by
  constructor
  · rw [onHyperbola]
    change (a+s) * (1/a) ≠ 1
    rw [← mul_div_assoc, mul_one, ne_eq, div_eq_iff nonzero]
    linarith
  rw [example_1_1_8.1]
  simp [Real.sqrt_sq_eq_abs, abs_of_pos positive]
abbrev HorizontalShiftMissesReciprocalCurve := @p059_l19

theorem p059_l26 (p : Plane) (outside : p ∉ hyperbola) :
    let radius := min 1 (|1 - p 0 * p 1| / (1 + |p 0| + |p 1|))
    0 < radius ∧ ∀ q ∈ hyperbola, radius ≤ dist p q := by
  let radius := min 1 (|1 - p 0 * p 1| / (1 + |p 0| + |p 1|))
  have offCurve : p 0 * p 1 ≠ 1 := mt (onHyperbola p).mpr outside
  have residual := abs_pos.mpr (sub_ne_zero.mpr offCurve.symm)
  have denominator : 0 < 1 + |p 0| + |p 1| := by positivity
  have cap : radius ≤ 1 := min_le_left _ _
  have estimate : radius * (1 + |p 0| + |p 1|) ≤ |1 - p 0 * p 1| :=
    (le_div_iff₀ denominator).mp (min_le_right _ _)
  refine ⟨lt_min zero_lt_one (div_pos residual denominator), fun q member => ?_⟩
  by_contra! close
  change dist p q < radius at close
  have horizontal := (planeGaps p q).1.trans_lt close
  have vertical := (planeGaps p q).2.trans_lt close
  have bound : |q 0| ≤ 1 + |p 0| := by
    have triangle := abs_add_le (q 0 - p 0) (p 0)
    rw [sub_add_cancel] at triangle
    linarith
  have decomposition : 1 - p 0 * p 1 =
      (q 1 - p 1) * q 0 + (q 0 - p 0) * p 1 := by
    linarith [(onHyperbola q).mp member]
  have impossible : |1 - p 0 * p 1| < radius * (1 + |p 0| + |p 1|) := by
    rw [decomposition, mul_add radius (1 + |p 0|)]
    apply lt_of_le_of_lt (abs_add_le _ _)
    rw [abs_mul, abs_mul]
    exact add_lt_add_of_lt_of_le
      ((mul_le_mul_of_nonneg_left bound (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_right vertical (by positivity)))
      (mul_le_mul_of_nonneg_right horizontal.le (abs_nonneg _))
  exact impossible.not_ge estimate
abbrev ExplicitReciprocalExclusionRadius := p059_l26

theorem example_3_3_4 : Boundary hyperbola = hyperbola := by
  rw [Boundary, frontier_eq_closure_inter_closure]
  apply Subset.antisymm
  · intro p both
    by_contra outside
    obtain ⟨positive, far⟩ := p059_l26 p outside
    obtain ⟨q, member, close⟩ := Metric.mem_closure_iff.mp both.1 _ positive
    exact close.not_ge (far q member)
  intro p member
  refine ⟨subset_closure member, Metric.mem_closure_iff.mpr fun ε positive => ?_⟩
  have presentation : p = !₂[p 0, 1/p 0] := by
    ext i; fin_cases i <;> simp [member.2]
  have shift := p059_l19 member.1 (half_pos positive)
  exact ⟨_, shift.1, by
    calc
      _ = dist (!₂[p 0, 1/p 0] : Plane) !₂[p 0 + ε/2, 1/p 0] :=
        congrArg (fun q : Plane => dist q !₂[p 0 + ε/2, 1/p 0]) presentation
      _ = ε/2 := shift.2
      _ < ε := half_lt_self positive⟩
abbrev ReciprocalCurveEqualsBoundary := example_3_3_4

theorem p297_l21 {y s : ℝ} (height : y ∈ Icc (-1:ℝ) 1) (positive : 0 < s) :
    ∃ n : ℕ, 0 < n ∧ (1 - s * arcsin y)/(2*π*s) < n ∧
      let x := 1/(arcsin y + n*(2*π))
      0 < x ∧ x < s ∧ sin (1/x) = y := by
  obtain ⟨n, large⟩ := exists_nat_gt ((1 - s * arcsin y)/(2*π*s))
  have larger := large.trans (lt_add_one (n : ℝ))
  refine ⟨n+1, by omega, by simpa using larger, ?_⟩
  have product : 1 < s * (arcsin y + (↑(n+1 : ℕ) : ℝ) * (2*π)) := by
    push_cast
    linarith [(div_lt_iff₀ (by positivity : 0 < 2*π*s)).mp larger]
  have angle : 0 < arcsin y + (↑(n+1 : ℕ) : ℝ) * (2*π) :=
    pos_of_mul_pos_right (zero_lt_one.trans product) positive.le
  exact ⟨one_div_pos.mpr angle, (div_lt_iff₀ angle).mpr product,
    by simp only [one_div, inv_inv, sin_add_nat_mul_two_pi, sin_arcsin height.1 height.2]⟩
abbrev RecurringSineHeightNearZero := @p297_l21

theorem p060_l17 {s : ℝ} (positive : 0 < s) :
    ∃ x ∈ Ioo (0:ℝ) s, ∃ y ∈ Ioo (0:ℝ) x, sin (1/x) = 1 ∧ sin (1/y) = -1 := by
  obtain ⟨n, _, _, first, small, high⟩ := p297_l21 (y := 1) (by norm_num) positive
  obtain ⟨m, _, _, second, smaller, low⟩ := p297_l21 (y := -1) (by norm_num) first
  exact ⟨_, ⟨first, small⟩, _, ⟨second, smaller⟩, high, low⟩
abbrev OppositeExtremaArbitrarilyNearZero := @p060_l17

theorem p297_l36 (α β : ℝ) : |sin α - sin β| ≤ |α - β| :=
  abs_sin_sub_sin_le α β
abbrev SineContractsDistances := p297_l36

def exclusion (b c : ℝ) := min (b/2) (|sin (1/b)-c| * b^2 / (b^2+2))

theorem p297_l34 {b c x : ℝ} (positive : 0 < b) (miss : c ≠ sin (1/b))
    (inDomain : 0 < x) (near : |x-b| < exclusion b c) :
    b/2 < x ∧ |1/x-1/b| ≤ 2 * exclusion b c / b^2 ∧
      exclusion b c ≤ |sin (1/x)-c| := by
  let r := exclusion b c
  have small : |x-b| < b/2 := near.trans_le (min_le_left _ _)
  have lower : b/2 < x := by linarith [(abs_lt.mp small).1]
  have nonnegative : 0 ≤ r := (abs_nonneg _).trans near.le
  have inverseBound : |1/x-1/b| ≤ 2*r/b^2 := by
    rw [show 1/x-1/b = -(x-b)/(x*b) by field_simp <;> ring, abs_div, abs_neg,
      abs_of_pos (mul_pos inDomain positive), div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ r * b^2 := mul_le_mul_of_nonneg_right near.le (sq_nonneg _)
      _ ≤ r * (2 * (x*b)) := mul_le_mul_of_nonneg_left
        (by nlinarith [mul_lt_mul_of_pos_right lower positive]) nonnegative
      _ = 2 * r * (x*b) := by ring
  have separation : r + 2*r/b^2 ≤ |sin (1/b)-c| := by
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    have upper : r * (b^2+2) ≤ |sin (1/b)-c| * b^2 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith
  have sineBound := (p297_l36 (1/x) (1/b)).trans inverseBound
  rw [abs_sub_comm] at sineBound
  exact ⟨lower, inverseBound, by linarith [abs_sub_le (sin (1/b)) (sin (1/x)) c]⟩
abbrev SineGraphVerticalGap := @p297_l34

theorem p297_l28 (p : Plane) (positive : 0 < p 0) (miss : p 1 ≠ sin (1/p 0)) :
    0 < exclusion (p 0) (p 1) ∧ ∀ q ∈ sineGraph, exclusion (p 0) (p 1) ≤ dist p q := by
  have gap := abs_pos.mpr (sub_ne_zero.mpr miss.symm)
  refine ⟨by unfold exclusion; positivity, fun q member => ?_⟩
  by_contra! close
  have vertical := (p297_l34 positive miss member.1 ((planeGaps p q).1.trans_lt close)).2.2
  rw [← member.2] at vertical
  exact close.not_ge (vertical.trans (planeGaps p q).2)
abbrev SineGraphPositiveAbscissaRadius := p297_l28

theorem example_3_3_5_graph : sineGraph ⊆ Boundary sineGraph := by
  intro p member
  rw [Boundary, frontier_eq_closure_inter_closure]
  refine ⟨subset_closure member, Metric.mem_closure_iff.mpr fun ε positive => ?_⟩
  refine ⟨!₂[p 0, p 1 + ε/2], fun hit => ?_, ?_⟩
  · have value : p 1 + ε/2 = sin (1/p 0) := hit.2
    linarith [member.2]
  rw [example_1_1_8.1]
  simpa [Real.sqrt_sq_eq_abs, abs_of_pos positive, abs_of_pos (half_pos positive)] using
    half_lt_self positive
abbrev SineGraphPointsOnBoundary := example_3_3_5_graph

theorem example_3_3_5_axis : axisSegment ⊆ Boundary sineGraph \ sineGraph := by
  intro p member
  have outside : p ∉ sineGraph := fun hit => hit.1.ne' member.1
  refine ⟨?_, outside⟩
  rw [Boundary, frontier_eq_closure_inter_closure]
  refine ⟨Metric.mem_closure_iff.mpr ?_, subset_closure outside⟩
  intro ε positive
  obtain ⟨n, _, _, inDomain, small, value⟩ := p297_l21 member.2 positive
  let x := 1 / (arcsin (p 1) + n*(2*π))
  refine ⟨!₂[x, p 1], ⟨inDomain, value.symm⟩, ?_⟩
  rw [example_1_1_8.1]
  simpa [member.1, Real.sqrt_sq_eq_abs, abs_of_pos (show 0 < x from inDomain)] using
    (show x < ε from small)
abbrev VerticalLimitSegmentOutsideGraph := example_3_3_5_axis

-- The graph is over the positive reals only because of Errata OSearcoid-006.
theorem exercise_3_4 : Boundary sineGraph = sineGraph ∪ axisSegment := by
  refine Subset.antisymm ?_ (union_subset example_3_3_5_graph
    (fun _ member => (example_3_3_5_axis member).1))
  intro p edge
  have limit := frontier_subset_closure edge
  have domain : 0 ≤ p 0 ∧ p 1 ∈ Icc (-1:ℝ) 1 := by
    have enclosed : sineGraph ⊆ {q : Plane | 0 ≤ q 0} ∩ (fun q : Plane => q 1) ⁻¹' Icc (-1) 1 :=
      fun q member => ⟨member.1.le, by change q 1 ∈ Icc _ _; rw [member.2]; exact sin_mem_Icc _⟩
    exact closure_minimal enclosed ((isClosed_le continuous_const (by fun_prop)).inter
      (isClosed_Icc.preimage (by fun_prop))) limit
  rcases domain.1.eq_or_lt with zero | positive
  · exact Or.inr ⟨zero.symm, domain.2⟩
  left
  refine ⟨positive, ?_⟩
  by_contra miss
  obtain ⟨radius, far⟩ := p297_l28 p positive miss
  obtain ⟨q, member, close⟩ := Metric.mem_closure_iff.mp limit _ radius
  exact close.not_ge (far q member)
abbrev OscillatingGraphBoundary := exercise_3_4

theorem p069_l30_counterexample :
    sineGraph ⊂ {p : Plane | p 0 ≠ 0 ∧ p 1 = sin (1/p 0)} := by
  refine ⟨fun _ member => ⟨member.1.ne', member.2⟩, fun reverse => ?_⟩
  have negative := reverse (show (!₂[-1, sin (1 / (-1))] : Plane) ∈
    {p : Plane | p 0 ≠ 0 ∧ p 1 = sin (1/p 0)} from ⟨by norm_num, rfl⟩)
  have impossible : (0 : ℝ) < -1 := negative.1
  norm_num at impossible
abbrev PositiveSineGraphOmitsNegativeBranch := p069_l30_counterexample

theorem example_3_3_5_relative :
    let domain := {p : Plane | 0 < p 0}
    Boundary (Subtype.val ⁻¹' sineGraph : Set domain) ⊆ Subtype.val ⁻¹' sineGraph := by
  intro domain p edge
  have projected := continuous_subtype_val.frontier_preimage_subset sineGraph edge
  change p.val ∈ Boundary sineGraph at projected
  rw [exercise_3_4] at projected
  exact Or.resolve_right projected fun axis => (show 0 < p.val 0 from p.property).ne' axis.1
abbrev PositiveHalfPlaneContainsAllRelativeLimits := example_3_3_5_relative

theorem p060_l19 {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y}
    (continuous : Continuous f) :
    Boundary {p : X × Y | p.2 = f p.1} ⊆ {p : X × Y | p.2 = f p.1} :=
  (isClosed_eq continuous_snd (continuous.comp continuous_fst)).frontier_subset
abbrev ContinuousGraphContainsRelativeBoundary := @p060_l19

end OSearcoid.MetricSpaces.Chapter03
