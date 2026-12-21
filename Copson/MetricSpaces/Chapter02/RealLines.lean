import Copson.MetricSpaces.Chapter02.MetricLaws
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Data.EReal.Basic
import Mathlib.Order.Interval.Set.IsoIoo

noncomputable section
open Set Real
namespace Copson.MetricSpaces.Chapter02

open Classical in
def p028_l25 {X : Type*} (x y : X) : ℝ := if x = y then 0 else 1
abbrev DiscreteDistance {X : Type*} (x y : X) := p028_l25 x y

theorem p028_l26 (X : Type*) : IsMetric (DiscreteDistance : X → X → ℝ) := by
  classical
  constructor
  · intro x y
    by_cases same : x = y <;> simp [DiscreteDistance, p028_l25, same]
  · intro x y z
    unfold DiscreteDistance p028_l25
    by_cases same : x = y
    · subst y
      simp
    · rw [if_neg same]
      split_ifs <;> norm_num
abbrev DiscreteMetricLaws := p028_l26

theorem p028_l29 (X : Type*) : IsBoundedMetric (DiscreteDistance : X → X → ℝ) := by
  refine ⟨1, one_pos, fun x y => ?_⟩
  unfold DiscreteDistance p028_l25
  split <;> norm_num
abbrev DiscreteMetricBounded := p028_l29

theorem p028_l31 : IsMetric (fun x y : ℝ => |x - y|) := by
  have formula : (dist : ℝ → ℝ → ℝ) = fun x y => |x - y| := by
    funext x y
    rw [Real.dist_eq]
  rw [← formula]
  exact p025_l13
abbrev AbsoluteDifferenceMetric := p028_l31

theorem p028_l32 : ¬ IsBoundedMetric (fun x y : ℝ => |x - y|) := by
  apply (p026_l23 _).mpr
  intro bound
  exact ⟨bound + 1, 0, lt_of_lt_of_le (by linarith : bound < bound + 1 - 0) (le_abs_self _)⟩
abbrev RealLineUnbounded := p028_l32

abbrev p028_l34 := EReal
abbrev ExtendedRealLine := p028_l34

theorem p029_l02 (x : ℝ) : (⊥ : EReal) < x ∧ (x : EReal) < ⊤ := by simp
abbrev RealBetweenIdealPoints := p029_l02

def withEndpoints (radius : ℝ) (coordinate : ℝ → ℝ) (point : EReal) : ℝ :=
  EReal.rec (motive := fun _ => ℝ) (-radius) coordinate radius point

theorem endpointEmbedding {radius : ℝ} {coordinate : ℝ → ℝ} (positive : 0 < radius)
    (inside : ∀ x, coordinate x ∈ Ioo (-radius) radius)
    (injective : Function.Injective coordinate) :
    Function.Injective (withEndpoints radius coordinate) := by
  intro x y equal
  cases x <;> cases y <;> simp only [withEndpoints, EReal.rec_bot, EReal.rec_top,
    EReal.rec_coe] at equal
  · rfl
  · exact ((inside _).1.ne equal).elim
  · linarith
  · exact ((inside _).1.ne' equal).elim
  · exact congrArg (fun t : ℝ => (t : EReal)) (injective equal)
  · exact ((inside _).2.ne equal).elim
  · linarith
  · exact ((inside _).2.ne' equal).elim
  · rfl

lemma endpointBound {radius : ℝ} {coordinate : ℝ → ℝ} (positive : 0 < radius)
    (inside : ∀ x, coordinate x ∈ Ioo (-radius) radius) (x y : EReal) :
    |withEndpoints radius coordinate x - withEndpoints radius coordinate y| ≤ 2 * radius := by
  have bounds (point : EReal) : withEndpoints radius coordinate point ∈ Icc (-radius) radius := by
    cases point with
    | bot => exact ⟨le_rfl, by change -radius ≤ radius; linarith⟩
    | coe value => exact Ioo_subset_Icc_self (inside value)
    | top => exact ⟨by change -radius ≤ radius; linarith, le_rfl⟩
  rw [abs_le]
  constructor <;> linarith [(bounds x).1, (bounds x).2, (bounds y).1, (bounds y).2]

lemma realCoordinateMetric {X : Type*} (coordinate : X → ℝ)
    (injective : Function.Injective coordinate) :
    IsMetric (fun x y => |coordinate x - coordinate y|) :=
  ⟨fun x y => (p028_l31.1 _ _).trans injective.eq_iff,
    fun x y z => p028_l31.2 (coordinate x) (coordinate y) (coordinate z)⟩

def p029_l03 := withEndpoints 1 (fun x => x / (1 + |x|))
abbrev SignedCoordinate := p029_l03

private lemma signedInside (x : ℝ) : x / (1 + |x|) ∈ Ioo (-1 : ℝ) 1 := by
  apply abs_lt.mp
  rw [abs_div, abs_of_pos (by positivity : 0 < 1 + |x|)]
  exact (div_lt_one (by positivity)).mpr (by linarith)

theorem p029_l05 : IsMetric (fun x y => |SignedCoordinate x - SignedCoordinate y|) := by
  apply realCoordinateMetric
  apply endpointEmbedding one_pos signedInside
  intro x y equal
  apply (orderIsoIooNegOneOne ℝ).injective
  apply Subtype.ext
  unfold orderIsoIooNegOneOne
  exact equal
abbrev SignedCoordinateMetric := p029_l05

theorem p029_l06 : IsBoundedMetric (fun x y => |SignedCoordinate x - SignedCoordinate y|) :=
  ⟨2 * 1, by norm_num, endpointBound one_pos signedInside⟩
abbrev SignedCoordinateBounded := p029_l06

theorem p029_l08 : IsMetric (DiscreteDistance : EReal → EReal → ℝ) ∧
    (DiscreteDistance : EReal → EReal → ℝ) ≠
      (fun x y => |SignedCoordinate x - SignedCoordinate y|) := by
  refine ⟨p028_l26 _, fun same => ?_⟩
  have conflict := congrFun (congrFun same ⊤) ⊥
  norm_num [DiscreteDistance, p028_l25, SignedCoordinate, p029_l03, withEndpoints] at conflict
abbrev DiscreteExtendedLineAlternative := p029_l08

def p029_l10 := withEndpoints (π / 2) arctan
abbrev AngleCoordinate := p029_l10

theorem p029_l12 (x : ℝ) : AngleCoordinate x ∈ Ioo (-(π / 2)) (π / 2) ∧
    AngleCoordinate ⊤ = π / 2 ∧ AngleCoordinate ⊥ = -(π / 2) :=
  ⟨arctan_mem_Ioo x, rfl, rfl⟩
abbrev AngleCoordinates := p029_l12

theorem p029_l11 : IsMetric (fun x y => |AngleCoordinate x - AngleCoordinate y|) :=
  realCoordinateMetric _ (endpointEmbedding (half_pos pi_pos) arctan_mem_Ioo arctan_injective)
abbrev AngleMetric := p029_l11

theorem p029_l13 (x y : EReal) : |AngleCoordinate x - AngleCoordinate y| ≤ π := by
  exact (endpointBound (half_pos pi_pos) arctan_mem_Ioo x y).trans (by linarith)
abbrev AngleDistanceBound := p029_l13

end Copson.MetricSpaces.Chapter02
