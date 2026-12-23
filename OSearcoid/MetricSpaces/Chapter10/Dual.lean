import OSearcoid.MetricSpaces.Chapter10.Functions
import OSearcoid.MetricSpaces.Chapter09.Linear
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.RCLike.Real

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter10
open Chapter07 Chapter09 Metric Set Bornology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem p191_l31 (f : E →ₗ[ℝ] ℝ) :
    IsBounded (f '' ball 0 1) ↔ ∃ g : E →L[ℝ] ℝ, g.toLinearMap = f := by
  rw [← p173_l31]
  exact ⟨fun regular => ⟨⟨f,regular⟩,rfl⟩,by rintro ⟨g,rfl⟩; exact g.continuous⟩
abbrev TheAlgebraicDualElementsBoundedOnTheOpenBallAreContinuous := @p191_l31

def p191_l33 (f : E →L[ℝ] ℝ) : BMap (ball (0 : E) 1) ℝ := by
  refine ⟨fun x => f x.val,?_⟩
  exact ((p173_l31 f.toLinearMap).mp f.continuous).subset
    (range_subset_iff.mpr fun x => ⟨x.val,x.property,rfl⟩)
abbrev RestrictAContinuousFunctionalToTheOpenUnitBall := @p191_l33

theorem p191_l40 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    letI : Nonempty (ball (0 : E) 1) := ⟨⟨0,mem_ball_self zero_lt_one⟩⟩
    Isometry (p191_l33 (E := E)) := by
  letI : Nonempty (ball (0 : E) 1) := ⟨⟨0,mem_ball_self zero_lt_one⟩⟩
  apply Isometry.of_dist_eq
  intro f g
  rw [dist_eq_norm f g]
  apply le_antisymm
  · change (⨆ x : ball (0 : E) 1, dist (f x.val) (g x.val)) ≤ _
    refine ciSup_le fun x => ?_
    rw [dist_eq_norm]
    exact (f-g).le_opNorm_of_le (mem_ball_zero_iff.mp x.property).le |>.trans_eq (mul_one _)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm dist_nonneg
  intro x unit
  have inside : x ∈ closure (ball (0 : E) 1) := by
    rw [closure_ball _ one_ne_zero,mem_closedBall_zero_iff,unit]
  have estimate : ball (0 : E) 1 ⊆ {a | ‖(f-g) a‖ ≤ dist (p191_l33 f) (p191_l33 g)} := by
    intro a member
    change ‖f a-g a‖ ≤ _
    rw [← dist_eq_norm]
    exact evalGap (p191_l33 f) (p191_l33 g) ⟨a,member⟩
  exact closure_minimal estimate (isClosed_le (f-g).continuous.norm continuous_const) inside
abbrev SupremumOnTheOpenUnitBallIsExactlyTheOperatorDistance := p191_l40

theorem p191_l34 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    letI : Nonempty (ball (0 : E) 1) := ⟨⟨0,mem_ball_self zero_lt_one⟩⟩
    Function.Bijective (rangeFactorization (p191_l33 (E := E))) ∧
      IsClosed (range (p191_l33 (E := E))) ∧ IsComplete (range (p191_l33 (E := E))) := by
  letI : Nonempty (ball (0 : E) 1) := ⟨⟨0,mem_ball_self zero_lt_one⟩⟩
  have copy := p191_l40 E
  exact ⟨copy.isometryEquivOnRange.bijective,copy.isClosedEmbedding.isClosed_range,
    (p183_l33 copy).mp inferInstance⟩
abbrev BallRestrictionsFormAClosedCompleteCopyOfTheDual := p191_l34

theorem p191_l36 {g : BMap (ball (0 : E) 1) ℝ}
    (limit : letI : Nonempty (ball (0 : E) 1) := ⟨⟨0,mem_ball_self zero_lt_one⟩⟩
             g ∈ closure (range (p191_l33 (E := E)))) :
    (∀ a b : ball (0 : E) 1, ∀ h : a.val+b.val ∈ ball 0 1,
      g.val ⟨a.val+b.val,h⟩ = g.val a + g.val b) ∧
    (∀ (r : ℝ) (a : ball (0 : E) 1), ∀ h : r • a.val ∈ ball 0 1,
      g.val ⟨r • a.val,h⟩ = r * g.val a) := by
  letI : Nonempty (ball (0 : E) 1) := ⟨⟨0,mem_ball_self zero_lt_one⟩⟩
  have inside : g ∈ range (p191_l33 (E := E)) := (p191_l34 E).2.1.closure_eq ▸ limit
  obtain ⟨f,rfl⟩ := inside
  exact ⟨fun a b _ => map_add f a.val b.val,fun r a _ => map_smul f r a.val⟩
abbrev LimitRestrictionsRemainLinearWhereTheArgumentsStayInTheBall := @p191_l36

theorem example_10_8_6 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    CompleteSpace (E →L[ℝ] ℝ) := inferInstance
abbrev RealContinuousDualIsCompleteWithoutCompletenessOfTheDomain := example_10_8_6

theorem p191_l48 :
    Nonempty (SquareSummableSequences ≃ᵢ (SquareSummableSequences →L[ℝ] ℝ)) :=
  ⟨(InnerProductSpace.toDual ℝ SquareSummableSequences).toIsometryEquiv⟩
abbrev RealLTwoIsIsometricToItsDual := p191_l48

theorem p191_l49 : CompleteSpace AbsolutelySummableSequences ∧ CompleteSpace SquareSummableSequences :=
  ⟨inferInstance,inferInstance⟩
abbrev RealLOneAndLTwoAreBothComplete := p191_l49

end OSearcoid.MetricSpaces.Chapter10
