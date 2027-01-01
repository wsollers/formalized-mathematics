import OSearcoid.MetricSpaces.Chapter10.Functions
import Mathlib.Analysis.Normed.Module.Basic

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter10
open Set Metric Filter Chapter02 Chapter06 Chapter07
open scoped Topology ENNReal
variable {C : Set SquareSummableSequences}

theorem exercise_10_16 (closed : IsClosed C) (present : C.Nonempty) (convex : Convex ℝ C)
    (w : SquareSummableSequences) : ∃! z, z ∈ C ∧ ‖z - w‖ = infDist w C := by
  obtain ⟨z,nearest,unique⟩ := example_7_12_3 present closed convex w
  refine ⟨z,⟨nearest.1,?_⟩,fun y other => unique y ((p050_l10 _ _ _).mpr
    ⟨other.1,isMinOn_iff.mpr fun x member => ?_⟩)⟩
  · rw [norm_sub_rev,← dist_eq_norm,dist_edist]
    exact congrArg ENNReal.toReal nearest.2
  change dist w y ≤ dist w x
  rw [dist_comm,dist_eq_norm,other.2]
  exact infDist_le_dist_of_mem member
abbrev UniqueClosestPointToAClosedNonemptyConvexSetInRealLTwo := @exercise_10_16

def recenter (C : Set SquareSummableSequences) (w : SquareSummableSequences) :=
  (fun x => x+w) ⁻¹' C

theorem p305_l13 (closed : IsClosed C) (present : C.Nonempty) (convex : Convex ℝ C)
    (w : SquareSummableSequences) :
    IsClosed (recenter C w) ∧ Convex ℝ (recenter C w) ∧
      IsGLB (norm '' recenter C w) (infDist w C) := by
  refine ⟨closed.preimage (continuous_id.add continuous_const),convex.translate_preimage_left w,
    ?_,fun b lower => ?_⟩
  · rintro _ ⟨x,member,rfl⟩
    have bound := infDist_le_dist_of_mem (x := w) (show x+w ∈ C from member)
    simpa [dist_eq_norm'] using bound
  obtain ⟨z,⟨inside,equal⟩,_⟩ := exercise_10_16 closed present convex w
  exact (lower (mem_image_of_mem norm (show z-w ∈ recenter C w by
    simpa [recenter] using inside))).trans_eq equal
abbrev RecenteredConvexSetHasInfimalNormEqualToOriginalDistance := @p305_l13

def nearMinima (C : Set SquareSummableSequences) (δ : ℝ) :=
  closedBall 0 (infDist 0 C + δ) ∩ C

theorem p305_l19 (closed : IsClosed C) (present : C.Nonempty) {δ : ℝ} (positive : 0 < δ) :
    (nearMinima C δ).Nonempty ∧ IsClosed (nearMinima C δ) := by
  obtain ⟨x,inside,small⟩ := (infDist_lt_iff present).mp (lt_add_of_pos_right (infDist 0 C) positive)
  exact ⟨⟨x,mem_closedBall.mpr ((dist_comm _ _).trans_le small.le),inside⟩,
    isClosed_closedBall.inter closed⟩
abbrev EveryPositiveAllowanceGivesAClosedInhabitedSlice := @p305_l19

theorem p305_l20 (a b : SquareSummableSequences) :
    ‖b-a‖^2 = ∑' i, ((b i)^2-2*a i*b i+(a i)^2) ∧
    ‖b+a‖^2 = ∑' i, ((b i)^2+2*a i*b i+(a i)^2) := by
  have formula (x : SquareSummableSequences) : ‖x‖^2 = ∑' i, (x i)^2 := by
    simpa [Real.rpow_two,Real.norm_eq_abs,sq_abs] using lp.norm_rpow_eq_tsum
      (p := 2) (by norm_num) x
  rw [formula,formula]
  constructor <;> apply tsum_congr <;> intro i <;>
    simp only [lp.coeFn_sub,lp.coeFn_add,Pi.sub_apply,Pi.add_apply] <;> ring
abbrev CoordinateExpansionsOfSquaredSumAndDifference := p305_l20

theorem p305_l36 (a b : SquareSummableSequences) :
    ‖b-a‖^2 = 2*‖a‖^2 + 2*‖b‖^2 - 4*‖(1/2:ℝ) • (b+a)‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith [parallelogram_law_with_norm ℝ b a]
abbrev SquaredSeparationFromTheParallelogramIdentity := p305_l36

theorem p305_l49 (convex : Convex ℝ C) {δ : ℝ} {a b : SquareSummableSequences}
    (first : a ∈ nearMinima C δ) (second : b ∈ nearMinima C δ) :
    ‖b-a‖^2 ≤ 8 * infDist 0 C * δ + 4 * δ^2 := by
  have size {x} (member : x ∈ nearMinima C δ) : ‖x‖ ≤ infDist 0 C + δ :=
    mem_closedBall_zero_iff.mp member.1
  have mid : (1/2 : ℝ) • (b+a) ∈ C := by
    rw [smul_add]
    exact convex second.2 first.2 (by norm_num) (by norm_num) (by norm_num)
  have lower := infDist_le_dist_of_mem (x := 0) mid
  rw [dist_zero_left] at lower
  rw [p305_l36]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (size first) 2,
    pow_le_pow_left₀ (norm_nonneg _) (size second) 2,pow_le_pow_left₀ infDist_nonneg lower 2]
abbrev NearMinimizersHaveSmallSquaredSeparation := @p305_l49

theorem p305_l52_counterexample :
    let C := (univ : Set SquareSummableSequences)
    let δ := (1:ℝ)/4
    8 * infDist 0 C * δ + 4 * δ^2 < diam (nearMinima C δ) := by
  haveI : Nontrivial SquareSummableSequences := by
    refine ⟨unitVector 2 0,unitVector 2 1,fun equal => ?_⟩
    have separated := unitSeparation (p := 2) 0 1 zero_ne_one
    rw [equal,dist_self] at separated
    exact zero_lt_one.not_ge separated
  dsimp [nearMinima]
  rw [infDist_zero_of_mem (mem_univ _),inter_univ,diam_closedBall_eq _ (by norm_num)]
  norm_num
abbrev OrdinaryDiameterCanExceedTheProposedSquaredBound := p305_l52_counterexample

-- Square root added because of Errata OSearcoid-054.
theorem p305_l52_sqrt (convex : Convex ℝ C) (δ : ℝ) :
    diam (nearMinima C δ) ≤ Real.sqrt (8 * infDist 0 C * δ + 4 * δ^2) := by
  refine diam_le_of_forall_dist_le (Real.sqrt_nonneg _) fun x hx y hy => ?_
  rw [dist_eq_norm]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt (p305_l49 convex hy hx))
abbrev TheSquareRootBoundsTheOrdinaryDiameter := @p305_l52_sqrt

theorem p305_l53 (convex : Convex ℝ C) :
    IsGLB ((fun δ => diam (nearMinima C δ)) '' Ioi 0) 0 := by
  refine ⟨by rintro _ ⟨_,_,rfl⟩; exact diam_nonneg, fun b lower => ?_⟩
  have continuous : Continuous (fun δ : ℝ => Real.sqrt (8 * infDist 0 C * δ + 4 * δ^2)) := by
    fun_prop
  have limit := (continuous.tendsto 0).comp example_6_1_7
  have bound := ge_of_tendsto' limit (b := b) fun n =>
    (lower (mem_image_of_mem _ (show reciprocal n ∈ Ioi 0 from (reciprocalBounds n).1))).trans
      (p305_l52_sqrt convex _)
  simpa using bound
abbrev NearMinimumDiametersHaveZeroInfimum := @p305_l53

theorem p305_l57 (closed : IsClosed C) (present : C.Nonempty) (convex : Convex ℝ C) :
    ∃ z, (⋂ δ > 0, nearMinima C δ) = {z} ∧ ‖z‖ = infDist 0 C := by
  obtain ⟨z,⟨member,same⟩,unique⟩ := exercise_10_16 closed present convex 0
  rw [sub_zero] at same
  refine ⟨z,Set.ext fun y => ?_,same⟩
  rw [mem_iInter₂,mem_singleton_iff]
  constructor
  · intro all
    have inside := (all 1 zero_lt_one).2
    apply unique
    refine ⟨inside,?_⟩
    rw [sub_zero]
    have lower := infDist_le_dist_of_mem (x := 0) inside
    rw [dist_zero_left] at lower
    refine le_antisymm ?_ lower
    by_contra! larger
    have upper := mem_closedBall_zero_iff.mp (all _ (half_pos (sub_pos.mpr larger))).1
    linarith
  rintro rfl δ positive
  exact ⟨mem_closedBall_zero_iff.mpr (same.trans_le (le_add_of_nonneg_right positive.le)),member⟩
abbrev IntersectionOfAllNearMinimumSlicesIsTheUniqueMinimizer := @p305_l57

end OSearcoid.MetricSpaces.Chapter10
