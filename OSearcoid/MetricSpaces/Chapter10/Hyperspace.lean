import OSearcoid.MetricSpaces.Chapter10.Subsets
import OSearcoid.MetricSpaces.Chapter07.Hausdorff
import Mathlib.Topology.MetricSpace.Closeds

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter10

open Set Metric Bornology Chapter06 Chapter07 TopologicalSpace Filter
open scoped ENNReal Topology
variable {X : Type*} [MetricSpace X]

theorem p188_l20 (A : ClosedBoundedSets X) (x : X) :
    diam A.val ≤ 2 * dist A (singletonSet x) := by
  have radius (y : X) (member : y ∈ A.val) : dist y x ≤ dist A (singletonSet x) := by
    rw [← infDist_singleton]
    exact infDist_le_hausdorffDist_of_mem member (finiteGap A (singletonSet x))
  refine diam_le_of_forall_dist_le (by positivity) fun y hy z hz => ?_
  linarith [radius y hy, radius z hz, dist_triangle_right y z x]
abbrev TwiceTheSingletonGapBoundsDiameter := @p188_l20

theorem theorem_10_7_1 (X : Type*) [MetricSpace X] :
    Isometry (singletonSet (X := X)) ∧ IsClosed (range (singletonSet (X := X))) := by
  refine ⟨p122_l37, isClosed_of_closure_subset fun A limit => ?_⟩
  obtain ⟨x, member⟩ := A.property.1
  refine ⟨x, Subtype.ext (Set.ext fun y => ⟨?_, ?_⟩)⟩
  · intro inside
    exact (mem_singleton_iff.mp inside).symm ▸ member
  · intro inside
    apply mem_singleton_iff.mpr
    by_contra different
    obtain ⟨_, ⟨a,rfl⟩, near⟩ := Metric.mem_closure_iff.mp limit _ (half_pos (dist_pos.mpr different))
    linarith [dist_le_diam_of_mem A.property.2.2 inside member, p188_l20 A a]
abbrev SingletonsFormAClosedIsometricCopyInTheHyperspace := theorem_10_7_1

def forgetBounds (A : ClosedBoundedSets X) : Closeds X := ⟨A.val,A.property.2.1⟩

theorem forgetIsometry : Isometry (forgetBounds (X := X)) := by
  intro A B
  rw [edist_dist A B]
  exact (ENNReal.ofReal_toReal (finiteGap A B)).symm

theorem finiteComponent [Nonempty X] (base : X) :
    range (forgetBounds (X := X)) = Metric.eball (forgetBounds (singletonSet base)) ⊤ := by
  ext A
  constructor
  · rintro ⟨B, rfl⟩
    exact lt_top_iff_ne_top.mpr (finiteGap B (singletonSet base))
  intro near
  have finite : hausdorffEDist (A : Set X) {base} ≠ ⊤ := ne_of_lt near
  have inhabited := nonempty_of_hausdorffEDist_ne_top (singleton_nonempty base)
    (by rwa [hausdorffEDist_comm] : hausdorffEDist {base} (A : Set X) ≠ ⊤)
  have bounded : IsBounded (A : Set X) := by
    apply (isBounded_closedBall (x := base) (r := hausdorffDist (A : Set X) {base})).subset
    intro x member
    rw [mem_closedBall, ← infDist_singleton]
    exact infDist_le_hausdorffDist_of_mem member finite
  exact ⟨⟨A,inhabited,A.isClosed,bounded⟩,rfl⟩

theorem theorem_10_7_2 (X : Type*) [MetricSpace X] [Nonempty X] :
    CompleteSpace (ClosedBoundedSets X) ↔ CompleteSpace X := by
  constructor
  · intro complete
    exact (p183_l33 p122_l37).mpr (theorem_10_7_1 X).2.isComplete
  intro complete
  rw [completeSpace_iff_isComplete_range forgetIsometry.isUniformInducing,
    finiteComponent (Classical.arbitrary X)]
  exact Metric.isClosed_eball_top.isComplete
abbrev HausdorffHyperspaceIsCompletePreciselyOverACompleteBase := theorem_10_7_2

def inSmallBall (sets : ℕ → ClosedBoundedSets X) (n m : ℕ) :=
  ∃ center, ∀ j ≥ m, dist (sets j) center < (1/2 : ℝ)^(n+2)

theorem p188_l32 {sets : ℕ → ClosedBoundedSets X} (cauchy : CauchySeq sets) :
    ∃ indices : ℕ → ℕ, indices 0 = 0 ∧ StrictMono indices ∧
      ∀ n, IsLeast {m | indices n < m ∧ inSmallBall sets n m} (indices (n+1)) := by
  let candidates (n previous : ℕ) : Set ℕ := {m | previous < m ∧ inSmallBall sets n m}
  have existsTail (n previous : ℕ) : (candidates n previous).Nonempty := by
    obtain ⟨N,control⟩ := Metric.cauchySeq_iff.mp cauchy _ (show 0 < (1/2:ℝ)^(n+2) by positivity)
    exact ⟨max (previous+1) N,lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),sets N,
      fun j late => control j ((le_max_right _ _).trans late) N le_rfl⟩
  let indices : ℕ → ℕ := Nat.rec 0 (fun n previous => sInf (candidates n previous))
  have least (n : ℕ) : IsLeast (candidates n (indices n)) (indices (n+1)) :=
    isLeast_csInf (existsTail n (indices n))
  exact ⟨indices, rfl, strictMono_nat_of_lt_succ (fun n => (least n).1.1), least⟩
abbrev LeastSuccessiveTailIndicesForDyadicHausdorffBalls := @p188_l32

theorem p188_l35_gap {sets : ℕ → ClosedBoundedSets X} {n m j : ℕ}
    (small : inSmallBall sets n m) (late : m ≤ j) :
    dist (sets m) (sets j) < (1/2 : ℝ)^(n+1) := by
  obtain ⟨center,inside⟩ := small
  have pair := add_lt_add (inside m le_rfl) (inside j late)
  rw [pow_succ _ (n+1)] at pair
  linarith [dist_triangle_right (sets m) (sets j) center]
abbrev ACommonDyadicTailBallControlsEveryLaterHausdorffGap := @p188_l35_gap

def p188_l35 (sets : ℕ → ClosedBoundedSets X) :=
  {z | ∃ x : ℕ → X, (∀ n, x n ∈ (sets n).val) ∧ Tendsto x atTop (𝓝 z)}
abbrev LimitsOfPointSelectionsFromSuccessiveSets := @p188_l35

theorem p189_l07 (A B : ClosedBoundedSets X) {r : ℝ} (near : dist A B < r) :
    ∀ x ∈ A.val, ∃ y ∈ B.val, dist x y < r :=
  fun _ member => exists_dist_lt_of_hausdorffDist_lt member near (finiteGap A B)
abbrev StrictHausdorffControlPermitsOneStepPointSelections := @p189_l07

theorem p189_l13 [CompleteSpace X] (sets : ℕ → ClosedBoundedSets X) (w : X)
    (start : w ∈ (sets 0).val) {radius : ℝ}
    (gaps : ∀ n, dist (sets n) (sets (n+1)) < radius * (1/2:ℝ)^n) :
    ∃ x : ℕ → X, x 0 = w ∧ (∀ n, x n ∈ (sets n).val) ∧
      (∀ n, dist (x n) (x (n+1)) < radius * (1/2:ℝ)^n) ∧ CauchySeq x ∧
      ∃ z ∈ p188_l35 sets, Tendsto x atTop (𝓝 z) ∧ dist w z ≤ 2*radius := by
  have step (n : ℕ) (x : (sets n).val) :
      ∃ y : (sets (n+1)).val, dist x.val y.val < radius * (1/2:ℝ)^n := by
    obtain ⟨y,member,near⟩ := p189_l07 _ _ (gaps n) x.val x.property
    exact ⟨⟨y,member⟩,near⟩
  choose advance near using step
  let points : ∀ n, (sets n).val :=
    Nat.rec (motive := fun n => ↥((sets n).val)) ⟨w,start⟩ advance
  let x : ℕ → X := fun n => (points n).val
  have bound (n) : dist (x n) (x (n+1)) ≤ radius * (1/2:ℝ)^n := (near n (points n)).le
  have small : (1/2:ℝ) < 1 := by norm_num
  have cauchy : CauchySeq x := cauchySeq_of_le_geometric _ _ small bound
  obtain ⟨z,limit⟩ := cauchySeq_tendsto_of_complete cauchy
  refine ⟨x,rfl,fun n => (points n).property,fun n => near n (points n),cauchy,
    z,⟨x,fun n => (points n).property,limit⟩,limit,?_⟩
  exact (dist_le_of_le_geometric_of_tendsto₀ _ _ small bound limit).trans_eq (by ring)
abbrev AGeometricSelectionFromAnySeedConvergesWithinTwiceTheInitialRadius := @p189_l13

theorem p189_l15 {sets : ℕ → ClosedBoundedSets X} {limit : ClosedBoundedSets X}
    (converges : Tendsto sets atTop (𝓝 limit)) :
    p188_l35 sets = limit.val := by
  ext z
  constructor
  · rintro ⟨x,inside,approaches⟩
    apply (limit.property.2.1.mem_iff_infDist_zero limit.property.1).mpr
    have tends := ((continuous_infDist_pt (s := limit.val)).tendsto z).comp approaches
    exact le_antisymm (le_of_tendsto_of_tendsto tends
      (tendsto_iff_dist_tendsto_zero.mp converges) (Eventually.of_forall fun n =>
        infDist_le_hausdorffDist_of_mem (inside n) (finiteGap _ limit))) infDist_nonneg
  intro member
  choose x inside near using fun n => p189_l07 limit (sets n)
    (lt_add_of_pos_right (dist limit (sets n)) (reciprocalBounds n).1) z member
  refine ⟨x,inside,tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have upper := (tendsto_iff_dist_tendsto_zero.mp converges).add example_6_1_7
  rw [zero_add] at upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun _ => dist_nonneg) (fun n => by rw [dist_comm (x n),dist_comm (sets n)]; exact (near n).le)
abbrev SelectionLimitsRecoverTheWholeHausdorffLimit := @p189_l15

theorem p189_l54 [CompleteSpace X] [Nonempty X] {sets : ℕ → ClosedBoundedSets X}
    (cauchy : CauchySeq sets) {indices : ℕ → ℕ} (increasing : StrictMono indices) :
    ∃ limit : ClosedBoundedSets X, closure (p188_l35 (sets ∘ indices)) = limit.val ∧
      Tendsto sets atTop (𝓝 limit) := by
  letI := (theorem_10_7_2 X).mpr inferInstance
  obtain ⟨limit,converges⟩ := cauchySeq_tendsto_of_complete cauchy
  exact ⟨limit,by rw [p189_l15 (converges.comp increasing.tendsto_atTop),
    limit.property.2.1.closure_eq],converges⟩
abbrev EveryIncreasingExtractionGivesTheSameClosedBoundedSelectionLimit := @p189_l54

end OSearcoid.MetricSpaces.Chapter10
