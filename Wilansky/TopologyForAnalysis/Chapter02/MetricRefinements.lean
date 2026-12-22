import Wilansky.TopologyForAnalysis.Chapter02.DistanceTopology
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter02
open Set Topology Metric
variable {X : Type*}

def compress (t : ℝ) := t / (1+t)

theorem problem_2_3_102_hint {t : ℝ} (nonnegative : 0 ≤ t) :
    compress t = 1 - 1 / (1+t) := by
  unfold compress
  have positive : 0 < 1+t := by linarith
  field_simp
  <;> ring
abbrev CompressionIdentity := @problem_2_3_102_hint

private theorem compressMonotone {a b : ℝ} (positive : 0 ≤ a) (ordered : a ≤ b) :
    compress a ≤ compress b := by
  rw [problem_2_3_102_hint positive, problem_2_3_102_hint (positive.trans ordered)]
  exact sub_le_sub_left (one_div_le_one_div_of_le (by linarith) (by linarith)) _

theorem problem_2_3_102_a {d : X → X → ℝ} (valid : IsSemimetric d) :
    let e := fun x y => compress (d x y)
    IsSemimetric e ∧ EquivalentDistances d e := by
  intro e
  have law : IsSemimetric e := by
    refine ⟨fun x y => div_nonneg (valid.nonnegative _ _) (add_nonneg zero_le_one (valid.nonnegative _ _)),
      fun x y => congrArg compress (valid.symmetric _ _), by simp [e,compress,valid.diagonal], ?_⟩
    intro x y z
    apply (compressMonotone (valid.nonnegative _ _) (valid.triangle x y z)).trans
    unfold e compress
    rw [add_div]
    have first := valid.nonnegative x y
    have second := valid.nonnegative y z
    exact add_le_add (div_le_div_of_nonneg_left first (by linarith) (by linarith))
      (div_le_div_of_nonneg_left second (by linarith) (by linarith))
  refine ⟨law, le_antisymm (problem_2_3_3 valid law 1 ?_) ?_⟩
  · intro x y
    rw [one_mul]
    exact div_le_self (valid.nonnegative x y) (le_add_of_nonneg_right (valid.nonnegative x y))
  · intro U opened x member
    obtain ⟨r,positive,contained⟩ := opened x member
    refine ⟨compress r, div_pos positive (by linarith), fun y small => contained y ?_⟩
    exact lt_of_not_ge fun large => not_lt.mpr (compressMonotone positive.le large) small
abbrev RationalCompressionEquivalent := @problem_2_3_102_a

theorem problem_2_3_102_b {d : X → X → ℝ} (valid : IsSemimetric d) :
    let e := fun x y => min (d x y) 1
    IsSemimetric e ∧ EquivalentDistances d e := by
  intro e
  have law : IsSemimetric e := by
    refine ⟨fun _ _ => le_min (valid.nonnegative _ _) zero_le_one,
      fun x y => by simp [e,valid.symmetric x y], by simp [e,valid.diagonal], ?_⟩
    intro x y z
    have left := valid.nonnegative x y
    have right := valid.nonnegative y z
    have cap := min_le_right (d x z) 1
    have direct := (min_le_left (d x z) 1).trans (valid.triangle x y z)
    unfold e
    rw [min_def (d x y), min_def (d y z)]
    split_ifs <;> linarith
  refine ⟨law, le_antisymm (problem_2_3_3 valid law 1 (fun x y => by
    rw [one_mul]; exact min_le_left _ _)) ?_⟩
  intro U opened x member
  obtain ⟨r,positive,contained⟩ := opened x member
  refine ⟨min r 1, lt_min positive one_pos, fun y small => contained y ?_⟩
  exact lt_of_not_ge fun large => not_lt.mpr (min_le_min_right _ large) small
abbrev TruncationEquivalent := @problem_2_3_102_b

def cappedReal (x y : ℝ) := min (dist x y) 1
theorem cappedRealLaw : IsMetric cappedReal :=
  ⟨(problem_2_3_102_b distSemimetric).1, fun _ _ different => lt_min (dist_pos.mpr different) one_pos⟩

theorem problem_2_3_103 :
    IsMetric cappedReal ∧ EquivalentDistances dist cappedReal ∧
    ediam (univ : Set ℝ) = ⊤ ∧
    @ediam ℝ (@PseudoMetricSpace.toPseudoEMetricSpace ℝ (asSpace cappedRealLaw.1)) univ ≠ ⊤ := by
  refine ⟨cappedRealLaw,(problem_2_3_102_b distSemimetric).2,ediam_univ_of_noncompact,?_⟩
  refine (@ArbitraryCenterBound ℝ (asSpace cappedRealLaw.1) univ 0).2 ⟨2, ?_⟩
  intro x _
  change cappedReal x 0 < 2
  exact (min_le_right (dist x 0) (1 : ℝ)).trans_lt (by norm_num)
abbrev BoundednessNotTopological := problem_2_3_103

theorem problem_2_3_104 (U : Set ℝ) (opened : IsOpen U) :
    ∃ parts : Set (Set ℝ), (∀ interval ∈ parts, IsOpen interval ∧ OrdConnected interval) ∧
      parts.PairwiseDisjoint id ∧ ⋃₀ parts = U := by
  refine ⟨connectedComponentIn U '' U, ?_, ?_, ?_⟩
  · rintro _ ⟨x,member,rfl⟩
    exact ⟨opened.connectedComponentIn, isPreconnected_connectedComponentIn.ordConnected⟩
  · rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ distinct
    exact disjoint_left.2 fun _ first second =>
      distinct ((connectedComponentIn_eq first).trans (connectedComponentIn_eq second).symm)
  · apply Subset.antisymm
    · rintro _ ⟨_,⟨x,_,rfl⟩,inside⟩
      exact connectedComponentIn_subset U x inside
    · exact fun x member => ⟨_,⟨x,member,rfl⟩,mem_connectedComponentIn member⟩
abbrev OpenIntervalDecomposition := problem_2_3_104

def block (point : Fin 5) : Fin 3 := ![0,1,1,2,2] point

theorem problem_2_3_105 :
    ∃ topology : TopologicalSpace (Fin 5), Semimetrizable topology ∧
      ∀ U, IsOpen[topology] U ↔ ((1 : Fin 5) ∈ U ↔ 2 ∈ U) ∧ ((3 : Fin 5) ∈ U ↔ 4 ∈ U) := by
  let d := fun x y => discreteDistance (block x) (block y)
  have law : IsSemimetric d := by
    letI := discreteSpace (Fin 3)
    exact pullbackLaw block
  refine ⟨DistanceTopology d, ⟨d,law,rfl⟩, fun U => ?_⟩
  constructor
  · intro opened
    have follow (x y) (same : block x = block y) (inside : x ∈ U) : y ∈ U := by
      obtain ⟨_,positive,contained⟩ := opened x inside
      exact contained y (by simpa [d,same,discreteDistance] using positive)
    exact ⟨⟨follow 1 2 rfl,follow 2 1 rfl⟩,⟨follow 3 4 rfl,follow 4 3 rfl⟩⟩
  · rintro ⟨first,second⟩ x inside
    refine ⟨1,one_pos,fun y close => ?_⟩
    have same : block y = block x := by
      by_contra different
      simp [d,discreteDistance,different] at close
    have pairs : ∀ x y : Fin 5, block y = block x → y = x ∨
        x = 1 ∧ y = 2 ∨ x = 2 ∧ y = 1 ∨ x = 3 ∧ y = 4 ∨ x = 4 ∧ y = 3 := by
      unfold block; decide
    rcases pairs x y same with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    exacts [inside,first.mp inside,first.mpr inside,second.mp inside,second.mpr inside]
abbrev FivePointsThreeBlocks := problem_2_3_105

theorem problem_2_3_106_a (d : X → X → ℝ) (triangle : ∀ x y z, d x z ≤ d x y + d y z)
    (a : X) (r : ℝ) : IsOpen[DistanceTopology d] {x | d x a < r} := by
  intro x inside
  change d x a < r at inside
  exact ⟨r - d x a, sub_pos.2 inside, fun y close =>
    (triangle y x a).trans_lt (by linarith)⟩
abbrev DirectedCellsOpen := @problem_2_3_106_a

def directed (x y : Bool) : ℝ := if x = false ∧ y = true then 1 else 0
theorem problem_2_3_106_b :
    (∀ x y, 0 ≤ directed x y) ∧ (∀ x, directed x x = 0) ∧
    (∀ x y z, directed x z ≤ directed x y + directed y z) ∧
    (∀ U, IsOpen[DistanceTopology directed] U → false ∈ U → true ∈ U) ∧
    IsOpen[DistanceTopology directed] {true} := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x y; cases x <;> cases y <;> norm_num [directed]
  · intro x; cases x <;> simp [directed]
  · intro x y z; cases x <;> cases y <;> cases z <;> norm_num [directed]
  · intro U opened member
    obtain ⟨_,positive,contained⟩ := opened false member
    exact contained true (by simpa [directed] using positive)
  · rintro x (same : x = true)
    subst x
    refine ⟨1,one_pos,?_⟩
    intro y; cases y <;> simp [directed]
abbrev DirectedSpecializationAsymmetric := problem_2_3_106_b

theorem problem_2_3_201 :
    StrongerDistance cappedReal dist ∧ ¬ ∃ k : ℝ, ∀ x y : ℝ, dist x y ≤ k * cappedReal x y := by
  refine ⟨problem_2_3_103.2.1.ge, ?_⟩
  rintro ⟨k,dominates⟩
  have size : dist (|k|+1) (0 : ℝ) = |k|+1 := by
    rw [Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
  have impossible := dominates (|k|+1) 0
  rw [cappedReal,size,min_eq_right (by linarith [abs_nonneg k])] at impossible
  linarith [le_abs_self k]
abbrev RefinementWithoutLinearBound := problem_2_3_201

end Wilansky.TopologyForAnalysis.Chapter02
