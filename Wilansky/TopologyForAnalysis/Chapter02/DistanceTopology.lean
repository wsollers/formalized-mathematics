import Wilansky.TopologyForAnalysis.Chapter02.MetricProblems
import Wilansky.TopologyForAnalysis.Chapter02.TopologyProblems

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter02
open Set Topology Metric Chapter01
variable {X : Type*}

-- The local test also makes sense for the nonsymmetric distances of Problem 106.
def p035_l20 (d : X → X → ℝ) : TopologicalSpace X where
  IsOpen U := ∀ x ∈ U, ∃ r > 0, ∀ y, d y x < r → y ∈ U
  isOpen_univ _ _ := ⟨1, one_pos, fun _ _ => trivial⟩
  isOpen_inter _ _ left right x member := by
    obtain ⟨r,positive,first⟩ := left x member.1
    obtain ⟨s,greater,second⟩ := right x member.2
    exact ⟨min r s, lt_min positive greater, fun y close =>
      ⟨first y (lt_of_lt_of_le close (min_le_left _ _)),
        second y (lt_of_lt_of_le close (min_le_right _ _))⟩⟩
  isOpen_sUnion _ members x inside := by
    obtain ⟨U,member,contains⟩ := inside
    obtain ⟨r,positive,contained⟩ := members U member x contains
    exact ⟨r,positive, fun y close => ⟨U,member,contained y close⟩⟩
abbrev DistanceTopology := @p035_l20

theorem p035_l32 [PseudoMetricSpace X] :
    DistanceTopology (dist : X → X → ℝ) = (inferInstance : TopologicalSpace X) := by
  apply TopologicalSpace.ext_iff.2
  intro U
  exact Metric.isOpen_iff.symm
abbrev StandardDistanceTopology := @p035_l32

theorem example_2_3_1_a :
    ¬ IsOpen (Ioc (0 : ℝ) 1) ∧ ∀ r : ℝ, 0 < r → 1 + r/2 ∈ ball 1 r \ Ioc 0 1 := by
  have outside (r : ℝ) (positive : 0 < r) : 1 + r/2 ∈ ball 1 r \ Ioc 0 1 := by
    rw [Real.ball_eq_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, fun member => by linarith [member.2]⟩
  refine ⟨fun opened => ?_, outside⟩
  obtain ⟨r,positive,contained⟩ := Metric.isOpen_iff.1 opened 1 ⟨one_pos, le_rfl⟩
  exact (outside r positive).2 (contained (outside r positive).1)
abbrev RightEndpointObstruction := example_2_3_1_a

theorem example_2_3_1_b : IsOpen (Ioo (0 : ℝ) 1) ∧
    ∀ a ∈ Ioo (0 : ℝ) 1, ball a (min (1-a) a) ⊆ Ioo 0 1 := by
  refine ⟨isOpen_Ioo, fun a _ => ?_⟩
  rw [Real.ball_eq_Ioo]
  exact Ioo_subset_Ioo (by linarith [min_le_right (1-a) a]) (by linarith [min_le_left (1-a) a])
abbrev OpenUnitIntervalCells := example_2_3_1_b

theorem example_2_3_2 (n : ℕ+) :
    DistanceTopology (dist : RealSpace n → RealSpace n → ℝ) =
      (inferInstance : TopologicalSpace (RealSpace n)) := p035_l32
abbrev EuclideanTopology := example_2_3_2

theorem theorem_2_3_1 [PseudoMetricSpace X] (x : X) (r : ℝ) : IsOpen (ball x r) := isOpen_ball
abbrev CellsOpen := @theorem_2_3_1

theorem p035_l57 [PseudoMetricSpace X] (x y : X) {r s : ℝ} (gap : s < r - dist y x) :
    ball y s ⊆ ball x r := by
  intro z inside
  change dist z y < s at inside
  exact (dist_triangle z y x).trans_lt (by linarith)
abbrev InternalCell := @p035_l57

def p036_l04 (topology : TopologicalSpace X) :=
  ∃ d : X → X → ℝ, IsSemimetric d ∧ DistanceTopology d = topology
abbrev Semimetrizable := @p036_l04

theorem p036_l14 {d : X → X → ℝ} (valid : IsSemimetric d) {x y : X}
    (follows : ∀ U, IsOpen[DistanceTopology d] U → x ∈ U → y ∈ U) : d x y = 0 := by
  by_contra nonzero
  have positive := lt_of_le_of_ne (valid.nonnegative x y) (Ne.symm nonzero)
  letI := asSpace valid
  have opened : IsOpen[DistanceTopology d] (ball x (d x y / 2)) := by
    change IsOpen[DistanceTopology (dist : X → X → ℝ)] _
    rw [p035_l32]
    exact isOpen_ball
  have close : d y x < d x y / 2 := follows _ opened (mem_ball_self (half_pos positive))
  linarith [valid.symmetric x y]
abbrev SpecializationZeroDistance := @p036_l14

theorem theorem_2_3_2 {d : X → X → ℝ} (valid : IsSemimetric d) {x y : X}
    (follows : ∀ U, IsOpen[DistanceTopology d] U → x ∈ U → y ∈ U) :
    ∀ U, IsOpen[DistanceTopology d] U → y ∈ U → x ∈ U := by
  intro U opened member
  obtain ⟨r,positive,contained⟩ := opened y member
  exact contained x (by rw [p036_l14 valid follows]; exact positive)
abbrev SymmetricSpecialization := @theorem_2_3_2

theorem example_2_3_3 (x y : X) (different : x ≠ y) :
    ∃ topology : TopologicalSpace X,
      (∀ U, IsOpen[topology] U ↔ U = ∅ ∨ U = {y} ∨ U = univ) ∧ ¬ Semimetrizable topology := by
  obtain ⟨topology,agrees⟩ := (p029_l20 _).1 (problem_2_1_2 {y})
  refine ⟨topology, fun U => (agrees U).symm, ?_⟩
  rintro ⟨d,valid,rfl⟩
  have follows : ∀ U, IsOpen[DistanceTopology d] U → x ∈ U → y ∈ U := by
    intro U opened inside
    rcases (agrees U).2 opened with rfl | rfl | rfl
    · contradiction
    · exact (different inside).elim
    · trivial
  exact different (theorem_2_3_2 valid follows {y} ((agrees _).1 (.inr (.inl rfl))) rfl)
abbrev AsymmetricThreeOpenTopology := @example_2_3_3

abbrev definition_2_3_1 (d e : X → X → ℝ) := DistanceTopology d ≤ DistanceTopology e
abbrev StrongerDistance := @definition_2_3_1
abbrev p036_l40 (d e : X → X → ℝ) := DistanceTopology d = DistanceTopology e
abbrev EquivalentDistances := @p036_l40

theorem problem_2_3_1 (U : Set ℝ) :
    IsOpen[DistanceTopology dist] U ↔ ∀ x ∈ U, ∃ r > 0, Ioo (x-r) (x+r) ⊆ U := by
  rw [p035_l32, example_2_1_7]
abbrev RealTopologyAgreement := problem_2_3_1

theorem discreteTopologyFormula (X : Type*) : DistanceTopology (discreteDistance (X := X)) = ⊥ := by
  apply eq_bot_of_singletons_open
  intro x
  rintro y (same : y = x)
  subst y
  refine ⟨1,one_pos,fun z close => ?_⟩
  by_contra different
  change z ≠ x at different
  simp [discreteDistance,different] at close

theorem zeroTopologyFormula (X : Type*) : DistanceTopology (fun _ _ : X => 0) = ⊤ := by
  apply top_unique
  intro U opened
  apply (TopologicalSpace.isOpen_top_iff _).2
  rcases U.eq_empty_or_nonempty with empty | ⟨x,inside⟩
  · exact .inl empty
  obtain ⟨_,positive,contained⟩ := opened x inside
  exact .inr (eq_univ_of_forall fun y => contained y positive)

theorem problem_2_3_2_a (X : Type*) : Semimetrizable (⊥ : TopologicalSpace X) :=
  ⟨_,(example_2_2_1 X).1,discreteTopologyFormula X⟩
abbrev DiscreteSemimetrization := problem_2_3_2_a

theorem problem_2_3_2_b (X : Type*) : Semimetrizable (⊤ : TopologicalSpace X) :=
  ⟨_,example_2_2_2 X,zeroTopologyFormula X⟩
abbrev IndiscreteSemimetrization := problem_2_3_2_b

theorem problem_2_3_3 {d e : X → X → ℝ} (valid : IsSemimetric d) (_other : IsSemimetric e)
    (k : ℝ) (dominates : ∀ x y, e x y ≤ k * d x y) : StrongerDistance d e := by
  intro U opened x member
  obtain ⟨r,positive,contained⟩ := opened x member
  have factor : 0 < max 1 k := one_pos.trans_le (le_max_left _ _)
  refine ⟨r / max 1 k, div_pos positive factor, fun y close => contained y ?_⟩
  exact (dominates y x).trans_lt ((mul_le_mul_of_nonneg_right (le_max_right _ _) (valid.nonnegative y x)).trans_lt
    (by rw [mul_comm]; exact (lt_div_iff₀ factor).1 close))
abbrev DominationRefinesTopology := @problem_2_3_3

theorem problem_2_3_4 {d e : X → X → ℝ} (valid : IsSemimetric d)
    (separated : IsMetric e) (stronger : StrongerDistance d e) : IsMetric d := by
  refine ⟨valid, fun x y distinct => ?_⟩
  by_contra! nonpositive
  have follows : ∀ U, IsOpen[DistanceTopology e] U → x ∈ U → y ∈ U := by
    intro U opened member
    obtain ⟨_,positive,contained⟩ := stronger U opened x member
    exact contained y (by rw [valid.symmetric]; exact nonpositive.trans_lt positive)
  exact (separated.2 x y distinct).ne' (p036_l14 separated.1 follows)
abbrev WeakerMetricSeparates := @problem_2_3_4

theorem problem_2_3_5 :
    ∃ d e : Bool → Bool → ℝ, IsSemimetric d ∧ IsMetric e ∧ StrongerDistance e d ∧ ¬ IsMetric d := by
  refine ⟨_,_,example_2_2_2 Bool,example_2_2_1 Bool, ?_, fun separated => ?_⟩
  · exact (discreteTopologyFormula Bool).le.trans bot_le
  · exact lt_irrefl _ (separated.2 true false (by decide))
abbrev StrongerMetricDoesNotSeparateOriginal := problem_2_3_5

theorem problem_2_3_6 [PseudoMetricSpace X] (x : X) (r : ℝ) : IsClosed (closedBall x r) :=
  isClosed_closedBall
abbrev DiscsClosed := @problem_2_3_6

theorem problem_2_3_101 :
    letI := discreteSpace Bool
    (closedBall true 1).Nonempty ∧ IsOpen (closedBall true 1) := by
  letI := discreteSpace Bool
  rw [problem_2_2_5_b (X := Bool) (fun _ _ => rfl) true]
  exact ⟨univ_nonempty,isOpen_univ⟩
abbrev NonemptyOpenDisc := problem_2_3_101

end Wilansky.TopologyForAnalysis.Chapter02
