import OSearcoid.MetricSpaces.Chapter04.Density
import OSearcoid.MetricSpaces.Chapter01.Questions

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter04

open Set Metric Chapter01 Chapter02 Chapter03

variable {X : Type*} {d e : X → X → ℝ}

def definition_4_3_1 (space : MetricSpace X) : Set (Set X) :=
  letI := space
  {U | IsOpen U}
abbrev MetricTopology {X : Type*} := @definition_4_3_1 X

def p078_l14 (first second : MetricSpace X) : Prop :=
  MetricTopology first = MetricTopology second
abbrev TopologicallyEquivalent {X : Type*} := @p078_l14 X

def underlyingTopology (space : MetricSpace X) : TopologicalSpace X :=
  letI := space
  inferInstance

theorem p071_l24 {first second : MetricSpace X} (sameOpens : TopologicallyEquivalent first second)
    (property : TopologicalSpace X → Prop) :
    property (underlyingTopology first) ↔ property (underlyingTopology second) := by
  have same : underlyingTopology first = underlyingTopology second :=
    TopologicalSpace.ext (by ext U; exact Set.ext_iff.mp sameOpens U)
  rw [same]
abbrev AllTopologicalPropertiesDependOnlyOnOpenSets := @p071_l24

section Families
variable [MetricSpace X] {C : Set (Set X)}

theorem theorem_4_3_2_i (_members : C.Nonempty) (closed : ∀ A ∈ C, IsClosed A) :
    IsClosed (⋂₀ C) := isClosed_sInter closed
abbrev ArbitraryClosedIntersections := @theorem_4_3_2_i

theorem theorem_4_3_2_ii (_members : C.Nonempty) (finite : C.Finite)
    (closed : ∀ A ∈ C, IsClosed A) : IsClosed (⋃₀ C) := by
  rw [sUnion_eq_biUnion]
  exact finite.isClosed_biUnion closed
abbrev FiniteClosedUnions := @theorem_4_3_2_ii

theorem theorem_4_3_2_iii (_members : C.Nonempty) (opened : ∀ A ∈ C, IsOpen A) :
    IsOpen (⋃₀ C) := isOpen_sUnion opened
abbrev ArbitraryOpenUnions := @theorem_4_3_2_iii

theorem theorem_4_3_2_iv (_members : C.Nonempty) (finite : C.Finite)
    (opened : ∀ A ∈ C, IsOpen A) : IsOpen (⋂₀ C) := finite.isOpen_sInter opened
abbrev FiniteOpenIntersections := @theorem_4_3_2_iv

theorem p077_l41 :
    (∃ C : Set (Set ℝ), C.Infinite ∧ (∀ A ∈ C, IsClosed A) ∧ IsClosed (⋃₀ C)) ∧
    (∃ C : Set (Set ℝ), C.Infinite ∧ (∀ A ∈ C, IsOpen A) ∧ IsOpen (⋂₀ C)) := by
  have injective : Function.Injective (fun x : ℝ => ({x} : Set ℝ)) :=
    fun _ _ equal => singleton_eq_singleton_iff.mp equal
  constructor
  · refine ⟨_, infinite_range_of_injective injective, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩; exact isClosed_singleton
    have all : ⋃₀ range (fun x : ℝ => ({x} : Set ℝ)) = univ :=
      eq_univ_of_forall fun x => mem_sUnion.mpr ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [all]; exact isClosed_univ
  have opposite : Function.Injective (fun x : ℝ => ({x} : Set ℝ)ᶜ) :=
    fun _ _ equal => injective (compl_injective equal)
  refine ⟨_, infinite_range_of_injective opposite, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩; exact isClosed_singleton.isOpen_compl
  have none : ⋂₀ range (fun x : ℝ => ({x} : Set ℝ)ᶜ) = ∅ :=
    eq_empty_of_forall_notMem fun x member => mem_sInter.mp member _ ⟨x, rfl⟩ rfl
  rw [none]; exact isOpen_empty
abbrev InfiniteFamiliesCanPreserveBothOperations := p077_l41

def terminalIntervals := (fun r : ℝ => Icc r 1) '' Ioo 0 1

theorem question_4_3_3_union :
    terminalIntervals.Infinite ∧ (∀ A ∈ terminalIntervals, IsClosed A) ∧
    ⋃₀ terminalIntervals = Ioc 0 1 ∧ ¬ IsClosed (⋃₀ terminalIntervals) := by
  have closed : ∀ A ∈ terminalIntervals, IsClosed A := by
    rintro _ ⟨r, _, rfl⟩; exact isClosed_Icc
  have union : ⋃₀ terminalIntervals = Ioc 0 1 := by
    ext x
    constructor
    · intro member
      obtain ⟨_, ⟨r, radius, rfl⟩, lower, upper⟩ := mem_sUnion.mp member
      exact ⟨radius.1.trans_le lower, upper⟩
    rintro ⟨above, below⟩
    exact mem_sUnion.mpr ⟨_, ⟨x/2, ⟨half_pos above, (half_lt_self above).trans_le below⟩, rfl⟩,
      (half_lt_self above).le, below⟩
  have notClosed : ¬ IsClosed (⋃₀ terminalIntervals) := by
    rw [union]; exact (example_4_1_9 zero_lt_one).2.2.2.2.2.2.2.2.2.2
  exact ⟨fun finite => notClosed (theorem_4_3_2_ii ⟨_, 1/2, by norm_num, rfl⟩ finite closed),
    closed, union, notClosed⟩
abbrev ClosedTerminalIntervalsLoseLeftEndpoint := question_4_3_3_union

theorem question_4_3_3_inter :
    let C := symmetricIntervals (Ioi 0)
    C.Infinite ∧ (∀ A ∈ C, IsOpen A) ∧ ⋂₀ C = {0} ∧ IsClosed (⋂₀ C) ∧ ¬ IsOpen (⋂₀ C) := by
  intro C
  have opened : ∀ A ∈ C, IsOpen A := by
    rintro _ ⟨r, _, rfl⟩; exact isOpen_Ioo
  have intersection : ⋂₀ C = {0} := intersectSymmetric (Subset.refl _) (fun _ h => h.1)
  have notOpen : ¬ IsOpen (⋂₀ C) := by
    rw [intersection, ← interior_eq_iff_isOpen, interior_singleton]
    simp
  exact ⟨fun finite => notOpen (theorem_4_3_2_iv ⟨_, 1, mem_Ioi.mpr zero_lt_one, rfl⟩ finite opened),
    opened, intersection, by rw [intersection]; exact isClosed_singleton, notOpen⟩
abbrev ShrinkingOpenIntervalsLoseOpenness := question_4_3_3_inter

theorem question_4_3_4 (S : Set ℝ) :
    IsOpen S ↔ S = ⋃₀ {I | ∃ a b : ℝ, a < b ∧ I = Ioo a b ∧ I ⊆ S} := by
  constructor
  · intro opened
    apply Subset.antisymm
    · intro x member
      obtain ⟨a, b, inside, subset⟩ := mem_nhds_iff_exists_Ioo_subset.mp (opened.mem_nhds member)
      exact mem_sUnion.mpr ⟨_, ⟨a, b, inside.1.trans inside.2, rfl, subset⟩, inside⟩
    exact sUnion_subset fun _ ⟨_, _, _, _, subset⟩ => subset
  intro cover
  rw [cover]
  apply isOpen_sUnion
  rintro _ ⟨a, b, _, rfl, _⟩
  exact isOpen_Ioo
abbrev RealOpenSetsAreUnionsOfBoundedOpenIntervals := question_4_3_4

end Families

theorem metricOpensCriterion (space : MetricSpace X) (U : Set X) :
    U ∈ MetricTopology space ↔
      ∀ x ∈ U, ∃ r : ℝ, 0 < r ∧ ∀ y, @dist X space.toDist y x < r → y ∈ U := by
  letI := space
  change IsOpen U ↔ _
  rw [Metric.isOpen_iff]
  rfl

theorem opensTransfer (first second : MetricSpace X)
    (control : ∀ r : ℝ, 0 < r → ∃ s : ℝ, 0 < s ∧
      ∀ x y, @dist X second.toDist x y < s → @dist X first.toDist x y < r) :
    MetricTopology first ⊆ MetricTopology second := by
  intro U opened
  apply (metricOpensCriterion second _).mpr
  intro x inside
  obtain ⟨r, positive, ballInside⟩ := (metricOpensCriterion first _).mp opened x inside
  obtain ⟨s, small, shrinks⟩ := control r positive
  exact ⟨s, small, fun y near => ballInside y (shrinks y x near)⟩

theorem scalePreservesTopology [MetricSpace X] {c : ℝ} (positive : 0 < c) :
    TopologicallyEquivalent (scaleMetric (metricDist X) positive).toSpace
      (inferInstance : MetricSpace X) := by
  apply Subset.antisymm
  · apply opensTransfer
    intro r above
    refine ⟨r / c, div_pos above positive, fun x y near => ?_⟩
    change c * dist x y < r
    rw [mul_comm]
    exact (lt_div_iff₀ positive).mp near
  apply opensTransfer
  intro r above
  refine ⟨c * r, mul_pos positive above, fun x y near => ?_⟩
  exact (mul_lt_mul_iff_right₀ positive).mp near

theorem exercise_4_11 (space : MetricSpace X) :
    letI := space
    TopologicallyEquivalent (exercise_1_11 (metricDist X)).toSpace space := by
  letI := space
  apply Subset.antisymm
  · apply opensTransfer
    intro r positive
    refine ⟨r, positive, fun x y near => ?_⟩
    change dist x y / (1 + dist x y) < r
    exact (div_le_self dist_nonneg (le_add_of_nonneg_right dist_nonneg)).trans_lt near
  apply opensTransfer
  intro r positive
  refine ⟨r / (1 + r), by positivity, fun x y near => ?_⟩
  change dist x y / (1 + dist x y) < r / (1 + r) at near
  rw [div_lt_div_iff₀ (by linarith [dist_nonneg (x := x) (y := y)]) (by positivity)] at near
  change dist x y < r
  linarith
abbrev CompressedDistancePreservesOpenSets := @exercise_4_11

theorem question_4_3_5_half [Nontrivial X] (space : MetricSpace X) :
    letI := space
    let half := scaleMetric (metricDist X) (show (0 : ℝ) < 1/2 by norm_num)
    TopologicallyEquivalent half.toSpace space ∧
      (fun x y : X => (1/2 : ℝ) * dist x y) ≠ dist := by
  letI := space
  exact ⟨scalePreservesTopology (X := X) (show (0 : ℝ) < 1/2 by norm_num),
    (p023_l16 (metricDist X) (show (0 : ℝ) < 1/2 by norm_num) (by norm_num)).2⟩
abbrev HalvingMetricDefeatsReconstruction := @question_4_3_5_half

theorem p078_l11 [Subsingleton X] (first : IsMetric d) (second : IsMetric e) : d = e := by
  funext x y
  exact ((first.zero x y).mpr (Subsingleton.elim x y)).trans
    ((second.zero x y).mpr (Subsingleton.elim x y)).symm
abbrev AtMostOnePointDeterminesTheMetric := @p078_l11

theorem question_4_3_5_compressed [MetricSpace X] [Nontrivial X] :
    (fun x y : X => dist x y / (1 + dist x y)) ≠ dist := by
  obtain ⟨x, y, different⟩ := exists_pair_ne X
  have positive := dist_pos.mpr different
  intro same
  have equal : dist x y / (1 + dist x y) = dist x y := congrFun (congrFun same x) y
  rw [div_eq_iff (by positivity)] at equal
  nlinarith
abbrev CompressionChangesEveryNontrivialMetric := @question_4_3_5_compressed

theorem p078_l13 : ∃ X : Type, ∃ space : MetricSpace X, Nontrivial X ∧
    (letI := space
     ∀ x y : X, dist x y / (1 + dist x y) = dist x y / 2) := by
  classical
  refine ⟨Bool, (example_1_1_7 Bool).toSpace, inferInstance, ?_⟩
  intro x y
  change discrete x y / (1 + discrete x y) = discrete x y / 2
  by_cases same : x = y <;> norm_num [discrete, same]
abbrev HalfAndCompressionMayCoincide := p078_l13

end OSearcoid.MetricSpaces.Chapter04
