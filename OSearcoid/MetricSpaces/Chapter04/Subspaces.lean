import OSearcoid.MetricSpaces.Chapter04.Topologies

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter04

open Set Metric Chapter02 Chapter03

variable {X : Type*} [MetricSpace X] {Z S : Set X}

-- The trace is on the subspace, `V ∩ Z`, because of Errata OSearcoid-047.
theorem theorem_4_4_1 (Z : Set X) (V : Set Z) :
    IsOpen V ↔ ∃ U : Set X, IsOpen U ∧ Subtype.val ⁻¹' U = V :=
  Topology.IsInducing.subtypeVal.isOpen_iff
abbrev RelativeOpensAreAmbientTraces := @theorem_4_4_1

theorem p079_l36 (V : Set Z) (opened : IsOpen V) :
    interior (Zᶜ ∪ Subtype.val '' V) ∩ Z = Subtype.val '' V := by
  obtain ⟨U, ambient, rfl⟩ := (theorem_4_4_1 Z V).mp opened
  rw [Subtype.image_preimage_val]
  have contains : U ⊆ Zᶜ ∪ Z ∩ U := by tauto_set
  have lower := interior_maximal contains ambient
  have upper : interior (Zᶜ ∪ Z ∩ U) ⊆ Zᶜ ∪ Z ∩ U := interior_subset
  tauto_set
abbrev CanonicalAmbientOpenRepresentative := @p079_l36

theorem p079_l45 :
    IsOpen {z : closedBall (0 : ℂ) 1 | ‖z.val - (1 + Complex.I)‖ < 3/4} := by
  refine (theorem_4_4_1 _ _).mpr ⟨ball (1 + Complex.I) (3/4), isOpen_ball, ?_⟩
  ext z; simp [Metric.mem_ball, dist_eq_norm]
abbrev OffsetDiskCutsRelativeOpenLens := p079_l45

def opensLift (Z : Set X) := ∀ V : Set Z, IsOpen V → IsOpen (Subtype.val '' V)
def closedLift (Z : Set X) := ∀ F : Set Z, IsClosed F → IsClosed (Subtype.val '' F)

theorem corollary_4_4_2 (Z : Set X) : opensLift Z ↔ IsOpen Z := by
  refine ⟨fun lift => ?_, fun opened => opened.isOpenMap_subtype_val⟩
  simpa using lift univ isOpen_univ
abbrev AllRelativeOpensLiftExactlyForOpenSubspaces := @corollary_4_4_2

theorem example_4_4_3_trace (S : Set ℝ) :
    IsOpen S ↔ ∃ U : Set ℂ, IsOpen U ∧ Complex.ofReal ⁻¹' U = S :=
  Complex.isometry_ofReal.isEmbedding.isInducing.isOpen_iff
abbrev RealOpensAreComplexTraces := example_4_4_3_trace

theorem example_4_4_3_failure {S : Set ℝ} (_opened : IsOpen S) (inhabited : S.Nonempty) :
    ¬ IsOpen (Complex.ofReal '' S) := by
  intro opened
  have flat : Complex.ofReal '' S ⊆ Complex.im ⁻¹' {0} := by
    rintro _ ⟨x, _, rfl⟩; exact Complex.ofReal_im x
  have inside := interior_maximal flat opened
  rw [Complex.interior_preimage_im, interior_singleton, preimage_empty] at inside
  exact (inhabited.image _).ne_empty (eq_empty_of_subset_empty inside)
abbrev NonemptyRealOpensAreNotComplexOpen := @example_4_4_3_failure

theorem note_4_4_4 (x : Z) (A : Set Z) :
    PointDistance x A = PointDistance x.val (Subtype.val '' A) :=
  (infEDist_image isometry_subtype_coe).symm
abbrev SubspaceAndAmbientPointDistanceAgree := @note_4_4_4

theorem exercise_4_5 (Z : Set X) (F : Set Z) :
    IsClosed F ↔ ∃ K : Set X, IsClosed K ∧ Subtype.val ⁻¹' K = F :=
  Topology.IsInducing.subtypeVal.isClosed_iff
abbrev RelativeClosedSetsAreAmbientTraces := @exercise_4_5

theorem exercise_4_6 (Z : Set X) : closedLift Z ↔ IsClosed Z := by
  refine ⟨fun lift => ?_, fun closed => closed.isClosedMap_subtype_val⟩
  simpa using lift univ isClosed_univ
abbrev RelativeClosedSetsLiftExactlyForClosedSubspaces := @exercise_4_6

theorem exercise_4_7 (Z : Set X) : opensLift Z ∧ closedLift Z ↔ Boundary Z = ∅ := by
  rw [corollary_4_4_2, exercise_4_6, exercise_4_1]
abbrev BothFamiliesLiftExactlyForEmptyBoundary := @exercise_4_7

theorem exercise_4_8 : IsClosed (Icc (0 : ℚ) 1) := isClosed_Icc
abbrev RationalUnitIntervalRelativelyClosed := exercise_4_8

theorem exercise_4_10 :
    opensLift (Ioi (0 : ℝ)) ∧ ¬ closedLift (Ioi (0 : ℝ)) := by
  rw [corollary_4_4_2, exercise_4_6]
  refine ⟨isOpen_Ioi, fun closed => ?_⟩
  have boundary : (0 : ℝ) ∈ frontier (Ioi 0) := by rw [frontier_Ioi]; rfl
  exact lt_irrefl (0 : ℝ) (mem_Ioi.mp (closed.frontier_subset boundary))
abbrev PositiveRayLiftsOpensButNotClosedSets := exercise_4_10

theorem p298_l30 :
    IsClosed (Subtype.val ⁻¹' Ioc (0 : ℝ) 1 : Set (Ioi (0 : ℝ))) ∧
      ¬ IsClosed (Ioc (0 : ℝ) 1) := by
  refine ⟨(exercise_4_5 _ _).mpr ⟨Iic 1, isClosed_Iic, ?_⟩,
    (example_4_1_9 zero_lt_one).2.2.2.2.2.2.2.2.2.2⟩
  ext x
  exact ⟨fun upper => ⟨x.property, upper⟩, fun member => member.2⟩
abbrev HalfOpenIntervalClosedOnlyInPositiveRay := p298_l30

def intoLarger (included : S ⊆ Z) (x : S) : Z := ⟨x.val, included x.property⟩

theorem p298_l40 (included : S ⊆ Z) (U : Set X) :
    intoLarger included ⁻¹' (Subtype.val ⁻¹' U : Set Z) = (Subtype.val ⁻¹' U : Set S) := rfl
abbrev RestrictingTwiceGivesDirectTrace := @p298_l40

theorem p298_l43_counterexample :
    let Z : Set ℝ := {0}
    IsOpen (univ : Set Z) ∧ ¬ ∃ V : Set ℝ, IsOpen V ∧
      Subtype.val '' (univ : Set Z) = V ∩ univ := by
  intro Z
  refine ⟨isOpen_univ, ?_⟩
  rintro ⟨V, opened, equality⟩
  have same : ({0} : Set ℝ) = V := by simpa [Z] using equality
  rw [← same, ← interior_eq_iff_isOpen, interior_singleton] at opened
  simp at opened
abbrev AmbientIntersectionCannotReplaceRelativeTrace := p298_l43_counterexample

theorem exercise_4_13 (included : S ⊆ Z) (V : Set S) :
    IsOpen V ↔ ∃ U : Set Z, IsOpen U ∧ intoLarger included ⁻¹' U = V := by
  constructor
  · intro opened
    obtain ⟨U, ambient, rfl⟩ := (theorem_4_4_1 S V).mp opened
    exact ⟨_, ambient.preimage continuous_subtype_val, p298_l40 included U⟩
  rintro ⟨U, opened, rfl⟩
  obtain ⟨W, ambient, rfl⟩ := (theorem_4_4_1 Z U).mp opened
  rw [p298_l40]
  exact ambient.preimage continuous_subtype_val
abbrev IntermediateSubspaceDoesNotChangeTopology := @exercise_4_13

end OSearcoid.MetricSpaces.Chapter04
