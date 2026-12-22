import OSearcoid.MetricSpaces.Chapter03.Components

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter03

open Set Metric

variable {X : Type*} [MetricSpace X] {S : Set X}

theorem p060_l23_axis :
    Boundary (Complex.reProdIm univ {0}) = Complex.reProdIm univ {0} := by
  rw [Boundary, frontier, Complex.closure_reProdIm, Complex.interior_reProdIm,
    closure_univ, isClosed_singleton.closure_eq, interior_singleton]
  simp [Complex.reProdIm]
abbrev RealAxisEqualsBoundary := p060_l23_axis

theorem p060_l23_circle :
    Boundary (sphere (0 : ℂ) 1) = sphere 0 1 ∧
    Boundary (Boundary (closedBall (0 : ℂ) 1)) = Boundary (closedBall 0 1) := by
  have fixed : Boundary (Boundary (closedBall (0 : ℂ) 1)) = Boundary (closedBall 0 1) := by
    rw [Boundary, Boundary, isClosed_frontier.frontier_eq,
      interior_frontier isClosed_closedBall, sdiff_empty]
  exact ⟨by simpa only [Boundary, frontier_closedBall _ one_ne_zero] using fixed, fixed⟩
abbrev CircleAndDiscBoundaryFixedPoints := p060_l23_circle

theorem p060_l25 :
    Boundary (Boundary rationalLine) = ∅ ∧ Boundary (Boundary rationalLine) ≠ Boundary rationalLine := by
  rw [example_3_2_4.1, Boundary, frontier_univ]
  exact ⟨rfl, Set.empty_ne_univ⟩
abbrev BoundaryIterationCanShrink := p060_l25

theorem theorem_3_3_6 (S : Set X) : Boundary (Boundary S) ⊆ Boundary S :=
  isClosed_frontier.frontier_subset
abbrev IteratedBoundaryInclusion := @theorem_3_3_6

theorem theorem_3_4_1 {Z : Set X} (included : S ⊆ Z) :
    Subtype.val '' Boundary (Subtype.val ⁻¹' S : Set Z) ⊆ Boundary S := by
  rintro _ ⟨z, edge, rfl⟩
  exact continuous_subtype_val.frontier_preimage_subset S edge
abbrev RelativeBoundaryMapsToAmbient := @theorem_3_4_1

theorem example_3_4_2_inside :
    let added := Boundary (Complex.reProdIm (Ioc 7 17) {0}) \
      Complex.reProdIm (Boundary (Ioc 7 17)) {0}
    added.Nonempty ∧ added ⊆ Complex.reProdIm univ {0} := by
  dsimp only
  rw [example_3_1_5_complex, example_3_1_5_real.1]
  exact ⟨⟨10, by norm_num [Complex.reProdIm]⟩, fun _ member => ⟨mem_univ _, member.1.2⟩⟩
abbrev ExtraBoundaryConfinedToLine := example_3_4_2_inside

theorem example_3_4_2_mixed :
    Boundary (univ : Set ℚ) = ∅ ∧ Boundary rationalLine = univ ∧
    (Boundary rationalLine ∩ rationalLine).Nonempty ∧
      (Boundary rationalLine \ rationalLine).Nonempty := by
  rw [example_3_2_4.1]
  obtain ⟨x, irrational⟩ := dense_irrational.nonempty
  exact ⟨frontier_univ, rfl, ⟨0, mem_univ _, 0, by simp⟩, ⟨x, mem_univ _, irrational⟩⟩
abbrev ExtraBoundaryOnBothSides := example_3_4_2_mixed

theorem example_3_4_2_outside :
    Boundary (univ : Set (Ioo (0:ℝ) 1)) = ∅ ∧
    Boundary (Ioo (0:ℝ) 1) = {0,1} ∧ Disjoint (Boundary (Ioo (0:ℝ) 1)) (Ioo 0 1) :=
  ⟨frontier_univ, frontier_Ioo zero_lt_one, disjoint_frontier_iff_isOpen.mpr isOpen_Ioo⟩
abbrev ExtraBoundaryOffInterval := example_3_4_2_outside

variable {family : Set (Set X)}

theorem theorem_3_5_1_i (_inhabited : family.Nonempty) (finite : family.Finite) :
    Boundary (⋃₀ family) ⊆ ⋃ A ∈ family, Boundary A := by
  intro x edge
  obtain ⟨near, notInside⟩ := edge
  rw [finite.closure_sUnion] at near
  obtain ⟨A, belongs, limit⟩ := mem_iUnion₂.mp near
  exact mem_iUnion₂.mpr ⟨A, belongs, limit,
    fun core => notInside (interior_mono (subset_sUnion_of_mem belongs) core)⟩
abbrev FiniteUnionBoundaryBound := @theorem_3_5_1_i

theorem theorem_3_5_1_ii (_inhabited : family.Nonempty) (finite : family.Finite) :
    Boundary (⋂₀ family) ⊆ ⋃ A ∈ family, Boundary A := by
  intro x edge
  obtain ⟨near, notInside⟩ := edge
  rw [finite.interior_sInter] at notInside
  by_contra missing
  apply notInside
  exact mem_iInter₂.mpr fun A belongs => by
    by_contra omitted
    exact missing (mem_iUnion₂.mpr ⟨A, belongs,
      closure_mono (sInter_subset_of_mem belongs) near, omitted⟩)
abbrev FiniteIntersectionBoundaryBound := @theorem_3_5_1_ii

def rightIntervals := (fun r : ℝ => Ioo r 1) '' Ioo 0 1
def symmetricIntervals (radii : Set ℝ) := (fun r : ℝ => Ioo (-r) r) '' radii

theorem unionRightIntervals : ⋃₀ rightIntervals = Ioo 0 1 := by
  ext x
  constructor
  · intro member
    obtain ⟨_, ⟨r, radius, rfl⟩, lower, upper⟩ := mem_sUnion.mp member
    exact ⟨radius.1.trans lower, upper⟩
  intro member
  exact mem_sUnion.mpr ⟨_, ⟨x/2, ⟨half_pos member.1, (half_lt_self member.1).trans member.2⟩,
    rfl⟩, half_lt_self member.1, member.2⟩

theorem intersectSymmetric {radii : Set ℝ} (positive : radii ⊆ Ioi 0)
    (small : Ioo 0 1 ⊆ radii) : ⋂₀ symmetricIntervals radii = {0} := by
  ext x
  constructor
  · intro member
    by_contra nonzero
    have size := abs_pos.mpr (show x ≠ 0 from nonzero)
    let r := min (1/2) (|x|/2)
    have allowed : r ∈ radii := small ⟨lt_min (by norm_num) (half_pos size),
      (min_le_left _ _).trans_lt (by norm_num)⟩
    have inside : x ∈ Ioo (-r) r := mem_sInter.mp member _ ⟨r, allowed, rfl⟩
    exact (abs_lt.mpr inside).not_ge ((min_le_right _ _).trans (half_lt_self size).le : r ≤ |x|)
  intro zero
  rw [mem_singleton_iff] at zero
  subst x
  apply mem_sInter.mpr
  rintro _ ⟨r, allowed, rfl⟩
  exact ⟨neg_lt_zero.mpr (positive allowed), positive allowed⟩

theorem example_3_5_2_union :
    (0 : ℝ) ∈ Boundary (⋃₀ rightIntervals) ∧ ∀ A ∈ rightIntervals, (0:ℝ) ∉ Boundary A := by
  rw [unionRightIntervals, exercise_3_1 zero_lt_one]
  refine ⟨by simp, ?_⟩
  rintro _ ⟨r, radius, rfl⟩
  simp [exercise_3_1 radius.2, radius.1.ne]
abbrev InfiniteUnionCreatesEndpoint := example_3_5_2_union

theorem example_3_5_2_inter :
    (0:ℝ) ∈ Boundary (⋂₀ symmetricIntervals (Ioi 0)) ∧
    ∀ A ∈ symmetricIntervals (Ioi 0), (0:ℝ) ∉ Boundary A := by
  rw [intersectSymmetric (Subset.refl _) (fun _ h => h.1), Boundary,
    isClosed_singleton.frontier_eq, interior_singleton]
  refine ⟨by simp, ?_⟩
  rintro _ ⟨r, positive, rfl⟩
  exact (mem_interior_iff_notMem_frontier
    (show (0:ℝ) ∈ Ioo (-r) r from ⟨neg_lt_zero.mpr positive, positive⟩)).mp
    (by rw [isOpen_Ioo.interior_eq]; exact ⟨neg_lt_zero.mpr positive, positive⟩)
abbrev InfiniteIntersectionCreatesPoint := example_3_5_2_inter

private theorem adjoinClosedSegment {A : Set ℝ} (full : Boundary A = univ) :
    Boundary (A ∪ Icc 0 1) = (Ioo 0 1)ᶜ := by
  unfold Boundary at full
  have dense : closure A = univ := by rw [closure_eq_self_union_frontier, full]; simp
  have thin : interior A = ∅ := by rw [← self_sdiff_frontier, full]; simp
  rw [Boundary, frontier, closure_union, dense, univ_union, union_comm A,
    interior_union_isClosed_of_interior_empty isClosed_Icc thin, interior_Icc, ← compl_eq_univ_sdiff]

theorem question_3_5_3_add :
    Icc 0 1 ⊆ Boundary rationalLine ∧ Boundary (rationalLine ∪ Icc 0 1) = (Ioo 0 1)ᶜ ∧
    Boundary (rationalLine ∪ Icc 0 1) ≠ Boundary rationalLine := by
  have formula := adjoinClosedSegment example_3_2_4.1
  rw [formula, example_3_2_4.1]
  exact ⟨subset_univ _, rfl, fun equal => (show (1/2:ℝ) ∈ (Ioo 0 1)ᶜ by rw [equal]; trivial)
    (by norm_num)⟩
abbrev AdjoiningBoundaryChangesBoundary := question_3_5_3_add

theorem question_3_5_3_remove :
    Boundary (rationalLine \ Icc 0 1) = (Ioo 0 1)ᶜ ∧
    Boundary (rationalLine \ Icc 0 1) ≠ Boundary rationalLine := by
  have formula : Boundary (rationalLine \ Icc 0 1) = (Ioo 0 1)ᶜ := by
    rw [theorem_3_1_2, sdiff_eq, compl_inter, compl_compl]
    exact adjoinClosedSegment example_3_2_4.2.1
  exact ⟨formula, fun same => question_3_5_3_add.2.2
    (question_3_5_3_add.2.1.trans (formula.symm.trans same))⟩
abbrev RemovingBoundaryChangesBoundary := question_3_5_3_remove

end OSearcoid.MetricSpaces.Chapter03
