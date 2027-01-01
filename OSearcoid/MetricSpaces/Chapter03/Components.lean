import OSearcoid.MetricSpaces.Chapter03.Boundary
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter03

open Set Metric Chapter01 Chapter02
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

def TrivialBoundaries (X : Type*) [MetricSpace X] :=
  ∀ S : Set X, Boundary S = ∅ → S = ∅ ∨ S = univ

theorem p056_l26 (X : Type*) [MetricSpace X] : TrivialBoundaries X ↔ PreconnectedSpace X := by
  simp only [TrivialBoundaries, Boundary, preconnectedSpace_iff_clopen, isClopen_iff_frontier_eq_empty]
abbrev ConnectedByBoundaryCriterion := @p056_l26

theorem theorem_3_2_1 (X : Type*) [MetricSpace X] :
    Boundary (∅ : Set X) = ∅ ∧ Boundary (univ : Set X) = ∅ :=
  ⟨frontier_empty, frontier_univ⟩
abbrev EmptyAndUniversalBoundaries := @theorem_3_2_1

theorem question_3_2_2_connected :
    TrivialBoundaries ℝ ∧ TrivialBoundaries ℂ ∧ TrivialBoundaries (Euclidean 3) :=
  ⟨(p056_l26 _).mpr inferInstance, (p056_l26 _).mpr inferInstance,
    (p056_l26 _).mpr inferInstance⟩
abbrev LinePlaneAndThreeSpaceConnected := question_3_2_2_connected

abbrev OpenPieces := (Ioo (0 : ℝ) 1 ∪ Ioo 7 8 : Set ℝ)
abbrev ClosedPieces := (Icc (0 : ℝ) 1 ∪ Icc 7 8 : Set ℝ)

theorem question_3_2_2_split :
    Boundary (Subtype.val ⁻¹' Ioo 0 1 : Set OpenPieces) = ∅ ∧
    Boundary (Subtype.val ⁻¹' Ioo 7 8 : Set OpenPieces) = ∅ ∧ ¬TrivialBoundaries OpenPieces := by
  let left : Set OpenPieces := Subtype.val ⁻¹' Ioo 0 1
  let right : Set OpenPieces := Subtype.val ⁻¹' Ioo 7 8
  have opposite : right = leftᶜ := by
    ext x
    have either := x.property
    simp only [OpenPieces, mem_union, mem_Ioo] at either
    simp only [left, right, mem_preimage, mem_compl_iff, mem_Ioo]
    grind
  have clopen : IsClopen left :=
    ⟨isOpen_compl_iff.mp (opposite ▸ (isOpen_Ioo.preimage continuous_subtype_val :
      IsOpen right)), isOpen_Ioo.preimage continuous_subtype_val⟩
  have other : Boundary right = ∅ := by rw [opposite, Boundary, frontier_compl, clopen.frontier_eq]
  refine ⟨clopen.frontier_eq, other, fun trivial => ?_⟩
  rcases trivial left clopen.frontier_eq with empty | full
  · have inside : (⟨1/2, by norm_num [OpenPieces]⟩ : OpenPieces) ∈ left := by norm_num [left]
    rw [empty] at inside
    exact inside
  · have outside : (⟨15/2, by norm_num [OpenPieces]⟩ : OpenPieces) ∉ left := by norm_num [left]
    exact outside (full.symm ▸ mem_univ _)
abbrev TwoOpenPiecesDisconnect := question_3_2_2_split

theorem question_3_2_3_closed :
    Boundary (Subtype.val ⁻¹' Icc 0 1 : Set ClosedPieces) = ∅ ∧
    Boundary (Subtype.val ⁻¹' Icc 7 8 : Set ClosedPieces) = ∅ := by
  let left : Set ClosedPieces := Subtype.val ⁻¹' Icc 0 1
  let right : Set ClosedPieces := Subtype.val ⁻¹' Icc 7 8
  have opposite : right = leftᶜ := by
    ext x
    have either := x.property
    simp only [ClosedPieces, mem_union, mem_Icc] at either
    simp only [left, right, mem_preimage, mem_compl_iff, mem_Icc]
    grind
  have clopen : IsClopen left := ⟨isClosed_Icc.preimage continuous_subtype_val,
    isClosed_compl_iff.mp (opposite ▸ (isClosed_Icc.preimage continuous_subtype_val :
      IsClosed right))⟩
  exact ⟨clopen.frontier_eq, (congrArg frontier opposite).trans clopen.compl.frontier_eq⟩
abbrev ClosedPiecesHaveNoRelativeBoundary := question_3_2_3_closed

theorem p057_l22 :
    (∀ x : ClosedPieces, x.val ∈ Icc 0 1 →
      ENNReal.ofReal 6 ≤ PointDistance x (Subtype.val ⁻¹' Icc 7 8)) ∧
    (∀ x : ClosedPieces, x.val ∈ Icc 7 8 →
      ENNReal.ofReal 6 ≤ PointDistance x (Subtype.val ⁻¹' Icc 0 1)) := by
  constructor <;> intro x inside <;> apply le_infEDist.mpr <;> intro y other <;>
    rw [edist_dist] <;> apply ENNReal.ofReal_le_ofReal <;>
    change (6 : ℝ) ≤ dist x.val y.val <;> rw [Real.dist_eq, abs_eq_max_neg, le_max_iff] <;>
    simp only [mem_preimage, mem_Icc] at inside other <;> grind
abbrev ClosedPiecesSixApart := p057_l22

theorem relativeClosure {S Z : Set X} (included : S ⊆ Z) :
    closure (Subtype.val ⁻¹' S : Set Z) = Subtype.val ⁻¹' closure S := by
  ext z
  rw [mem_preimage, closure_subtype, image_preimage_eq_of_subset
    (show S ⊆ range (Subtype.val : Z → X) from fun x member => ⟨⟨x, included member⟩, rfl⟩)]

private theorem relativeEndpoints {Z : Set ℝ} {a b : ℝ} (order : a < b)
    (included : Ioo a b ⊆ Z) :
    Boundary (Subtype.val ⁻¹' Ioo a b : Set Z) = Subtype.val ⁻¹' {a, b} := by
  rw [Boundary, (isOpen_Ioo.preimage continuous_subtype_val).frontier_eq,
    relativeClosure included, ← preimage_sdiff, ← isOpen_Ioo.frontier_eq, frontier_Ioo order]

theorem question_3_2_3_open :
    Boundary (Subtype.val ⁻¹' Ioo 0 1 : Set ClosedPieces) = Subtype.val ⁻¹' {0, 1} ∧
    Boundary (Subtype.val ⁻¹' Ioo 7 8 : Set ClosedPieces) = Subtype.val ⁻¹' {7, 8} :=
  ⟨relativeEndpoints (by norm_num) (fun _ member => Or.inl (Ioo_subset_Icc_self member)),
    relativeEndpoints (by norm_num) (fun _ member => Or.inr (Ioo_subset_Icc_self member))⟩
abbrev OpenPartsRecoverBothEndpoints := question_3_2_3_open

abbrev rationalLine := range ((↑) : ℚ → ℝ)

theorem example_3_2_4 :
    Boundary rationalLine = univ ∧ Boundary rationalLineᶜ = univ ∧
    Boundary (univ : Set ℝ) ⊂ Boundary rationalLine := by
  have full : Boundary rationalLine = univ :=
    eq_univ_of_forall fun x => (definition_3_1_1 x _).mpr (example_2_2_3 x)
  exact ⟨full, (frontier_compl _).trans full, by rw [full, Boundary, frontier_univ]; simp⟩
abbrev DenseOppositeSidesReverseBoundaryInclusion := example_3_2_4

theorem p057_l36 {S : Set X} :
    (Boundary S = ∅ → Boundary S ⊆ S) ∧ (Boundary S ⊆ S ↔ IsClosed S) :=
  ⟨fun empty => empty.subset.trans (empty_subset _), frontier_subset_iff_isClosed⟩
abbrev ClosedByBoundaryInclusion := @p057_l36

theorem theorem_3_3_1 {F : Set X} (finite : F.Finite) : Boundary F ⊆ F :=
  finite.isClosed.frontier_subset
abbrev FiniteSetContainsItsBoundary := @theorem_3_3_1

theorem p058_l08_counterexample :
    (∅ : Set ℝ).Finite ∧ (∅ : Set ℝ) ≠ univ ∧
    ¬∃ w ∈ (∅ : Set ℝ), PointDistance (0:ℝ) ∅ = edist (0:ℝ) w :=
  ⟨finite_empty, Ne.symm univ_nonempty.ne_empty, by simp⟩
abbrev ProperFiniteSetMayLackMinimizer := p058_l08_counterexample

-- `inhabited` added because of Errata OSearcoid-004.
theorem p058_l09 {F : Set X} (finite : F.Finite) (inhabited : F.Nonempty) (x : X)
    (outside : x ∉ F) :
    ∃ w ∈ F, PointDistance x F = edist x w ∧ 0 < PointDistance x F := by
  obtain ⟨w, member, least⟩ := Set.exists_min_image F (dist x) finite inhabited
  have value : PointDistance x F = edist x w :=
    (pointDistance_at_minimum member least).trans (edist_dist _ _).symm
  refine ⟨w, member, value, ?_⟩
  rw [value, edist_dist]
  exact ENNReal.ofReal_pos.mpr (dist_pos.mpr fun same => outside (same.symm ▸ member))
abbrev NonemptyFiniteSetHasPositiveExternalMinimum := @p058_l09

abbrev DetachedPoint := (Icc (1 : ℝ) 2 ∪ {0} : Set ℝ)

theorem example_3_3_2 :
    let origin : DetachedPoint := ⟨0, by simp [DetachedPoint]⟩
    Boundary {origin} = ∅ ∧ Boundary {origin} ⊂ {origin} := by
  intro origin
  have level : {origin} = (Subtype.val ⁻¹' Iio 1 : Set DetachedPoint) := by
    ext x
    rw [mem_singleton_iff, Subtype.ext_iff, mem_preimage, mem_Iio]
    change x.val = 0 ↔ x.val < 1
    have either := x.property
    simp only [DetachedPoint, mem_union, mem_Icc, mem_singleton_iff] at either
    grind
  have clopen : IsClopen {origin} :=
    ⟨isClosed_singleton, by rw [level]; exact isOpen_Iio.preimage continuous_subtype_val⟩
  exact ⟨clopen.frontier_eq, by rw [Boundary, clopen.frontier_eq]; simp⟩
abbrev DetachedSingletonStrictInclusion := example_3_3_2

end OSearcoid.MetricSpaces.Chapter03
