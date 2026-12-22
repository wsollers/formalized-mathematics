import Laures.ABasicCourseInTopology.Chapter02.Subspaces
import Mathlib.Analysis.Real.Sqrt

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter02
open Topology TopologicalSpace Set Filter

variable {X : Type*} [TopologicalSpace X] (S : Set X)

theorem exercise_2_1_24_metric {A : Type*} [MetricSpace A] (F : Set A) :
    (∀ x y : F, dist x y = dist x.val y.val) ∧
    (inferInstance : MetricSpace F).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      induced (Subtype.val : F → A) inferInstance :=
  ⟨fun _ _ => rfl, rfl⟩
abbrev RestrictedMetricTopology := @exercise_2_1_24_metric

theorem exercise_2_1_24_metrizable [MetrizableSpace X] : MetrizableSpace S :=
  inferInstance
abbrev MetrizableSubspaces := @exercise_2_1_24_metrizable

theorem exercise_2_1_25 (A : Set S) :
    IsEmbedding (fun a : A => a.val.val) :=
  IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
abbrev NestedSubspaces := @exercise_2_1_25

theorem exercise_2_1_26_a (A : Set S) :
    IsClosed A ↔ ∃ F : Set X, IsClosed F ∧ Subtype.val ⁻¹' F = A :=
  isClosed_induced_iff
abbrev RelativelyClosed := @exercise_2_1_26_a

theorem exercise_2_1_26_b (A : Set S) :
    closure A = Subtype.val ⁻¹' closure (Subtype.val '' A) :=
  Set.ext fun _ => closure_subtype
abbrev RelativeClosure := @exercise_2_1_26_b

theorem exercise_2_1_26_c (x : S) :
    𝓝 x = comap Subtype.val (𝓝 x.val) := nhds_subtype_eq_comap
abbrev RelativeNeighborhoods := @exercise_2_1_26_c

theorem exercise_2_1_27_open :
    IsOpenMap (Subtype.val : S → X) ↔ IsOpen S :=
  ⟨fun h => by simpa only [Subtype.range_coe] using h.isOpen_range,
    fun h => h.isOpenMap_subtype_val⟩
abbrev InclusionIsOpen := @exercise_2_1_27_open

theorem exercise_2_1_27_closed :
    IsClosedMap (Subtype.val : S → X) ↔ IsClosed S :=
  ⟨fun h => by simpa only [Subtype.range_coe] using h.isClosed_range,
    fun h => h.isClosedMap_subtype_val⟩
abbrev InclusionIsClosed := @exercise_2_1_27_closed

abbrev squareTopology := InducedTopology (fun x : ℝ => x ^ 2)

theorem exercise_2_1_28_open (U : Set ℝ) :
    IsOpen[squareTopology] U ↔ IsOpen U ∧ ∀ x, x ∈ U ↔ -x ∈ U := by
  constructor
  · rintro ⟨V,hV,rfl⟩
    exact ⟨hV.preimage (continuous_id.pow 2), fun x => by simp [neg_sq]⟩
  · rintro ⟨hU,hs⟩
    refine isOpen_induced_iff.mpr ⟨Real.sqrt ⁻¹' U, hU.preimage Real.continuous_sqrt, ?_⟩
    ext x
    simp only [mem_preimage, Real.sqrt_sq_eq_abs]
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      exact (hs x).symm
abbrev SymmetricUsualOpens := exercise_2_1_28_open

private theorem singletonClosed (t : TopologicalSpace ℝ) [@MetrizableSpace ℝ t] :
    IsClosed[t] ({1} : Set ℝ) := by
  letI : TopologicalSpace ℝ := t
  exact isClosed_singleton

theorem exercise_2_1_28_metric : ¬ @MetrizableSpace ℝ squareTopology := by
  intro h
  have ho : IsOpen[squareTopology] ({1}ᶜ : Set ℝ) :=
    (@singletonClosed squareTopology h).isOpen_compl
  have hs := ((exercise_2_1_28_open _).mp ho).2 1
  norm_num at hs
abbrev ParabolaNotMetrizable := exercise_2_1_28_metric

end Laures.ABasicCourseInTopology.Chapter02
