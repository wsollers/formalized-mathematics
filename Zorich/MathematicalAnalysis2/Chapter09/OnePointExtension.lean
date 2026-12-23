import Zorich.MathematicalAnalysis2.Chapter09.CompactSets
import Zorich.MathematicalAnalysis2.Chapter09.Germs

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Metric Bornology Topology
open Zorich.MathematicalAnalysis1.Chapter07

-- PDF 35:44–47. In Euclidean space the closure of every bounded
-- set is closed and bounded, so even open balls give examples.
def p035_l44 {X : Type*} [TopologicalSpace X] (E : Set X) := IsCompact (closure E)

theorem exercise_9_3_2 {m : ℕ} (E : Set (Point m)) :
    p035_l44 E ↔ IsBounded E := by
  rw [p035_l44,p032_l22,Metric.isBounded_closure_iff,and_iff_right isClosed_closure]

theorem p035_l47 {m : ℕ} (a : Point m) (r : ℝ) : p035_l44 (ball a r) :=
  (exercise_9_3_2 _).mpr isBounded_ball

-- PDF 35:48–50. Every positive-dimensional Euclidean space works.
def p035_l48 (X : Type*) [TopologicalSpace X] :=
  ∀ x : X, ∃ U, definition_9_2_5 x U ∧ p035_l44 U

theorem exercise_9_3_3 (m : ℕ) :
    p035_l48 (Point (m+1)) ∧ ¬ IsCompact (univ : Set (Point (m+1))) :=
  ⟨fun a => ⟨ball a 1,⟨isOpen_ball,mem_ball_self one_pos⟩,p035_l47 a 1⟩,
    noncompact_univ _⟩

-- PDF 35:51–56. Write some x for each old point and none for the new one.
namespace OnePointExtension

variable {X : Type*} [TopologicalSpace X]

@[implicit_reducible]
def topology (X : Type*) [TopologicalSpace X] : TopologicalSpace (Option X) where
  IsOpen U := IsOpen (some ⁻¹' U) ∧ (none ∈ U → IsCompact (some ⁻¹' U)ᶜ)
  isOpen_univ := by simp
  isOpen_inter U V first second := by
    rw [preimage_inter,compl_inter]
    exact ⟨first.1.inter second.1, fun both => (first.2 both.1).union (second.2 both.2)⟩
  isOpen_sUnion A family := by
    have opened : IsOpen (some ⁻¹' ⋃₀ A) := by
      rw [sUnion_eq_iUnion,preimage_iUnion]
      exact isOpen_iUnion fun U => (family _ U.property).1
    refine ⟨opened, ?_⟩
    intro contains
    obtain ⟨U,chosen,inside⟩ := mem_sUnion.mp contains
    apply lemma_9_3_3 ((family U chosen).2 inside)
    · exact compl_subset_compl.mpr (preimage_mono (subset_sUnion_of_mem chosen))
    · exact opened.isClosed_compl.preimage continuous_subtype_val

section
local instance : TopologicalSpace (Option X) := topology X

lemma openImage {U : Set X} (opened : IsOpen U) : IsOpen (some '' U) := by
  change IsOpen (some ⁻¹' (some '' U)) ∧ _
  refine ⟨by rwa [preimage_image_eq _ (Option.some_injective X)], ?_⟩
  rintro ⟨x,_,impossible⟩
  cases impossible

lemma embedding : IsEmbedding (some : X → Option X) := by
  refine ⟨⟨?_⟩,Option.some_injective X⟩
  apply TopologicalSpace.ext
  funext U
  apply propext
  rw [isOpen_induced_iff]
  constructor
  · intro opened
    exact ⟨some '' U,openImage opened,preimage_image_eq _ (Option.some_injective X)⟩
  rintro ⟨G,opened,rfl⟩
  exact opened.1

lemma dense (noncompact : ¬ IsCompact (univ : Set X)) :
    DenseRange (some : X → Option X) := by
  intro p
  cases p with
  | some x => exact subset_closure (mem_range_self x)
  | none =>
    apply _root_.mem_closure_iff.mpr
    intro U opened contains
    by_contra missed
    have empty : some ⁻¹' U = (∅ : Set X) := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x member
      exact missed ⟨some x,member,mem_range_self x⟩
    have compact := opened.2 contains
    rw [empty,compl_empty] at compact
    exact noncompact compact

-- One member covers the new point. Only its compact complement
-- remains to be covered, using the traces on the original space.
lemma compact : IsCompact (univ : Set (Option X)) := by
  classical
  apply (definition_9_3_1 _).mpr
  intro ι G opened cover
  obtain ⟨i,contains⟩ := mem_iUnion.mp (cover (mem_univ none))
  let K := (some ⁻¹' G i)ᶜ
  have remainder : IsCompact K := (opened i).2 contains
  have traces : K ⊆ ⋃ j, some ⁻¹' G j := by
    intro x _
    obtain ⟨j,member⟩ := mem_iUnion.mp (cover (mem_univ (some x)))
    exact mem_iUnion.mpr ⟨j,member⟩
  obtain ⟨s,finite⟩ := remainder.elim_finite_subcover _ (fun j => (opened j).1) traces
  refine ⟨insert i s, ?_⟩
  intro point _
  by_cases already : point ∈ G i
  · exact mem_iUnion₂.mpr ⟨i,Finset.mem_insert_self _ _,already⟩
  cases point with
  | none => exact (already contains).elim
  | some x =>
    obtain ⟨j,chosen,member⟩ := mem_iUnion₂.mp (finite (show x ∈ K from already))
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_insert_of_mem chosen,member⟩

-- Local compactness separates an old point and the added point.
lemma separate (localCompact : p035_l48 X) (x : X) :
    ∃ U V, definition_9_2_5 (some x) U ∧ definition_9_2_5 none V ∧ Disjoint U V := by
  obtain ⟨G,⟨opened,contains⟩,relatively⟩ := localCompact x
  let V := (some '' closure G)ᶜ
  have trace : some ⁻¹' V = (closure G)ᶜ := by
    unfold V
    rw [preimage_compl,preimage_image_eq _ (Option.some_injective X)]
  have neighborhood : IsOpen V := by
    change IsOpen (some ⁻¹' V) ∧ (none ∈ V → IsCompact (some ⁻¹' V)ᶜ)
    rw [trace,compl_compl]
    exact ⟨isClosed_closure.isOpen_compl,fun _ => relatively⟩
  refine ⟨some '' G,V,⟨openImage opened,mem_image_of_mem _ contains⟩,
    ⟨neighborhood,by simp [V]⟩,Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨y,member,rfl⟩ outside
  exact outside (mem_image_of_mem _ (subset_closure member))

lemma hausdorff [T2Space X] (localCompact : p035_l48 X) : T2Space (Option X) := by
  apply (definition_9_2_6 _).mpr
  intro p q different
  match p,q with
  | none,none => exact (different rfl).elim
  | some x,none => exact separate localCompact x
  | none,some x =>
    obtain ⟨U,V,first,second,apart⟩ := separate localCompact x
    exact ⟨V,U,second,first,apart.symm⟩
  | some x,some y =>
    obtain ⟨U,V,⟨opened,contains⟩,⟨opened',contains'⟩,apart⟩ :=
      (definition_9_2_6 X).mp inferInstance x y (fun equal => different (congrArg some equal))
    exact ⟨some '' U,some '' V,⟨openImage opened,mem_image_of_mem _ contains⟩,
      ⟨openImage opened',mem_image_of_mem _ contains'⟩,
      apart.image (Option.some_injective X).injOn (subset_univ _) (subset_univ _)⟩

end
end OnePointExtension

theorem exercise_9_3_4 {X : Type*} [TopologicalSpace X] [T2Space X]
    (localCompact : p035_l48 X) (noncompact : ¬ IsCompact (univ : Set X)) :
    ∃ τ : TopologicalSpace (Option X),
      letI := τ
      IsCompact (univ : Set (Option X)) ∧ T2Space (Option X) ∧
      IsEmbedding (some : X → Option X) ∧ DenseRange (some : X → Option X) ∧
      (range (some : X → Option X))ᶜ = {none} := by
  refine ⟨OnePointExtension.topology X, OnePointExtension.compact,
    OnePointExtension.hausdorff localCompact, OnePointExtension.embedding,
    OnePointExtension.dense noncompact,?_⟩
  ext p
  cases p <;> simp

abbrev RelativelyCompact := @p035_l44
abbrev RelativeCompactnessInEuclideanSpace := @exercise_9_3_2
abbrev RelativelyCompactBalls := @p035_l47
abbrev LocallyCompact := @p035_l48
abbrev NoncompactEuclideanSpaces := @exercise_9_3_3
abbrev OnePointCompactification := @exercise_9_3_4

end
end Zorich.MathematicalAnalysis2.Chapter09
