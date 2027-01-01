import Kinsey.TopologyOfSurfaces.Chapter02.Neighborhoods
import Kinsey.TopologyOfSurfaces.Chapter01.Plane
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Metric
noncomputable section

abbrev Disc (n : ℕ) := ↥(ball (0 : Chapter02.Point n) 1)

/-- `core` is the intrinsic open cell, not the interior in the ambient space.
The data include all faces, not just the codimension-one ones. -/
structure Cells (I X : Type*) where
  dim : I → ℕ
  core : I → Set X
  faces : I → Set I

variable {I X : Type*} [TopologicalSpace X] (C : Cells I X)

def CellData (i : I) : Prop :=
  Nonempty (C.core i ≃ₜ Disc (C.dim i)) ∧
  (C.faces i).Finite ∧
  (∀ j ∈ C.faces i, C.dim j < C.dim i ∧ C.faces j ⊆ C.faces i) ∧
  closure (C.core i) \ C.core i = ⋃ j ∈ C.faces i, C.core j

/-- Transitivity of the face sets lets one check the whole lower-dimensional
decomposition in one step, without recursion on dimension. -/
def definition_4_1 (i : I) : Prop :=
  CellData C i ∧ (∀ j ∈ C.faces i, CellData C j) ∧
    (C.faces i).Pairwise (fun j k => Disjoint (C.core j) (C.core k))
abbrev CellCondition := @definition_4_1

lemma core_nonempty {i : I} (hi : CellCondition C i) : (C.core i).Nonempty := by
  obtain ⟨e⟩ := hi.1.1
  exact ⟨_,(e.symm ⟨0,mem_ball_self one_pos⟩).property⟩

theorem definition_4_1_0 {i : I} (hi : CellCondition C i) (h : C.dim i = 0) :
    (∃ x, C.core i = {x}) ∧ C.faces i = ∅ := by
  have he := hi.1.1
  rw [h] at he
  obtain ⟨e⟩ := he
  obtain ⟨x,hx⟩ := core_nonempty C hi
  constructor
  · refine ⟨x,Subset.antisymm (fun y hy => ?_) (singleton_subset_iff.mpr hx)⟩
    exact congrArg Subtype.val (e.injective (Subsingleton.elim (e ⟨y,hy⟩) (e ⟨x,hx⟩)))
  · exact eq_empty_iff_forall_notMem.mpr fun j hj => by
      have := (hi.1.2.2.1 j hj).1
      omega
abbrev VertexIsOnePoint := @definition_4_1_0

theorem p062_l10 {i j k : I} (hi : CellCondition C i) (hj : j ∈ C.faces i)
    (hk : k ∈ C.faces j) : k ∈ C.faces i :=
  (hi.1.2.2.1 j hj).2 hk
abbrev FaceOfFace := @p062_l10

theorem p062_l14 {i j : I} (hi : CellCondition C i) (hj : j ∈ C.faces i) :
    C.dim j < C.dim i ∧ (C.dim i = 1 → C.dim j = 0) ∧
    (C.dim i = 2 → C.dim j = 0 ∨ C.dim j = 1) := by
  have := (hi.1.2.2.1 j hj).1
  omega
abbrev EdgeAndPolygonFaceDimensions := @p062_l14

theorem figure_4_2_left : ¬ Nonempty (Circle ≃ₜ unitInterval) :=
  fun ⟨e⟩ => Chapter01.p008_l15 ⟨e.symm⟩
abbrev WholeCircleNotAnInterval := figure_4_2_left

theorem p062_l24 {i : I} (hi : CellCondition C i) (x : X) :
    x ∈ closure (C.core i) ↔ x ∈ C.core i ∨ ∃ j ∈ C.faces i, x ∈ C.core j := by
  have h := Set.ext_iff.mp hi.1.2.2.2 x
  simp only [mem_sdiff,mem_iUnion] at h
  constructor
  · intro hx
    by_cases hc : x ∈ C.core i
    · exact Or.inl hc
    · obtain ⟨j, hj, hxj⟩ := h.mp ⟨hx, hc⟩
      exact Or.inr ⟨j, hj, hxj⟩
  · rintro (hc | ⟨j, hj, hxj⟩)
    · exact subset_closure hc
    · exact (h.mpr ⟨j, hj, hxj⟩).1
abbrev ClosedCellDecomposition := @p062_l24

def FaceClosed (K : Set I) : Prop := ∀ i ∈ K, C.faces i ⊆ K

def definition_4_2 (K : Set I) : Prop :=
  K.Finite ∧ (∀ i ∈ K, CellCondition C i) ∧ FaceClosed C K ∧
  K.Pairwise (fun i j => Disjoint (C.core i) (C.core j))
abbrev CellComplex := @definition_4_2

theorem p063_l10 {K : Set I} (hk : ∀ i ∈ K, CellCondition C i)
    (h : ∀ i ∈ K, ∀ j ∈ K, Disjoint (C.core i) (C.core j)) : K = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
  obtain ⟨x,hx⟩ := core_nonempty C (hk i hi)
  exact disjoint_left.mp (h i hi i hi) hx hx
abbrev SelfComparisonForcesEmptyComplex := @p063_l10

def p063_l11 (K : Set I) (n : ℕ) := IsGreatest (C.dim '' K) n
abbrev HasDimension := @p063_l11

theorem figure_4_3 {K : Set I} {i j : I} (hi : i ∈ K) (hj : j ∈ K) (hne : i ≠ j)
    (h : (C.core i ∩ C.core j).Nonempty) : ¬ CellComplex C K :=
  fun hk => Set.disjoint_left.mp (hk.2.2.2 hi hj hne) h.choose_spec.1 h.choose_spec.2
abbrev CrossingInteriorsForbidden := @figure_4_3

def definition_4_3 (K : Set I) := ⋃ i ∈ K, closure (C.core i)
abbrev Realization := @definition_4_3

theorem p064_l16 {K : Set I} (hK : CellComplex C K) (x : X) :
    x ∈ Realization C K ↔ ∃! i, i ∈ K ∧ x ∈ C.core i := by
  simp only [Realization,definition_4_3,mem_iUnion]
  constructor
  · rintro ⟨i,hi,hx⟩
    have ex : ∃ j ∈ K, x ∈ C.core j := by
      rcases (p062_l24 C (hK.2.1 i hi) x).mp hx with hx | ⟨j,hj,hx⟩
      · exact ⟨i,hi,hx⟩
      · exact ⟨j,hK.2.2.1 i hi hj,hx⟩
    obtain ⟨j,hj,hxj⟩ := ex
    exact ⟨j,⟨hj,hxj⟩,fun k hk => by
      by_contra hn
      exact disjoint_left.mp (hK.2.2.2 hk.1 hj hn) hk.2 hxj⟩
  · rintro ⟨i,⟨hi,hx⟩,_⟩
    exact ⟨i,hi,subset_closure hx⟩
abbrev UniqueOpenCell := @p064_l16

def layer (d : I → ℕ) (K : Set I) (k : ℕ) := {i ∈ K | d i = k}

def definition_4_4 (K : Set I) (k : ℕ) := layer C.dim K k
abbrev ExactSkeleton := @definition_4_4

def skeleton (d : I → ℕ) (K : Set I) (k : ℕ) := {i ∈ K | d i ≤ k}

lemma layer_obstruction {K : Set I} (hK : CellComplex C K)
    {i j : I} (hi : i ∈ K) (hj : j ∈ C.faces i) :
    ¬ FaceClosed C (ExactSkeleton C K (C.dim i)) ∧
    (C.dim j = 0 → j ∉ ⋃ k : ℕ, ExactSkeleton C K (k+1)) := by
  have lt := ((hK.2.1 i hi).1.2.2.1 j hj).1
  refine ⟨fun h => lt.ne (h i ⟨hi,rfl⟩ hj).2,fun hz h => ?_⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  have := hk.2
  omega

-- cells of dimension at most `k`, and a union from 0, because of Errata Kinsey-016
theorem p064_l20_corrected {K : Set I} (hK : CellComplex C K) {n : ℕ}
    (hn : HasDimension C K n) :
    (∀ k, CellComplex C (skeleton C.dim K k)) ∧
    (∀ k, HasDimension C (skeleton C.dim K k) k ↔ k ∈ C.dim '' K) ∧
    K = ⋃ k ≤ n, ExactSkeleton C K k := by
  refine ⟨?_,?_,?_⟩
  · intro k
    refine ⟨hK.1.subset (fun _ h => h.1), fun i h => hK.2.1 i h.1, ?_,
      fun _ hi _ hj => hK.2.2.2 hi.1 hj.1⟩
    intro i hi j hj
    exact ⟨hK.2.2.1 i hi.1 hj,le_trans ((hK.2.1 i hi.1).1.2.2.1 j hj).1.le hi.2⟩
  · intro k
    constructor
    · rintro ⟨⟨i,hi,e⟩,_⟩
      exact ⟨i,hi.1,e⟩
    · rintro ⟨i,hi,rfl⟩
      refine ⟨⟨i,⟨hi,le_rfl⟩,rfl⟩,?_⟩
      rintro _ ⟨j,hj,rfl⟩
      exact hj.2
  · ext i
    simp only [mem_iUnion]
    exact ⟨fun hi => ⟨C.dim i,hn.2 ⟨i,hi,rfl⟩,hi,rfl⟩,fun ⟨_,_,hi,_⟩ => hi⟩
abbrev CumulativeSubcomplexAndLayerUnion := @p064_l20_corrected

theorem p066_l06 {K : Set I} (hK : CellComplex C K) (hn : HasDimension C K 2)
    {x : X} (hx : x ∈ Realization C K) :
    ∃ i ∈ K, x ∈ C.core i ∧ (C.dim i = 0 ∨ C.dim i = 1 ∨ C.dim i = 2) := by
  obtain ⟨i,⟨hi,hxi⟩,_⟩ := (p064_l16 C hK x).mp hx
  have h : C.dim i ≤ 2 := hn.2 ⟨i,hi,rfl⟩
  exact ⟨i,hi,hxi,by omega⟩
abbrev TwoComplexPointTypes := @p066_l06

end
end Kinsey.TopologyOfSurfaces.Chapter04
