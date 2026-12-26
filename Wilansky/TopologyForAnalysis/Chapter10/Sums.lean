import Wilansky.TopologyForAnalysis.Chapter10.Separable
import Wilansky.TopologyForAnalysis.Chapter06.SeparatedQuotients
import Wilansky.TopologyForAnalysis.Chapter05.TangentDisks

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter10
open Set Filter Topology TopologicalSpace Chapter05 Chapter06 Chapter08
open scoped Function

variable {ι : Type*} {E : ι → Type*}
section Distance
variable [∀ i, PseudoMetricSpace (E i)]
open Classical in
def problem_10_1_103_dist (p q : Σ i, E i) : ℝ :=
  if same : p.1 = q.1 then min (dist (same ▸ p.2) q.2) 1 else 1
abbrev SummandDistance := @problem_10_1_103_dist

private theorem sameDistance {i : ι} (x y : E i) :
    SummandDistance ⟨i,x⟩ ⟨i,y⟩ = min (dist x y) 1 := by
  simp [SummandDistance, problem_10_1_103_dist]

private theorem crossDistance {i j : ι} (different : i ≠ j) (x : E i) (y : E j) :
    SummandDistance ⟨i,x⟩ ⟨j,y⟩ = 1 := dif_neg different

def problem_10_1_103_space : PseudoMetricSpace (Σ i, E i) := by
  refine PseudoMetricSpace.ofDistTopology SummandDistance ?_ ?_ ?_ ?_
  · rintro ⟨i,x⟩; simp [sameDistance]
  · rintro ⟨i,x⟩ ⟨j,y⟩
    rcases eq_or_ne i j with rfl | different
    · rw [sameDistance, sameDistance, dist_comm]
    · rw [crossDistance different, crossDistance different.symm]
  · rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩
    rcases eq_or_ne i j with rfl | ij
    · rcases eq_or_ne i k with rfl | ik
      · simp only [sameDistance]
        have triangle := dist_triangle x y z
        have first := dist_nonneg (x := x) (y := y)
        have second := dist_nonneg (x := y) (y := z)
        rw [min_def, min_def, min_def]; split_ifs <;> linarith
      · rw [crossDistance ik, sameDistance, crossDistance ik]
        exact le_add_of_nonneg_left (le_min dist_nonneg zero_le_one)
    · rw [crossDistance ij]
      rcases eq_or_ne j k with rfl | jk
      · rw [crossDistance ij, sameDistance]
        exact le_add_of_nonneg_right (le_min dist_nonneg zero_le_one)
      · rw [crossDistance jk]
        rcases eq_or_ne i k with rfl | ik
        · rw [sameDistance]; exact (min_le_right _ _).trans (by norm_num)
        · rw [crossDistance ik]; norm_num
  · intro S
    rw [isOpen_sigma_iff]
    constructor
    · rintro opened ⟨i,x⟩ member
      obtain ⟨r, positive, inside⟩ := Metric.isOpen_iff.mp (opened i) x member
      refine ⟨min r 1, lt_min positive zero_lt_one, ?_⟩
      rintro ⟨j,y⟩ close
      rcases eq_or_ne i j with rfl | different
      · rw [sameDistance] at close
        exact inside (Metric.mem_ball'.mpr
          ((min_lt_iff.mp close).resolve_right (not_lt.mpr (min_le_right _ _)) |>.trans_le
            (min_le_left _ _)))
      · rw [crossDistance different] at close
        exact (not_lt.mpr (min_le_right _ _) close).elim
    · intro balls i
      apply Metric.isOpen_iff.mpr
      intro x member
      obtain ⟨r, positive, inside⟩ := balls ⟨i,x⟩ member
      refine ⟨r, positive, fun y close => inside ⟨i,y⟩ ?_⟩
      rw [sameDistance]
      exact lt_of_le_of_lt (min_le_left _ _) (Metric.mem_ball'.mp close)
abbrev TruncatedSumPseudometric := @problem_10_1_103_space

theorem problem_10_1_103_a : PseudoMetrizableSpace (Σ i, E i) := by
  letI m : PseudoMetricSpace (Σ i, E i) := problem_10_1_103_space
  exact @UniformSpace.pseudoMetrizableSpace _ m.toUniformSpace inferInstance
abbrev FreeSumOfSemimetricSpaces := @problem_10_1_103_a
end Distance

theorem problem_10_1_103_b [∀ i, MetricSpace (E i)] : MetrizableSpace (Σ i, E i) := by
  haveI := problem_10_1_103_a (E := E)
  infer_instance
abbrev FreeSumOfMetricSpaces := @problem_10_1_103_b

variable {X : Type*} [TopologicalSpace X]

def partitionHomeomorph (pieces : ι → Set X) (opens : ∀ i, IsOpen (pieces i))
    (cover : ∀ x, ∃ i, x ∈ pieces i) (apart : Pairwise (Disjoint on pieces)) :
    (Σ i, pieces i) ≃ₜ X := by
  let join : (Σ i, pieces i) → X := fun p => p.2.val
  have onto : Function.Surjective join := fun x =>
    let ⟨i, inside⟩ := cover x
    ⟨⟨i,x,inside⟩, rfl⟩
  have injective : Function.Injective join := by
    rintro ⟨i,x,hx⟩ ⟨j,y,hy⟩ (same : x = y)
    subst y
    have equal : i = j := Classical.byContradiction fun different =>
      disjoint_left.mp (apart different) hx hy
    subst j; rfl
  exact (Equiv.ofBijective join ⟨injective,onto⟩).toHomeomorphOfContinuousOpen
    (continuous_sigma_iff.mpr fun _ => continuous_subtype_val)
    (isOpenMap_sigma.mpr fun i => (opens i).isOpenEmbedding_subtypeVal.isOpenMap)

private theorem gluePartition [Finite ι] (pieces : ι → Set X) (closed : ∀ i, IsClosed (pieces i))
    (cover : ∀ x, ∃ i, x ∈ pieces i) (apart : Pairwise (Disjoint on pieces))
    (compatible : ∀ i, PseudoMetrizableSpace (pieces i)) : PseudoMetrizableSpace X := by
  have opens (i) : IsOpen (pieces i) := by
    have equal : pieces i = (⋃ j : {j // j ≠ i}, pieces j.val)ᶜ := by
      ext x
      constructor
      · intro member other
        obtain ⟨j, hit⟩ := mem_iUnion.mp other
        exact disjoint_left.mp (apart j.property) hit member
      · intro outside
        obtain ⟨j, hit⟩ := cover x
        by_cases same : j = i
        · exact same ▸ hit
        · exact (outside (mem_iUnion.mpr ⟨⟨j,same⟩, hit⟩)).elim
    rw [equal]
    exact (isClosed_iUnion_of_finite fun j : {j // j ≠ i} => closed j.val).isOpen_compl
  haveI := compatible
  letI : ∀ i, PseudoMetricSpace (pieces i) := fun i => pseudoMetrizableSpacePseudoMetric _
  haveI := problem_10_1_103_a (E := fun i => ↥(pieces i))
  exact (partitionHomeomorph pieces opens cover apart).symm.isEmbedding.isInducing.pseudoMetrizableSpace

theorem problem_10_1_104 : PseudoMetrizableSpace X ↔
    ∃ (n : ℕ) (pieces : Fin n → Set X), (∀ i, IsClosed (pieces i)) ∧
      (∀ x, ∃ i, x ∈ pieces i) ∧ Pairwise (Disjoint on pieces) ∧
      ∀ i, PseudoMetrizableSpace (pieces i) := by
  constructor
  · intro compatible
    refine ⟨1,fun _ => univ,fun _ => isClosed_univ,fun _ => ⟨0,trivial⟩,?_,fun _ => inferInstance⟩
    exact fun i j different => (different (Subsingleton.elim i j)).elim
  · rintro ⟨_,pieces,closed,cover,apart,compatible⟩
    exact gluePartition pieces closed cover apart compatible
abbrev FiniteClosedDisjointSumPseudometrization := @problem_10_1_104

theorem problem_10_1_105 :
    letI := ProgressionTopology
    (∀ x : ℕ+, IsClosed {x} ∧ MetrizableSpace (↥({x} : Set ℕ+))) ∧
      Pairwise (Disjoint on (fun x : ℕ+ => ({x} : Set ℕ+))) ∧
      (⋃ x : ℕ+, {x}) = (univ : Set ℕ+) ∧ ¬ PseudoMetrizableSpace ℕ+ := by
  letI := ProgressionTopology
  haveI := p092_l52
  exact ⟨fun _ => ⟨isClosed_singleton, inferInstance⟩,
    fun _ _ different => disjoint_singleton.mpr different, by ext; simp,
    fun compatible => problem_10_1_101_c.2.2 inferInstance⟩
abbrev CountablyManyClosedSingletonsDoNotSuffice := problem_10_1_105

theorem problem_10_1_107 :
    ∃ z : Beta ℕ, z ∉ range eta ∧ Countable (AddedNaturalPoint z) ∧
      T4Space (AddedNaturalPoint z) ∧ ¬ PseudoMetrizableSpace (AddedNaturalPoint z) := by
  obtain ⟨z, outside⟩ := betaNatOutside
  haveI := problem_8_3_102 outside
  exact ⟨z, outside, (problem_8_3_103_count z).to_subtype, inferInstance,
    fun compatible => problem_8_3_103_a outside inferInstance⟩
abbrev CountableTFourNotPseudometrizable := problem_10_1_107

theorem problem_10_1_106 :
    ∃ z : Beta ℕ, T4Space (AddedNaturalPoint z) ∧ ¬ MetrizableSpace (AddedNaturalPoint z) ∧
      ∃ x : AddedNaturalPoint z, IsCompact {x} ∧ MetrizableSpace (↥({x} : Set (AddedNaturalPoint z))) ∧
        Countable (↥({x}ᶜ : Set (AddedNaturalPoint z))) ∧
        DiscreteTopology (↥({x}ᶜ : Set (AddedNaturalPoint z))) ∧
        MetrizableSpace (↥({x}ᶜ : Set (AddedNaturalPoint z))) := by
  obtain ⟨z,outside,small,separated,fails⟩ := problem_10_1_107
  let other := ({added z}ᶜ : Set (AddedNaturalPoint z))
  haveI : DiscreteTopology other := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro p
    obtain ⟨n, same⟩ := (mem_insert_iff.mp p.val.property).resolve_left
      (fun same => p.property (Subtype.ext same))
    have equal : ({p} : Set other) = (fun q : other => q.val.val) ⁻¹' {eta n} := by
      ext q; simp only [mem_preimage, mem_singleton_iff, same, Subtype.val_inj]
    rw [equal]
    exact (problem_8_3_107 n).preimage (continuous_subtype_val.comp continuous_subtype_val)
  exact ⟨z,separated,fun compatible => fails inferInstance,added z,isCompact_singleton,
    inferInstance,inferInstance,inferInstance,inferInstance⟩
abbrev DiscretePartAndCompactSingletonDoNotSuffice := problem_10_1_106

open Tangent in
theorem problem_10_1_106_note : ¬ @NormalSpace Half boundaryTopology ∧
    @IsDiscrete Half boundaryTopology edge ∧
    induced (Subtype.val : ↥(edgeᶜ) → Half) boundaryTopology =
      induced (Subtype.val : ↥(edgeᶜ) → Half) (inferInstance : TopologicalSpace Half) := by
  refine ⟨problem_5_3_201_d, problem_5_3_201_c.2, le_antisymm (induced_mono finer) ?_⟩
  rintro S ⟨U, opened, rfl⟩
  refine ⟨interior U, isOpen_interior, Set.ext fun p => ?_⟩
  change p.val ∈ interior U ↔ p.val ∈ U
  exact ⟨fun hit => interior_subset hit,fun hit => mem_interior_iff_mem_nhds.mpr
    (opened.1 p.val hit (lt_of_le_of_ne p.val.property (Ne.symm p.property)))⟩
abbrev TangentPlaneDiscreteEdgeEuclideanInterior := problem_10_1_106_note

theorem problem_10_1_108_a [Countable X] [FirstCountableTopology X] [RegularSpace X] :
    PseudoMetrizableSpace X := theorem_10_1_1
abbrev CountableRegularFirstCountablePseudometrization := @problem_10_1_108_a

theorem problem_10_1_108_b :
    letI := ProgressionTopology
    T2Space ℕ+ ∧ FirstCountableTopology ℕ+ ∧ ¬ PseudoMetrizableSpace ℕ+ := by
  letI := ProgressionTopology
  haveI := problem_5_2_113
  exact ⟨p092_l52, inferInstance, problem_10_1_105.2.2.2⟩
abbrev CountableFirstCountableHausdorffNotEnough := problem_10_1_108_b

theorem problem_10_1_109_a [Countable X] [LocallyCompactSpace X] [RegularSpace X] :
    PseudoMetrizableSpace X := by
  haveI := problem_6_7_123 (X := X)
  exact theorem_10_1_1
abbrev CountableRegularLocallyCompactPseudometrization := @problem_10_1_109_a

theorem problem_10_1_109_b [Countable X] [LocallyCompactSpace X] [T2Space X] :
    MetrizableSpace X := by
  haveI := problem_10_1_109_a (X := X)
  infer_instance
abbrev CountableHausdorffLocallyCompactMetrization := @problem_10_1_109_b

end Wilansky.TopologyForAnalysis.Chapter10
