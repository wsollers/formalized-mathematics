import Laures.ABasicCourseInTopology.Chapter02.Subspaces
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UnitInterval

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Set Topology Chapter02
universe u
variable {X : Type u} {Y J : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def definition_4_1_1_cover (U : J → Set X) : Prop :=
  (∀ i, IsOpen (U i)) ∧ univ ⊆ ⋃ i, U i
abbrev OpenFamilyCover := @definition_4_1_1_cover

def definition_4_1_1_subcover (U : J → Set X) (I : Set J) : Prop :=
  definition_4_1_1_cover U ∧ univ ⊆ ⋃ i ∈ I, U i
abbrev SubfamilyCover := @definition_4_1_1_subcover

def definition_4_1_1_finite (U : J → Set X) : Prop :=
  definition_4_1_1_cover U ∧ Finite J
abbrev FiniteOpenCover := @definition_4_1_1_finite

def definition_4_1_1_countable (U : J → Set X) : Prop :=
  definition_4_1_1_cover U ∧ Countable J
abbrev CountableOpenCover := @definition_4_1_1_countable

theorem definition_4_1_1 (X : Type u) [TopologicalSpace X] :
    CompactSpace X ↔ ∀ {I : Type u} (U : I → Set X), definition_4_1_1_cover U →
      ∃ t : Finset I, definition_4_1_1_subcover U t := by
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  constructor
  · intro H I U h
    obtain ⟨t, ht⟩ := H U h.1 h.2
    exact ⟨t, h, ht⟩
  · intro H I U ho hc
    obtain ⟨t, _, ht⟩ := H U ⟨ho, hc⟩
    exact ⟨t, ht⟩
abbrev CompactCoverCriterion := definition_4_1_1

theorem p063_l23 (e : X ≃ₜ Y) : CompactSpace X ↔ CompactSpace Y :=
  ⟨fun _ => e.compactSpace, fun _ => e.symm.compactSpace⟩
abbrev CompactInvariant := @p063_l23

theorem example_4_1_2 : CompactSpace unitInterval := inferInstance
abbrev CompactInterval := example_4_1_2

theorem p064_l08 {U : J → Set unitInterval} (h : definition_4_1_1_cover U) :
    {t : unitInterval | ∃ s : Finset J, Icc 0 t ⊆ ⋃ j ∈ s, U j} = univ := by
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U h.1 h.2
  exact eq_univ_of_forall fun _ => ⟨s,(subset_univ _).trans hs⟩
abbrev AllInitialSegmentsCovered := @p064_l08

theorem theorem_4_1_3 [CompactSpace X] {A : Set X} (h : IsClosed A) : CompactSpace A :=
  isCompact_iff_compactSpace.mp h.isCompact
abbrev CompactClosedSubspace := @theorem_4_1_3

theorem theorem_4_1_4 [T2Space X] {K : Set X} [CompactSpace K] : IsClosed K :=
  (isCompact_iff_compactSpace.mpr inferInstance).isClosed
abbrev ClosedCompactSubspace := @theorem_4_1_4

theorem figure_4_1 [T2Space X] {K : Set X} (hk : IsCompact K) {x : X} (hx : x ∉ K) :
    SeparatedNhds {x} K :=
  .of_isCompact_isCompact isCompact_singleton hk (by simpa using hx)
abbrev SeparatePointFromCompact := @figure_4_1

theorem theorem_4_1_5 [CompactSpace X] {f : X → Y} (hf : Continuous f) :
    CompactSpace (range f) := isCompact_iff_compactSpace.mp (isCompact_range hf)
abbrev CompactImage := @theorem_4_1_5

theorem corollary_4_1_6 [CompactSpace X] [T2Space Y] {f : X → Y} (hf : Continuous f) :
    IsClosedMap f := hf.isClosedMap
abbrev CompactSourceClosedMap := @corollary_4_1_6

theorem corollary_4_1_7 [CompactSpace X] [T2Space Y] {f : X → Y} (hf : Continuous f)
    (hb : Function.Bijective f) : IsHomeomorph f :=
  isHomeomorph_iff_continuous_bijective.mpr ⟨hf, hb⟩
abbrev CompactBijection := @corollary_4_1_7

abbrev definition_4_1_11 (X : Type*) [TopologicalSpace X] := LocallyCompactSpace X
abbrev CompactNeighborhoodBasis := definition_4_1_11

theorem examples_4_1_12_space (n : ℕ) : LocallyCompactSpace (Rn n) := inferInstance
abbrev EuclideanLocalCompactness := examples_4_1_12_space

theorem examples_4_1_12_open {n : ℕ} {A : Set (Rn n)} (ha : IsOpen A) :
    LocallyCompactSpace A := ha.locallyCompactSpace
abbrev OpenEuclideanLocalCompactness := @examples_4_1_12_open

theorem theorem_4_1_13 [T2Space X] (h : ∀ x : X, ∃ K, IsCompact K ∧ K ∈ 𝓝 x) :
    LocallyCompactSpace X := by
  letI : WeaklyLocallyCompactSpace X := ⟨h⟩
  infer_instance
abbrev HausdorffCompactNeighborhoods := @theorem_4_1_13

theorem figure_4_3 [T2Space X] {x : X} {L U : Set X} (hl : IsCompact L) (hx : L ∈ 𝓝 x)
    (hu : IsOpen U) (hxu : x ∈ U) :
    ∃ W, IsOpen W ∧ L \ U ⊆ W ∧ IsCompact (L \ W) ∧ L \ W ∈ 𝓝 x ∧ L \ W ⊆ U := by
  obtain ⟨V, W, hv, hw, hV, hW, hd⟩ :=
    figure_4_1 (hl.diff hu) (x := x) (fun h => h.2 hxu)
  refine ⟨W, hw, hW, hl.diff hw, ?_, ?_⟩
  · exact Filter.mem_of_superset (Filter.inter_mem hx (hv.mem_nhds (hV (mem_singleton x))))
      fun y hy => ⟨hy.1, Set.disjoint_left.mp hd hy.2⟩
  · exact fun y hy => Classical.byContradiction fun h => hy.2 (hW ⟨hy.1, h⟩)
abbrev ShrinkBySeparation := @figure_4_3

theorem corollary_4_1_14 [T2Space X] [CompactSpace X] : LocallyCompactSpace X := inferInstance
abbrev CompactHausdorffLocal := @corollary_4_1_14

end Laures.ABasicCourseInTopology.Chapter04
