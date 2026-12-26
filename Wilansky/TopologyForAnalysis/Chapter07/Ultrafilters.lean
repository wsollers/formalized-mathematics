import Wilansky.TopologyForAnalysis.Chapter07.Subnets
import Wilansky.TopologyForAnalysis.Chapter05.Compactness
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Zorn
import Mathlib.Topology.Algebra.Field

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Set Filter Topology Chapter03 Chapter05
variable {X Y : Type*}

abbrev p150_l34 (X : Type*) := Ultrafilter X
abbrev MaximalProperFilter := p150_l34

theorem p151_l06 {C : Set (Set (Set X))} (inhabited : C.Nonempty)
    (chain : IsChain (· ⊆ ·) C) (proper : ∀ F ∈ C, IsProperFilter F) :
    IsProperFilter (⋃₀ C) := by
  obtain ⟨F, member⟩ := inhabited
  refine ⟨⟨F, member, (proper F member).1⟩, ?_, ?_, ?_⟩
  · rintro ⟨G, selected, empty⟩
    exact (proper G selected).2.1 empty
  · rintro A ⟨G, first, left⟩ B ⟨H, second, right⟩
    obtain ⟨K, belongs, larger, bigger⟩ := chain.directedOn _ first _ second
    exact ⟨K, belongs, (proper K belongs).2.2.1 A (larger left) B (bigger right)⟩
  · rintro A ⟨G, selected, inside⟩ B subset
    exact ⟨G, selected, (proper G selected).2.2.2 A inside B subset⟩
abbrev NonemptyFilterChainUnionProper := @p151_l06

theorem theorem_7_3_1 {family : Set (Set X)} (base : IsFilterBase family) :
    ∃ ultra : Ultrafilter X, family ⊆ ultra.sets := by
  let allowed := {F : Set (Set X) | IsProperFilter F ∧ family ⊆ F}
  have initial : (BaseFilter base).sets ∈ allowed :=
    ⟨problem_3_2_2 base, fun A member => ⟨A, member, Subset.rfl⟩⟩
  have bound : ∀ C ⊆ allowed, IsChain (· ⊆ ·) C → C.Nonempty →
      ∃ U ∈ allowed, ∀ F ∈ C, F ⊆ U := by
    intro C inside ordered inhabited
    obtain ⟨F, selected⟩ := inhabited
    exact ⟨⋃₀ C, ⟨p151_l06 ⟨F,selected⟩ ordered (fun _ member => (inside member).1),
      (inside selected).2.trans (subset_sUnion_of_mem selected)⟩, fun _ => subset_sUnion_of_mem⟩
  obtain ⟨U, _, maximal⟩ := zorn_subset_nonempty allowed bound _ initial
  obtain ⟨F, proper, same⟩ := (p051_l38 U).1 maximal.1.1
  subst U
  refine ⟨⟨F, proper, ?_⟩, maximal.1.2⟩
  intro G good finer
  exact maximal.2 (show G.sets ∈ allowed from
    ⟨(p051_l38 _).2 ⟨G, good, rfl⟩, maximal.1.2.trans finer⟩) finer
abbrev ExtendBaseToUltrafilter := @theorem_7_3_1

theorem theorem_7_3_2 (ultra : Ultrafilter X) (S : Set X) : S ∈ ultra ∨ Sᶜ ∈ ultra :=
  ultra.mem_or_compl_mem S
abbrev UltrafilterDecidesEverySubset := @theorem_7_3_2

theorem theorem_7_3_3 {ι : Type*} {family : ι → Set X}
    (finite : FiniteIntersectionProperty family) :
    ∃ ultra : Ultrafilter X, ∀ i, family i ∈ ultra := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl empty =>
    obtain ⟨point, _⟩ := finite ∅
    exact ⟨pure point, isEmptyElim⟩
  | inr inhabited =>
    obtain ⟨ultra, includes⟩ := theorem_7_3_1 (problem_5_4_8 finite)
    exact ⟨ultra, fun i => by simpa using includes (mem_range_self ({i} : Finset ι))⟩
abbrev FiniteIntersectionsGiveUltrafilter := @theorem_7_3_3

theorem theorem_7_3_4 {f : X → Y} (onto : Function.Surjective f) (ultra : Ultrafilter X) :
    DirectImages f ultra.sets = (ultra.map f).sets := by
  ext S
  constructor
  · rintro ⟨A, member, rfl⟩
    change f ⁻¹' (f '' A) ∈ (ultra : Filter X)
    exact mem_of_superset member (subset_preimage_image f A)
  · exact fun member => ⟨f ⁻¹' S, member, image_preimage_eq S onto⟩
abbrev OntoDirectImagesAreUltrafilter := @theorem_7_3_4

theorem theorem_7_3_5 [TopologicalSpace X] {ultra : Ultrafilter X} {x : X}
    (clusters : ClusterPt x ultra) : (ultra : Filter X) ≤ 𝓝 x :=
  Ultrafilter.clusterPt_iff.1 clusters
abbrev UltrafilterClusterIsLimit := @theorem_7_3_5

theorem theorem_7_3_6 [TopologicalSpace X] :
    CompactSpace X ↔ ∀ ultra : Ultrafilter X, ∃ x, (ultra : Filter X) ≤ 𝓝 x := by
  rw [← isCompact_univ_iff, isCompact_iff_ultrafilter_le_nhds]
  simp
abbrev CompactByUltrafilters := @theorem_7_3_6

theorem problem_7_3_1 (point : X) : ∃ ultra : Ultrafilter X, ↑ultra = DiscreteFilter point :=
  ⟨pure point, rfl⟩
abbrev PointFilterIsUltra := @problem_7_3_1

theorem problem_7_3_2 {ι : Type*} [Finite ι] {ultra : Ultrafilter X} {sets : ι → Set X}
    (covers : (⋃ i, sets i) ∈ ultra) : ∃ i, sets i ∈ ultra := by
  have some : ∀ᶠ x in (ultra : Filter X), ∃ i, x ∈ sets i :=
    mem_of_superset covers fun _ member => mem_iUnion.1 member
  exact Ultrafilter.eventually_exists_iff.1 some
abbrev FiniteUnionInUltrafilter := @problem_7_3_2

theorem problem_7_3_3_hint {ultra : Ultrafilter X} (extendsCofinite : (ultra : Filter X) ≤ cofinite)
    (point : X) : ({point} : Set X) ∉ ultra :=
  fun member => compl_notMem (show {point} ∈ (ultra : Filter X) from member)
    (extendsCofinite (finite_singleton point).compl_mem_cofinite)
abbrev CofiniteExtensionsAvoidSingletons := @problem_7_3_3_hint

theorem problem_7_3_3 : ∃ ultra : Ultrafilter ℕ, (⋃ n : ℕ, {n}) ∈ ultra ∧
    ∀ n, ({n} : Set ℕ) ∉ ultra := by
  refine ⟨hyperfilter ℕ, ?_, problem_7_3_3_hint hyperfilter_le_cofinite⟩
  have covers : (⋃ n : ℕ, {n}) = univ := eq_univ_of_forall fun n => mem_iUnion.2 ⟨n,rfl⟩
  rw [covers]
  exact univ_mem
abbrev InfiniteUnionEscapesUltrafilterChoice := problem_7_3_3

theorem decide_sets {F : Filter X} [F.NeBot] (decides : ∀ A : Set X, A ∈ F ∨ Aᶜ ∈ F) :
    ∃ ultra : Ultrafilter X, (ultra : Filter X) = F :=
  ⟨Ultrafilter.ofComplNotMemIff F fun A =>
    ⟨(decides A).resolve_right, fun member => compl_notMem member⟩, rfl⟩

theorem problem_7_3_4 (F : Filter X) [F.NeBot] :
    (∃ ultra : Ultrafilter X, (ultra : Filter X) = F) ↔
      ∀ A B : Set X, A ∪ B ∈ F → A ∈ F ∨ B ∈ F := by
  constructor
  · rintro ⟨ultra, rfl⟩ _ _ member
    exact Ultrafilter.union_mem_iff.1 member
  · exact fun prime => decide_sets fun A => prime A Aᶜ (by simp)
abbrev BinaryUnionTestForUltrafilters := @problem_7_3_4

theorem problem_7_3_101 : ∃ ultra : Ultrafilter ℝ, ultra ≠ pure 0 ∧ (ultra : Filter ℝ) ≤ 𝓝 0 := by
  let ultra := Ultrafilter.of (𝓝[>] (0 : ℝ))
  have finer : (ultra : Filter ℝ) ≤ 𝓝[>] 0 := Ultrafilter.of_le _
  refine ⟨ultra, fun same => ?_, finer.trans nhdsWithin_le_nhds⟩
  have member : Ioi (0 : ℝ) ∈ ultra := finer self_mem_nhdsWithin
  simpa [same] using member
abbrev NonprincipalUltrafilterTendingToZero := problem_7_3_101

theorem problem_7_3_212 {K : Type*} [DivisionRing K] [TopologicalSpace K]
    [IsTopologicalRing K] [CompactSpace K] [T2Space K] : Finite K :=
  DivisionRing.finite_of_compactSpace_of_t2Space
abbrev CompactHausdorffDivisionRingFinite := @problem_7_3_212

end Wilansky.TopologyForAnalysis.Chapter07
