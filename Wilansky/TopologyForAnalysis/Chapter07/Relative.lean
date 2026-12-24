import Wilansky.TopologyForAnalysis.Chapter07.Clusters
import Wilansky.TopologyForAnalysis.Chapter05.CompactFilters
import Wilansky.TopologyForAnalysis.Chapter06.SimpleExtensions

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Set Filter Topology Chapter03 Chapter05 Chapter06
variable {X Y : Type*} [original : TopologicalSpace X] [TopologicalSpace Y] {S : Set X}

def AmbientClusters (S : Set X) := ∀ family : Set (Set X), IsFilterBase family →
  (∀ A ∈ family, A ⊆ S) → ∃ x, BaseCluster x family

theorem problem_7_1_201 (compact : RelativelyCompact S) : AmbientClusters S := by
  intro family base supported
  letI := baseProper base
  obtain ⟨A, member⟩ := base.inhabited
  obtain ⟨point, _, cluster⟩ := IsCompact.exists_clusterPt compact (f := BaseFilter base)
    (le_principal_iff.2 ⟨A, member, (supported A member).trans subset_closure⟩)
  exact ⟨point, (problem_7_1_1 base).1 cluster⟩
abbrev RelativeCompactnessGivesAmbientClusters := @problem_7_1_201

theorem problem_7_1_202 [RegularSpace X] (clusters : AmbientClusters S) :
    RelativelyCompact S := by
  intro F proper supported
  let family := {A : Set X | ∃ U ∈ F, IsOpen U ∧ A = U ∩ S}
  have whole : S ∈ family := ⟨univ, univ_mem, isOpen_univ, (univ_inter S).symm⟩
  have base : IsFilterBase family := by
    refine ⟨⟨S, whole⟩, ?_, ?_⟩
    · rintro _ ⟨U, member, opened, rfl⟩
      obtain ⟨point, inside, adherent⟩ := Filter.nonempty_of_mem
        (inter_mem member (le_principal_iff.1 supported))
      exact mem_closure_iff_nhds.1 adherent U (opened.mem_nhds inside)
    · rintro _ ⟨U, first, left, rfl⟩ _ ⟨V, second, right, rfl⟩
      exact ⟨_, ⟨U ∩ V, inter_mem first second, left.inter right, rfl⟩,
        fun _ member => ⟨⟨member.1.1, member.2⟩, member.1.2, member.2⟩⟩
  obtain ⟨point, cluster⟩ := clusters family base (by
    rintro _ ⟨_, _, _, rfl⟩; exact inter_subset_right)
  refine ⟨point, cluster S whole, clusterPt_iff_nonempty.2 ?_⟩
  intro U near V member
  obtain ⟨K, around, closed, inside⟩ := exists_mem_nhds_isClosed_subset near
  by_contra absent
  have outside : Kᶜ ∈ F := mem_of_superset member fun y there here =>
    absent ⟨y, inside here, there⟩
  obtain ⟨y, left, right, _⟩ := mem_closure_iff_nhds.1
    (cluster _ ⟨Kᶜ, outside, closed.isOpen_compl, rfl⟩) K around
  exact right left
abbrev AmbientClustersCompactifyClosure := @problem_7_1_202

theorem extension_counterexample [CompactSpace X] [T2Space X] (dense : Dense S)
    (notOpen : ¬ IsOpen S) : @T2Space X (SimpleExtension original S) ∧
    @AmbientClusters X (SimpleExtension original S) S ∧
    ¬ @RelativelyCompact X (SimpleExtension original S) S := by
  have retained (A : Set X) (inside : A ⊆ S) (point : X) (limit : point ∈ closure A) :
      point ∈ @closure X (SimpleExtension original S) A := by
    apply (@mem_closure_iff_nhds X (SimpleExtension original S) point A).2
    intro U near
    by_cases member : point ∈ S
    · rw [p111_l31 member, mem_inf_principal] at near
      obtain ⟨y, implication, inA⟩ := mem_closure_iff_nhds.1 limit _ near
      exact ⟨y, implication (inside inA), inA⟩
    · rw [p111_l37 member] at near
      exact mem_closure_iff_nhds.1 limit _ near
  refine ⟨t2Space_antitone inf_le_left inferInstance, ?_, fun compact => ?_⟩
  · intro family base supported
    obtain ⟨point, cluster⟩ := problem_7_1_201 (S := S) isClosed_closure.isCompact
      family base supported
    exact ⟨point, fun A member => retained A (supported A member) point (cluster _ member)⟩
  have all : @closure X (SimpleExtension original S) S = univ :=
    eq_univ_of_forall fun point => retained S Subset.rfl point (dense point)
  unfold RelativelyCompact p107_l64 at compact
  rw [all, @isCompact_univ_iff X (SimpleExtension original S)] at compact
  exact notOpen (p111_l23.1 (p104_l14 inf_le_left compact inferInstance))

def intervalRationals : Set unitInterval := {x | (x : ℝ) ∈ range ((↑) : ℚ → ℝ)}

theorem problem_7_1_203 :
    letI := SimpleExtension (inferInstance : TopologicalSpace unitInterval) intervalRationals
    T2Space unitInterval ∧ AmbientClusters intervalRationals ∧
      ¬ RelativelyCompact intervalRationals := by
  apply extension_counterexample
  · intro point
    apply mem_closure_iff.2
    intro U opened inside
    obtain ⟨V, ordinary, rfl⟩ := isOpen_induced_iff.1 opened
    have near : (point : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]; exact point.property
    obtain ⟨x, ⟨member, bounds⟩, rational⟩ := (show Dense (range ((↑) : ℚ → ℝ)) from
      Rat.denseRange_cast).inter_open_nonempty _ (ordinary.inter isOpen_Ioo)
      (mem_closure_iff.1 near _ ordinary inside)
    exact ⟨⟨x, Ioo_subset_Icc_self bounds⟩, member, rational⟩
  · intro opened
    obtain ⟨V, ordinary, equality⟩ := isOpen_induced_iff.1 opened
    have zero : (0 : ℝ) ∈ V := by
      change (0 : unitInterval) ∈ Subtype.val ⁻¹' V
      rw [equality]
      exact ⟨0, by simp⟩
    have near : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by simp [closure_Ioo zero_ne_one]
    obtain ⟨x, ⟨member, bounds⟩, irrational⟩ := dense_irrational.inter_open_nonempty _
      (ordinary.inter isOpen_Ioo) (mem_closure_iff.1 near _ ordinary zero)
    have rational : (⟨x, Ioo_subset_Icc_self bounds⟩ : unitInterval) ∈ intervalRationals :=
      equality ▸ (show (⟨x, Ioo_subset_Icc_self bounds⟩ : unitInterval) ∈ Subtype.val ⁻¹' V
        from member)
    exact irrational rational
abbrev RationalIntervalExtensionSeparatesRelativeTests := problem_7_1_203

def problem_7_1_209_def (f : X → Y) :=
  Continuous f ∧ IsClosedMap f ∧ ∀ y, IsCompact (f ⁻¹' {y})
abbrev PerfectMap := @problem_7_1_209_def

theorem problem_7_1_209 [RegularSpace X] {f : X → Y} (perfect : PerfectMap f)
    (onto : Function.Surjective f) : RegularSpace Y := by
  obtain ⟨regular, closed, compact⟩ := perfect
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro y U near
  have pull : f ⁻¹' U ∈ 𝓝ˢ (f ⁻¹' {y}) := by
    rw [← closed.comap_nhds_eq regular]
    exact preimage_mem_comap near
  obtain ⟨K, around, closedK, inside⟩ := theorem_5_4_6_b (compact y) pull
  rw [← closed.comap_nhds_eq regular, mem_comap] at around
  obtain ⟨V, member, covers⟩ := around
  refine ⟨f '' K, mem_of_superset member ?_, closed _ closedK, image_subset_iff.2 inside⟩
  intro z there
  obtain ⟨point, rfl⟩ := onto z
  exact mem_image_of_mem f (covers there)
abbrev PerfectSurjectionPreservesRegularity := @problem_7_1_209

end Wilansky.TopologyForAnalysis.Chapter07
