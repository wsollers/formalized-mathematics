import Wilansky.TopologyForAnalysis.Chapter06.Quotients
import Wilansky.TopologyForAnalysis.Chapter07.SmallPairs
import Wilansky.TopologyForAnalysis.Chapter10.Metrization

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter02 Chapter04 Chapter07 Chapter10
variable {M Y : Type*} [MetricSpace M] [TopologicalSpace Y] [T2Space Y]

namespace UniformQuotients

private theorem compactCore (uniform : ∀ g : C(M,ℝ), UniformContinuous g) :
    IsCompact {x : M | ¬ IsOpen ({x} : Set M)} := by
  apply isCompact_iff_isSeqCompact.mpr
  intro u nonisolated
  have partners (n : ℕ) : ∃ y, dist y (u n) < reciprocal n ∧ y ≠ u n := by
    by_contra! only
    exact nonisolated n (Metric.isOpen_singleton_iff.mpr ⟨_,reciprocalPositive n,only⟩)
  choose v near different using partners
  have pairs : SmallPairs u v := by
    refine ⟨fun n => dist_pos.mpr (different n).symm,?_⟩
    have limit : Tendsto reciprocal atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds limit
      (fun _ => dist_nonneg) (fun n => by rw [dist_comm]; exact (near n).le)
  obtain ⟨x,cluster⟩ := problem_7_1_117.mp (problem_4_3_203.mp uniform) u v pairs
  obtain ⟨s,rises,limit⟩ := MapClusterPt.tendsto_subseq cluster
  refine ⟨x,?_,s,rises,limit⟩
  intro isolated
  obtain ⟨n,hit⟩ := (limit.eventually (isolated.mem_nhds (mem_singleton x))).exists
  exact nonisolated (s n) ((show u (s n) = x from hit).symm ▸ isolated)

-- Finite unions of balls from finite nets suffice around *any* compact
-- part of K. No countable base on the whole metric space is needed.
open Metric in
private theorem neighborhoods {K : Set M} (compact : IsCompact K) :
    ∃ V : ℕ → Set M, (∀ n, IsOpen (V n)) ∧
      ∀ S ⊆ K, IsCompact S → ∀ W : Set M, IsOpen W → S ⊆ W → ∃ n, S ⊆ V n ∧ V n ⊆ W := by
  choose centers _inside finite covers using fun n =>
    finite_cover_balls_of_compact compact (reciprocalPositive n)
  let B := ⋃ n, (fun x => ball x (reciprocal n)) '' centers n
  have small : B.Countable := countable_iUnion fun n => ((finite n).image _).countable
  have opened : ∀ U ∈ B, IsOpen U := by
    intro U member
    obtain ⟨n,x,_,rfl⟩ := mem_iUnion.mp member
    exact isOpen_ball
  let families := {T : Set (Set M) | T.Finite ∧ T ⊆ B}
  haveI : Countable families := (countable_setOf_finite_subset small).to_subtype
  haveI : Nonempty families := ⟨⟨∅,finite_empty,empty_subset _⟩⟩
  obtain ⟨list,onto⟩ := exists_surjective_nat families
  refine ⟨fun n => ⋃₀ (list n).val,fun n => isOpen_sUnion fun U h =>
    opened U ((list n).property.2 h),?_⟩
  intro S inside closed W openW sub
  let usable := {U ∈ B | U ⊆ W}
  have cover : S ⊆ ⋃ U ∈ usable, U := by
    intro x member
    obtain ⟨r,positive,within⟩ := Metric.mem_nhds_iff.mp (openW.mem_nhds (sub member))
    obtain ⟨n,tiny⟩ := smallReciprocal (half_pos positive)
    obtain ⟨a,ha,hit⟩ := mem_iUnion₂.mp (covers n (inside member))
    refine mem_iUnion₂.mpr ⟨ball a (reciprocal n),⟨mem_iUnion.mpr ⟨n,a,ha,rfl⟩,?_⟩,hit⟩
    intro z hz
    apply within
    rw [mem_ball] at hz hit ⊢
    linarith [dist_triangle_right z x a]
  obtain ⟨T,chosen,few,all⟩ := closed.elim_finite_subcover_image (b := usable) (c := id)
    (fun U h => opened U h.1) cover
  obtain ⟨n,eq⟩ := onto ⟨T,few,fun _ h => (chosen h).1⟩
  refine ⟨n,?_⟩
  change S ⊆ ⋃₀ (list n).val ∧ ⋃₀ (list n).val ⊆ W
  rw [eq]
  refine ⟨?_,sUnion_subset fun _ h => (chosen h).2⟩
  intro x hx
  obtain ⟨U,hU,hit⟩ := mem_iUnion₂.mp (all hx)
  exact mem_sUnion.mpr ⟨U,hU,hit⟩

private theorem metrize {C : Set Y} (compact : IsCompact C)
    (isolated : ∀ y ∉ C, IsOpen ({y} : Set Y)) (U : ℕ → Set Y)
    (opened : ∀ n, IsOpen (U n))
    (refineAt : ∀ y ∈ C, ∀ W : Set Y, IsOpen W → y ∈ W → ∃ n, y ∈ U n ∧ U n ⊆ W)
    (refineAll : ∀ y ∉ C, ∃ n, C ⊆ U n ∧ y ∉ U n) : MetrizableSpace Y := by
  have regular : RegularSpace Y := by
    apply RegularSpace.of_exists_mem_nhds_isClosed_subset
    intro y N near
    obtain ⟨W,inside,openW,hit⟩ := mem_nhds_iff.mp near
    obtain ⟨A,V,openA,openV,large,around,apart⟩ :=
      (compact.diff openW).separation_of_notMem (x := y) (fun h => h.2 hit)
    refine ⟨_,mem_of_superset ((openV.inter openW).mem_nhds ⟨around,hit⟩) subset_closure,
      isClosed_closure,?_⟩
    intro z adherent
    apply inside
    by_contra miss
    by_cases member : z ∈ C
    · obtain ⟨w,ha,hv,_⟩ := mem_closure_iff.mp adherent A openA (large ⟨member,miss⟩)
      exact disjoint_left.mp apart ha hv
    · obtain ⟨w,eq,_,hw⟩ := mem_closure_iff.mp adherent _ (isolated z member) rfl
      exact miss ((show w = z from eq) ▸ hw)
  -- Along with U n take the isolated points it misses, but only when
  -- U n covers the entire compact core.
  let D (n : ℕ) := {y : Y | C ⊆ U n ∧ y ∉ U n}
  have outside (n) (y : D n) : y.val ∉ C := fun h => y.property.2 (y.property.1 h)
  let points (n) (y : D n) := ({y.val} : Set Y)
  have sparse (n) : LocallyFinite (points n) := by
    intro y
    by_cases member : y ∈ C
    · by_cases cover : C ⊆ U n
      · refine ⟨_,(opened n).mem_nhds (cover member),Set.Subsingleton.finite ?_⟩
        rintro a ⟨z,eq,hz⟩
        exact (a.property.2 ((show z = a.val from eq) ▸ hz)).elim
      · refine ⟨univ,univ_mem,Set.Subsingleton.finite ?_⟩
        intro a _
        exact (cover a.property.1).elim
    · refine ⟨_,(isolated y member).mem_nhds rfl,Set.Subsingleton.finite ?_⟩
      rintro a ⟨z,ha,hz⟩ b ⟨w,hb,hw⟩
      exact Subtype.ext ((show z = a.val from ha).symm.trans
        ((show z = y from hz).trans ((show w = y from hw).symm.trans hb)))
  let layer (n : ℕ) := range (Option.elim' (U n) (points n))
  have basis : IsTopologicalBasis (⋃ n, layer n) := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · intro V h
      obtain ⟨n,i,rfl⟩ := mem_iUnion.mp h
      cases i with
      | none => exact opened n
      | some a => exact isolated _ (outside n a)
    intro y W hit openW
    by_cases member : y ∈ C
    · obtain ⟨n,inside,sub⟩ := refineAt y member W openW hit
      exact ⟨U n,mem_iUnion.mpr ⟨n,none,rfl⟩,inside,sub⟩
    obtain ⟨n,full,miss⟩ := refineAll y member
    exact ⟨{y},mem_iUnion.mpr ⟨n,some ⟨y,full,miss⟩,rfl⟩,rfl,singleton_subset_iff.mpr hit⟩
  haveI : PseudoMetrizableSpace Y := theorem_10_3_1.mpr
    ⟨regular,_,basis,layer,rfl,fun n => (example_10_2_4_insert (sparse n) (U n)).on_range⟩
  infer_instance

end UniformQuotients

theorem p369_l69 {q : M → Y} (quotient : IsQuotientMap q)
    (uniform : ∀ g : C(M,ℝ), UniformContinuous g) : MetrizableSpace Y := by
  let K := {x : M | ¬ IsOpen ({x} : Set M)}
  have compact : IsCompact K := UniformQuotients.compactCore uniform
  have isolated (x : M) (miss : x ∉ K) : IsOpen ({x} : Set M) := not_not.mp miss
  obtain ⟨V,openV,small⟩ := UniformQuotients.neighborhoods compact
  -- An image need not be open. Discard the values with a nonisolated
  -- representative outside V; all remaining representatives are easy.
  let U (n : ℕ) := (q '' V n) \ (q '' (K \ V n))
  refine UniformQuotients.metrize (compact.image quotient.continuous) ?_ U ?_ ?_ ?_
  · intro y miss
    apply quotient.isCoinducing.isOpen_preimage.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hit
    have outside : x ∉ K := fun hx => miss ⟨x,hx,hit⟩
    exact mem_of_superset ((isolated x outside).mem_nhds rfl) (singleton_subset_iff.mpr hit)
  · intro n
    apply quotient.isCoinducing.isOpen_preimage.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hit
    by_cases member : x ∈ K
    · have hx : x ∈ V n := by
        by_contra outside
        exact hit.2 ⟨x,⟨member,outside⟩,rfl⟩
      have closed := ((compact.diff (openV n)).image quotient.continuous).isClosed
      exact inter_mem (mem_of_superset ((openV n).mem_nhds hx) (subset_preimage_image q _))
        ((closed.isOpen_compl.preimage quotient.continuous).mem_nhds hit.2)
    · exact mem_of_superset ((isolated x member).mem_nhds rfl) (singleton_subset_iff.mpr hit)
  · rintro _ ⟨x,member,rfl⟩ W openW hit
    obtain ⟨n,full,sub⟩ := small (K ∩ q ⁻¹' {q x}) inter_subset_left
      (compact.inter_right (isClosed_singleton.preimage quotient.continuous))
      _ (openW.preimage quotient.continuous) (by
        rintro z ⟨_,eq⟩
        change q z ∈ W
        rwa [show q z = q x from eq])
    refine ⟨n,⟨⟨x,full ⟨member,rfl⟩,rfl⟩,?_⟩,fun _ h => image_subset_iff.mpr sub h.1⟩
    rintro ⟨z,⟨hz,miss⟩,eq⟩
    exact miss (full ⟨hz,eq⟩)
  · intro y miss
    obtain ⟨n,full,sub⟩ := small K Subset.rfl compact (q ⁻¹' {y}ᶜ)
      (isOpen_compl_singleton.preimage quotient.continuous)
      (fun x hx eq => miss ⟨x,hx,eq⟩)
    refine ⟨n,?_,fun hit => (image_subset_iff.mpr sub hit.1) rfl⟩
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨⟨x,full hx,rfl⟩,?_⟩
    rintro ⟨z,⟨hz,away⟩,_⟩
    exact away (full hz)
abbrev HausdorffQuotientOfUniformRealTestMetric := @p369_l69

end Wilansky.TopologyForAnalysis.Appendix
