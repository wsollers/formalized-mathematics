import Wilansky.TopologyForAnalysis.Chapter05.CompactExamples
import Wilansky.TopologyForAnalysis.Chapter05.CompactMaps
import Wilansky.TopologyForAnalysis.Chapter06.QuotientTests
import Wilansky.TopologyForAnalysis.Chapter10.BaseCodes
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Compactness.CountablyCompact

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}

theorem p355_l13 (proper : IsProperMap f) {K : Set Y} (compact : IsCompact K) :
    IsCompact (f ⁻¹' K) := proper.isCompact_preimage compact
abbrev PerfectPreimageCompact := @p355_l13

theorem p359_l21 (proper : IsProperMap f) {K : Set Y} (small : IsCountablyCompact K) :
    IsCountablyCompact (f ⁻¹' K) := by
  intro family nonempty countable supported
  have projected : map f family ≤ 𝓟 K := by
    rw [map_le_iff_le_comap,comap_principal]
    exact supported
  obtain ⟨y,member,adherent⟩ := small projected
  obtain ⟨x,rfl,cluster⟩ := proper.clusterPt_of_mapClusterPt adherent
  exact ⟨x,member,cluster⟩
abbrev PerfectPreimagesCountablyCompact := @p359_l21

theorem p359_l30 [CompactSpace X] [CountablyCompactSpace Y] :
    CountablyCompactSpace (X × Y) :=
  isCountablyCompact_univ_iff.mp
    (p359_l21 isProperMap_snd_of_compactSpace CountablyCompactSpace.isCountablyCompact_univ)
abbrev CompactTimesCountablyCompact := @p359_l30

theorem p366_l71 (proper : IsProperMap f) {K : Set Y} (small : IsLindelof K) :
    IsLindelof (f ⁻¹' K) := by
  intro family nonempty countableIntersections supported
  have projected : map f family ≤ 𝓟 K := by
    rw [map_le_iff_le_comap,comap_principal]
    exact supported
  obtain ⟨y,member,adherent⟩ := small projected
  obtain ⟨x,rfl,cluster⟩ := proper.clusterPt_of_mapClusterPt adherent
  exact ⟨x,member,cluster⟩
abbrev PerfectPreimagesLindelof := @p366_l71

theorem p366_l41 [LindelofSpace X] [CompactSpace Y] : LindelofSpace (X × Y) :=
  isLindelof_univ_iff.mp (p366_l71 isProperMap_fst_of_compactSpace isLindelof_univ)
abbrev LindelofTimesCompact := @p366_l41

private theorem pushSeparation (closed : IsClosedMap f) (onto : Function.Surjective f)
    {A B : Set Y} (apart : SeparatedNhds (f ⁻¹' A) (f ⁻¹' B)) : SeparatedNhds A B := by
  obtain ⟨U,V,openU,openV,left,right,separate⟩ := apart
  refine ⟨(f '' Uᶜ)ᶜ,(f '' Vᶜ)ᶜ,(closed _ openU.isClosed_compl).isOpen_compl,
    (closed _ openV.isClosed_compl).isOpen_compl,?_,?_,disjoint_left.mpr ?_⟩
  · rintro _ member ⟨x,outside,rfl⟩
    exact outside (left member)
  · rintro _ member ⟨x,outside,rfl⟩
    exact outside (right member)
  · intro y first second
    obtain ⟨x,rfl⟩ := onto y
    have inU : x ∈ U := by
      by_contra outside
      exact first ⟨x,outside,rfl⟩
    exact second ⟨x,disjoint_left.mp separate inU,rfl⟩

private theorem closedImagePoints [T1Space X] (closed : IsClosedMap f)
    (onto : Function.Surjective f) : T1Space Y := by
  constructor
  intro y
  obtain ⟨x,rfl⟩ := onto y
  simpa using closed {x} isClosed_singleton

theorem p370_l12 [NormalSpace X] (regular : Continuous f) (closed : IsClosedMap f)
    (onto : Function.Surjective f) : NormalSpace Y := by
  constructor
  intro A B first second disjoint
  exact pushSeparation closed onto (normal_separation (first.preimage regular)
    (second.preimage regular) (disjoint.preimage f))
abbrev NormalityDescendsAlongClosedSurjections := @p370_l12

theorem p383_l07 [T4Space X] (regular : Continuous f) (closed : IsClosedMap f)
    (onto : Function.Surjective f) : T4Space Y := by
  letI := closedImagePoints closed onto
  letI := p370_l12 regular closed onto
  infer_instance
abbrev ClosedSurjectiveImagesTFour := @p383_l07

theorem p381_l35 [T2Space X] (proper : IsProperMap f) (onto : Function.Surjective f) :
    T2Space Y := by
  constructor
  intro x y different
  have apart : Disjoint ({x} : Set Y) {y} := disjoint_singleton.mpr different
  obtain ⟨U,V,left,right,first,second,disjoint⟩ := pushSeparation proper.isClosedMap onto
    (A := {x}) (B := {y}) (SeparatedNhds.of_isCompact_isCompact
      (proper.isCompact_preimage isCompact_singleton)
      (proper.isCompact_preimage isCompact_singleton) (apart.preimage f))
  exact ⟨U,V,left,right,first rfl,second rfl,disjoint⟩
abbrev PerfectImagesHausdorff := @p381_l35

theorem p375_l08 [RegularSpace X] (proper : IsProperMap f) (onto : Function.Surjective f) :
    RegularSpace Y := by
  apply RegularSpace.of_exists_mem_nhds_isClosed_subset
  intro y N near
  obtain ⟨U,small,opened,member⟩ := mem_nhds_iff.mp near
  have compact : IsCompact (f ⁻¹' {y}) := proper.isCompact_preimage isCompact_singleton
  obtain ⟨V,openV,contains,bound⟩ := compact.exists_isOpen_closure_subset
    ((opened.preimage proper.continuous).mem_nhdsSet.mpr (preimage_mono (singleton_subset_iff.mpr member)))
  refine ⟨f '' closure V,?_,proper.isClosedMap _ isClosed_closure,?_⟩
  · have hit : y ∈ (f '' Vᶜ)ᶜ := by
      rintro ⟨x,outside,rfl⟩
      exact outside (contains rfl)
    apply Filter.mem_of_superset
      ((proper.isClosedMap _ openV.isClosed_compl).isOpen_compl.mem_nhds hit)
    intro z inside
    obtain ⟨x,rfl⟩ := onto z
    exact ⟨x,subset_closure (by by_contra outside; exact inside ⟨x,outside,rfl⟩),rfl⟩
  · rintro _ ⟨x,inside,rfl⟩
    exact small (bound inside)
abbrev PerfectImagesRegular := @p375_l08

theorem p382_l07 [T3Space X] (proper : IsProperMap f) (onto : Function.Surjective f) :
    T3Space Y := by
  haveI := p381_l35 proper onto
  haveI := p375_l08 proper onto
  infer_instance
abbrev PerfectImagesTThree := @p382_l07

theorem p383_l09 [T4Space X] (proper : IsProperMap f) (onto : Function.Surjective f) :
    T4Space Y := p383_l07 proper.continuous proper.isClosedMap onto
abbrev PerfectImagesTFour := @p383_l09

theorem p382_l73 [T4Space X] (regular : Continuous f) (closed : IsClosedMap f)
    (_opened : IsOpenMap f) (onto : Function.Surjective f) : T35Space Y := by
  haveI := p383_l07 regular closed onto
  infer_instance
abbrev OpenAndClosedImagesOfTFourAreTychonoff := @p382_l73

open Chapter06 Chapter10

private theorem firstCountableRationalExtension : @FirstCountableTopology ℝ rationalExtension := by
  refine @FirstCountableTopology.mk ℝ rationalExtension fun x => ?_
  unfold rationalExtension
  by_cases member : x ∈ range ((↑) : ℚ → ℝ)
  · rw [p111_l31 member]
    infer_instance
  rw [p111_l37 member]
  infer_instance

theorem p378_l54 : @T2Space ℝ rationalExtension ∧ ¬ @PseudoMetrizableSpace ℝ rationalExtension ∧
    ∃ (M : Type) (_ : MetricSpace M) (q : M → ℝ), Continuous[inferInstance,rationalExtension] q ∧
      @IsOpenMap M ℝ inferInstance rationalExtension q ∧ Function.Surjective q := by
  letI := rationalExtension
  haveI := p111_l42.1
  haveI := firstCountableRationalExtension
  obtain ⟨q,continuous,opened,onto⟩ := problem_10_1_201 (X := ℝ)
  refine ⟨p111_l42.1,?_,BaseCode ℝ,inferInstance,q,continuous,opened,onto⟩
  intro pseudo
  letI := pseudoMetrizableSpacePseudoMetric ℝ
  exact p111_l42.2 inferInstance
abbrev OpenMetricImageHausdorffNotPseudometrizable := p378_l54

theorem p378_l71 : @T2Space ℝ rationalExtension ∧ ¬ @PseudoMetrizableSpace ℝ rationalExtension ∧
    ∃ (M : Type) (_ : MetricSpace M) (q : M → ℝ),
      @IsQuotientMap M ℝ inferInstance rationalExtension q := by
  letI := rationalExtension
  obtain ⟨hausdorff,failure,M,metric,q,continuous,opened,onto⟩ := p378_l54
  exact ⟨hausdorff,failure,M,metric,q,theorem_6_5_1 continuous opened onto⟩
abbrev MetricQuotientHausdorffNotPseudometrizable := p378_l71

theorem p370_l23 : ¬ @NormalSpace ℝ rationalExtension ∧
    ∃ (M : Type) (_ : TopologicalSpace M) (q : M → ℝ),
      NormalSpace M ∧ @IsQuotientMap M ℝ inferInstance rationalExtension q := by
  obtain ⟨hausdorff,_,M,metric,q,quotient⟩ := p378_l71
  refine ⟨?_,M,inferInstance,q,inferInstance,quotient⟩
  letI := rationalExtension
  exact fun _ => p111_l42.2 inferInstance
abbrev NormalSpaceCanHaveNonnormalQuotient := p370_l23

theorem p382_l17 : @T2Space ℝ rationalExtension ∧ ¬ @T3Space ℝ rationalExtension ∧
    ∃ (M : Type) (_ : TopologicalSpace M) (q : M → ℝ),
      T35Space M ∧ @IsQuotientMap M ℝ inferInstance rationalExtension q := by
  obtain ⟨hausdorff,_,M,metric,q,quotient⟩ := p378_l71
  refine ⟨hausdorff,?_,M,inferInstance,q,inferInstance,quotient⟩
  letI := rationalExtension
  exact fun _ => p111_l42.2 inferInstance
abbrev TychonoffQuotientHausdorffNotRegular := p382_l17

theorem p382_l81 : @T2Space ℝ rationalExtension ∧ ¬ @T35Space ℝ rationalExtension ∧
    ∃ (M : Type) (_ : TopologicalSpace M) (q : M → ℝ),
      T35Space M ∧ @IsQuotientMap M ℝ inferInstance rationalExtension q := by
  letI := rationalExtension
  exact ⟨p382_l17.1,fun _ => p382_l17.2.1 inferInstance,p382_l17.2.2⟩
abbrev TychonoffQuotientHausdorffNotTychonoff := p382_l81

theorem p382_l53 : ¬ @T3Space ℝ rationalExtension ∧ ∀ x y : ℝ, x ≠ y →
    ∃ A ∈ @nhds ℝ rationalExtension x, ∃ B ∈ @nhds ℝ rationalExtension y,
      IsClosed[rationalExtension] A ∧ IsClosed[rationalExtension] B ∧ Disjoint A B := by
  refine ⟨p382_l17.2.1,?_⟩
  intro x y different
  obtain ⟨U,V,left,right,first,second,apart⟩ := t2_separation different
  obtain ⟨A,nearA,closedA,insideA⟩ := exists_mem_nhds_isClosed_subset (left.mem_nhds first)
  obtain ⟨B,nearB,closedB,insideB⟩ := exists_mem_nhds_isClosed_subset (right.mem_nhds second)
  have finer : rationalExtension ≤ (inferInstance : TopologicalSpace ℝ) := inf_le_left
  exact ⟨A,nhds_mono finer nearA,B,nhds_mono finer nearB,closedA.mono finer,closedB.mono finer,
    apart.mono insideA insideB⟩
abbrev DisjointClosedNeighborhoodsDoNotGiveRegularity := p382_l53

private theorem collapseClosed {S : Set X} (closed : IsClosed S) :
    IsClosedMap (ClassProjection (collapse S)) := by
  let q := ClassProjection (collapse S)
  intro A closedA
  apply (problem_6_5_4 (p125_l13 (collapse S)) _).mpr
  change IsClosed (q ⁻¹' (q '' A))
  -- Saturating a closed set adds the collapsed fiber exactly when the set meets it.
  by_cases meets : (A ∩ S).Nonempty
  · obtain ⟨a,inA,inS⟩ := meets
    have saturation : q ⁻¹' (q '' A) = A ∪ S := by
      ext x
      constructor
      · rintro ⟨y,member,same⟩
        rcases Quotient.exact same with rfl | both
        · exact Or.inl member
        exact Or.inr both.2
      rintro (member | hit)
      · exact mem_image_of_mem q member
      exact ⟨a,inA,Quotient.sound (.inr ⟨inS,hit⟩)⟩
    rw [saturation]
    exact closedA.union closed
  have saturation : q ⁻¹' (q '' A) = A := by
    refine Subset.antisymm ?_ (subset_preimage_image q A)
    rintro x ⟨y,member,same⟩
    rcases Quotient.exact same with rfl | both
    · exact member
    exact False.elim (meets ⟨y,member,both.1⟩)
  rw [saturation]
  exact closedA

theorem p367_l52 : ∃ (Y : Type) (_ : TopologicalSpace Y) (q : ℝ → Y),
    Continuous q ∧ IsClosedMap q ∧ Function.Surjective q ∧ ¬ LocallyCompactSpace Y := by
  let S := range ((↑) : ℕ → ℝ)
  let q := ClassProjection (collapse S)
  have quotient : IsQuotientMap q := p125_l13 (collapse S)
  have closed : IsClosedMap q := collapseClosed Nat.isClosedEmbedding_coe_real.isClosed_range
  refine ⟨_,inferInstance,q,quotient.continuous,closed,quotient.surjective,fun localSpace => ?_⟩
  obtain ⟨K,near,_,compact⟩ := local_compact_nhds (univ_mem : univ ∈ 𝓝 (q 0))
  -- A neighborhood of the collapsed class contains a separate point just
  -- to the right of each natural number.
  have pick (n : ℕ) : ∃ y : ℝ, (n : ℝ) < y ∧ y < (n : ℝ) + 1 ∧ q y ∈ K := by
    have same : q (n : ℝ) = q 0 :=
      Quotient.sound (.inr ⟨mem_range_self n,⟨0,Nat.cast_zero⟩⟩)
    have around : q ⁻¹' K ∈ 𝓝 (n : ℝ) :=
      quotient.continuous.continuousAt (by rw [same]; exact near)
    obtain ⟨a,b,⟨left,right⟩,inside⟩ := mem_nhds_iff_exists_Ioo_subset.mp around
    obtain ⟨y,above,below⟩ := exists_between (lt_min right (lt_add_one (n : ℝ)))
    exact ⟨y,above,(lt_min_iff.mp below).2,inside ⟨left.trans above,(lt_min_iff.mp below).1⟩⟩
  choose y above below hit using pick
  have ordered : StrictMono y := strictMono_nat_of_lt_succ fun n =>
    (below n).trans (by simpa only [Nat.cast_succ] using above (n+1))
  have outside (n : ℕ) : y n ∉ S := by
    rintro ⟨m,equal⟩
    have first : (n : ℝ) < m := (above n).trans_eq equal.symm
    have last : (m : ℝ) < ((n+1 : ℕ) : ℝ) := by rw [equal,Nat.cast_succ]; exact below n
    have : n < m := by exact_mod_cast first
    exact (Nat.not_lt_of_ge (Nat.succ_le_of_lt this)) (by exact_mod_cast last)
  have closedY : IsClosedMap y := by
    intro A _
    apply isClosed_of_closure_subset
    intro x adherent
    obtain ⟨N,large⟩ := exists_nat_gt (x + 1)
    have finite : (Iio (x+1) ∩ y '' A).Finite := by
      refine ((finite_Iio N).image y).subset ?_
      rintro _ ⟨small,n,_,rfl⟩
      exact ⟨n,mem_Iio.mpr (by exact_mod_cast ((above n).trans (mem_Iio.mp small)).trans large),rfl⟩
    exact (finite.isClosed.closure_subset
      (isOpen_Iio.inter_closure ⟨lt_add_one x,adherent⟩)).2
  have embedded : IsClosedEmbedding (q ∘ y) := by
    refine IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_of_discreteTopology
      ?_ (closed.comp closedY)
    intro n m equal
    rcases Quotient.exact (show q (y n) = q (y m) from equal) with same | both
    · exact ordered.injective same
    exact (outside n both.1).elim
  have small : IsCompact (range (q ∘ y)) :=
    compact.of_isClosed_subset embedded.isClosed_range (range_subset_iff.mpr hit)
  haveI : CompactSpace ℕ := isCompact_univ_iff.mp
    (embedded.isEmbedding.isCompact_iff.mpr (by rw [image_univ]; exact small))
  exact Chapter05.problem_5_4_13 (X := ℕ) inferInstance
abbrev ClosedImageOfLineNotLocallyCompact := p367_l52

theorem p381_l47 : ∃ (A B : Type) (_ : TopologicalSpace A) (_ : TopologicalSpace B) (q : A → B),
    T2Space A ∧ Continuous q ∧ IsClosedMap q ∧ Function.Surjective q ∧ ¬ T2Space B := by
  letI := rationalExtension
  have witness : ∃ S : Set ℝ, IsClosed S ∧ ¬ T2Space (ClassSpace (collapse S)) := by
    by_contra! separated
    apply p111_l42.2
    apply RegularSpace.of_exists_mem_nhds_isClosed_subset
    intro x N near
    obtain ⟨U,inside,opened,hit⟩ := mem_nhds_iff.mp near
    rcases (Uᶜ).eq_empty_or_nonempty with empty | ⟨y,miss⟩
    · rw [compl_empty_iff.mp empty] at inside
      exact ⟨univ,Filter.univ_mem,isClosed_univ,inside⟩
    haveI := separated Uᶜ opened.isClosed_compl
    let q := ClassProjection (collapse Uᶜ)
    have different : q x ≠ q y := by
      intro same
      rcases Quotient.exact same with rfl | both
      · exact miss hit
      exact both.1 hit
    obtain ⟨V,W,left,right,first,second,apart⟩ := t2_separation different
    have cont : Continuous q := (p125_l13 (collapse Uᶜ)).continuous
    have nearV : q ⁻¹' V ∈ 𝓝 x := (left.preimage cont).mem_nhds first
    refine ⟨q ⁻¹' Wᶜ,Filter.mem_of_superset nearV
      (fun _ h => disjoint_left.mp apart h),right.isClosed_compl.preimage cont,?_⟩
    intro z outside
    apply inside
    by_contra absent
    have equal : q z = q y := Quotient.sound (.inr ⟨absent,miss⟩)
    exact outside (equal.symm ▸ second)
  obtain ⟨S,closed,failure⟩ := witness
  have quotient := p125_l13 (collapse S)
  exact ⟨ℝ,ClassSpace (collapse S),rationalExtension,inferInstance,ClassProjection (collapse S),
    p111_l42.1,quotient.continuous,collapseClosed closed,quotient.surjective,failure⟩
abbrev ClosedContinuousHausdorffImageNeedNotBeHausdorff := p381_l47

end Wilansky.TopologyForAnalysis.Appendix
