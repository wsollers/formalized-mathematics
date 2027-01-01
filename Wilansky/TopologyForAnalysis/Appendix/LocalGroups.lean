import Wilansky.TopologyForAnalysis.Chapter11.Precompact
import Wilansky.TopologyForAnalysis.Chapter12.QuotientGroups
import Wilansky.TopologyForAnalysis.Chapter14.GroupTests
import Wilansky.TopologyForAnalysis.Chapter14.Sequences
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Topology.Algebra.ProperAction.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter03 Chapter04 Chapter12 Chapter14
open scoped Pointwise Uniformity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

-- The subgroup need not be normal. Compactness turns the descending
-- intersection into a countable family refining every open superset.
private theorem compactSubgroup [LocallyCompactSpace G] (U : ℕ → Set G)
    (near : ∀ n, U n ∈ 𝓝 1) :
    ∃ (H : Subgroup G) (V : ℕ → Set G), IsCompact (H : Set G) ∧
      (H : Set G) ⊆ ⋂ n, U n ∧ Antitone V ∧ (∀ n, V n ∈ 𝓝 1) ∧
      ∀ O : Set G, IsOpen O → (H : Set G) ⊆ O → ∃ n, V n ⊆ O := by
  haveI := theorem_12_1_4_regular (G := G)
  obtain ⟨K,compact,around⟩ := WeaklyLocallyCompactSpace.exists_compact_mem_nhds (1 : G)
  obtain ⟨F,atOne,closed,inside⟩ := exists_mem_nhds_isClosed_subset around
  let N := {S : Set G // S ∈ 𝓝 (1 : G) ∧ IsClosed S}
  have shrink (n : ℕ) (S : N) : ∃ T : N, T.val⁻¹ = T.val ∧ T.val * T.val ⊆ S.val ∩ U n := by
    obtain ⟨T,member,shut,symm,small⟩ :=
      exists_closed_nhds_one_inv_eq_mul_subset (inter_mem S.property.1 (near n))
    exact ⟨⟨T,member,shut⟩,symm,small⟩
  choose next symmetric square using shrink
  let seq : ℕ → N := Nat.rec (motive := fun _ => N) ⟨F,atOne,closed⟩ next
  let V (n : ℕ) := (seq n).val
  have member (n : ℕ) : V n ∈ 𝓝 1 := (seq n).property.1
  have shut (n : ℕ) : IsClosed (V n) := (seq n).property.2
  have step (n : ℕ) : V (n+1) * V (n+1) ⊆ V n ∩ U n := square n (seq n)
  have smaller (n : ℕ) : V (n+1) ⊆ V n ∩ U n := fun x hit =>
    step n ⟨x,hit,1,mem_of_mem_nhds (member (n+1)),mul_one x⟩
  have nested : Antitone V := antitone_nat_of_succ_le fun n =>
    (smaller n).trans inter_subset_left
  have divides : ∀ x ∈ ⋂ n, V n, ∀ y ∈ ⋂ n, V n, x * y⁻¹ ∈ ⋂ n, V n := by
    intro x hx y hy
    refine mem_iInter.mpr fun n => (step n ⟨x,mem_iInter.mp hx (n+1),y⁻¹,?_,rfl⟩).1
    have sy : (V (n+1))⁻¹ = V (n+1) := symmetric n (seq n)
    rw [← sy]
    simpa using mem_iInter.mp hy (n+1)
  let H := Subgroup.ofDiv (⋂ n, V n)
    ⟨1,mem_iInter.mpr fun n => mem_of_mem_nhds (member n)⟩ divides
  have bounded (n : ℕ) : V n ⊆ K := (nested (Nat.zero_le n)).trans inside
  refine ⟨H,V,compact.of_isClosed_subset (isClosed_iInter shut)
    ((iInter_subset V 0).trans (bounded 0)),?_,nested,member,?_⟩
  · intro x hit
    change x ∈ ⋂ n, V n at hit
    exact mem_iInter.mpr fun n => (smaller n (mem_iInter.mp hit (n+1))).2
  intro O opened covers
  have cover : K ⊆ ⋃ n, O ∪ (V n)ᶜ := by
    intro x _
    by_cases h : x ∈ ⋂ n, V n
    · exact mem_iUnion.mpr ⟨0,Or.inl (covers h)⟩
    rw [mem_iInter,not_forall] at h
    obtain ⟨n,miss⟩ := h
    exact mem_iUnion.mpr ⟨n,Or.inr miss⟩
  obtain ⟨n,all⟩ := compact.elim_directed_cover (fun n => O ∪ (V n)ᶜ)
    (fun n => opened.union (shut n).isOpen_compl) cover
    (fun i j => ⟨max i j,union_subset_union_right _ (compl_subset_compl.mpr (nested (le_max_left i j))),
      union_subset_union_right _ (compl_subset_compl.mpr (nested (le_max_right i j)))⟩)
  exact ⟨n,fun x hx => (all (bounded n hx)).resolve_right fun miss => miss hx⟩

theorem p362_l27 [LocallyCompactSpace G]
    (first : ∀ H : Subgroup G, IsCompact (H : Set G) → FirstCountableTopology H) :
    FirstCountableTopology G := by
  haveI := theorem_12_1_4_regular (G := G)
  obtain ⟨H,V,compact,_,_,near,refines⟩ :=
    compactSubgroup (fun _ => (univ : Set G)) (fun _ => univ_mem)
  haveI := first H compact
  obtain ⟨B,basis⟩ := (𝓝 (1 : H)).exists_antitone_basis
  have lift (n : ℕ) : ∃ W ∈ 𝓝 (1 : G), IsClosed W ∧ ∀ x : H, x.val ∈ W → x ∈ B n := by
    obtain ⟨A,around,trace⟩ := (mem_nhds_subtype (H : Set G) (1 : H) (B n)).mp (basis.mem n)
    obtain ⟨W,member,closed,inside⟩ := exists_mem_nhds_isClosed_subset around
    exact ⟨W,member,closed,fun x hx => trace (show x ∈ Subtype.val ⁻¹' A from inside hx)⟩
  choose W around closed trace using lift
  let base (p : ℕ × ℕ) := W p.1 ∩ V p.2
  haveI : (𝓝 (1 : G)).IsCountablyGenerated := by
    apply (p047_l27 1).mpr
    refine ⟨_,countable_range base,?_,?_⟩
    · rintro _ ⟨p,rfl⟩
      exact inter_mem (around p.1) (near p.2)
    intro A hA
    obtain ⟨O,inside,opened,hit⟩ := mem_nhds_iff.mp hA
    have atUnit : (Subtype.val : H → G) ⁻¹' O ∈ 𝓝 (1 : H) :=
      (opened.preimage continuous_subtype_val).mem_nhds hit
    obtain ⟨n,sub⟩ := basis.mem_iff.mp atUnit
    have cover : (H : Set G) ⊆ O ∪ (W n)ᶜ := by
      intro x hx
      exact or_iff_not_imp_left.mpr fun miss hw => miss (sub (trace n ⟨x,hx⟩ hw))
    obtain ⟨m,small⟩ := refines _ (opened.union (closed n).isOpen_compl) cover
    exact ⟨_,mem_range_self (f := base) (n,m),fun x hx =>
      inside ((small hx.2).resolve_right fun miss => miss hx.1)⟩
  exact ⟨fun x => by rw [← map_mul_left_nhds_one x]; infer_instance⟩
abbrev FirstCountableCompactSubgroupsGiveFirstCountability := @p362_l27

-- One common neighborhood separates every pair of a countable sample.
-- A finite cover by sets that small cannot cover an infinite sample.
private theorem discreteOfIntersections [T2Space G] {K : Set G} (near : K ∈ 𝓝 1)
    (bounded : @TotallyBounded G (LeftStructure G) K)
    (common : ∀ U : ℕ → Set G, (∀ n, U n ∈ 𝓝 1) → (⋂ n, U n) ∈ 𝓝 1) :
    DiscreteTopology G := by
  apply discreteTopology_of_isOpen_singleton_one
  apply isOpen_singleton_of_finite_mem_nhds 1 near
  by_contra infinite
  let x := Set.Infinite.natEmbedding K infinite
  let U (i j : ℕ) : Set G := if i = j then univ else {(x i).val⁻¹ * (x j).val}ᶜ
  have member (i j : ℕ) : U i j ∈ 𝓝 1 := by
    by_cases eq : i = j
    · simp [U,eq]
    simp only [U,if_neg eq]
    apply isOpen_compl_singleton.mem_nhds
    intro same
    have unit : (1 : G) = (x i).val⁻¹ * (x j).val := same
    exact eq (x.injective (Subtype.ext (inv_mul_eq_one.mp unit.symm)))
  let W := ⋂ i, ⋂ j, U i j
  have around : W ∈ 𝓝 1 := common _ fun i => common _ (member i)
  have small := (theorem_12_1_1 (G := G)).1.mem_of_mem around
  obtain ⟨family,finite,cover,diameter⟩ :=
    (@Chapter11.theorem_11_3_5_i G (LeftStructure G) K).mpr bounded _ small
  have unique (A : Set G) (hA : A ∈ family) : {n | (x n).val ∈ A}.Subsingleton := by
    intro i hi j hj
    by_contra diff
    have hit : (x i).val⁻¹ * (x j).val ∈ W :=
      diameter A hA (show ((x i).val,(x j).val) ∈ A ×ˢ A from ⟨hi,hj⟩)
    have avoid : (x i).val⁻¹ * (x j).val ∈ U i j := mem_iInter₂.mp hit i j
    simp [U,diff] at avoid
  apply (infinite_univ : (univ : Set ℕ).Infinite)
  apply (finite.biUnion (fun A hA => (unique A hA).finite)).subset
  intro n _
  obtain ⟨A,hA,hit⟩ := mem_sUnion.mp (cover (x n).property)
  exact mem_iUnion₂.mpr ⟨A,hA,hit⟩

-- `[T2Space G]` added because of Errata Wilansky-076.
theorem p359_l55_corrected [T2Space G] [NormalSpace G] (nondiscrete : ¬ DiscreteTopology G)
    {K : Set G} (near : K ∈ 𝓝 1) (bounded : @TotallyBounded G (LeftStructure G) K)
    {u : UniformSpace G} (side : u = LeftStructure G ∨ u = RightStructure G)
    (tests : RealUniform G u) : CountablyCompactSpace G := by
  apply Chapter08.problem_8_5_103_corrected.mp
  by_contra failure
  exact nondiscrete (discreteOfIntersections near bounded
    (groupTestDichotomy side ⟨tests.1,fun f _ => tests.2 f⟩ failure))
abbrev NormalHausdorffLocallyPrecompactGroupTest := @p359_l55_corrected

-- `[T2Space G]` added because of Errata Wilansky-076.
theorem p355_l07_corrected [T2Space G] [LocallyCompactSpace G]
    (nondiscrete : ¬ DiscreteTopology G) {u : UniformSpace G}
    (side : u = LeftStructure G ∨ u = RightStructure G) (tests : RealUniform G u) :
    CompactSpace G := by
  obtain ⟨K,compact,near⟩ := WeaklyLocallyCompactSpace.exists_compact_mem_nhds (1 : G)
  apply @Chapter11.problem_11_3_22_b G (LeftStructure G) problem_12_2_127
  by_contra failure
  apply nondiscrete
  refine discreteOfIntersections near ?_ (groupTestDichotomy side
    ⟨tests.1,fun f _ => tests.2 f⟩ failure)
  letI := LeftStructure G
  exact compact.totallyBounded
abbrev LocallyCompactHausdorffGroupTest := @p355_l07_corrected

-- `[T2Space G]` added because of Errata Wilansky-076.
theorem p360_l50_corrected [T2Space G] [LocallyCompactSpace G] [ExtremallyDisconnected G] :
    DiscreteTopology G := by
  obtain ⟨K,compact,near⟩ := WeaklyLocallyCompactSpace.exists_compact_mem_nhds (1 : G)
  refine discreteOfIntersections near ?_ ?_
  · letI := LeftStructure G
    exact compact.totallyBounded
  intro U around
  obtain ⟨H,V,small,inside,nested,member,refines⟩ := compactSubgroup U around
  let q := (QuotientGroup.mk : G → G ⧸ H)
  haveI : IsClosed (H : Set G) := small.isClosed
  have quot : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  haveI : ExtremallyDisconnected (G ⧸ H) := by
    constructor
    intro O opened
    apply quot.isQuotientMap.isCoinducing.isOpen_preimage.mp
    rw [quot.isOpenMap.preimage_closure_eq_closure_preimage quot.continuous]
    exact ExtremallyDisconnected.open_closure _ (opened.preimage quot.continuous)
  have fiber : q ⁻¹' {q 1} = (H : Set G) := QuotientGroup.preimage_mk_one H
  suffices h : (H : Set G) ∈ 𝓝 1 from mem_of_superset h inside
  by_contra missing
  have outside (n : ℕ) : ∃ x ∈ V n, x ∉ (H : Set G) :=
    not_subset.mp fun sub => missing (mem_of_superset (member n) sub)
  choose x hit miss using outside
  have limit : Tendsto (q ∘ x) atTop (𝓝 (q 1)) := by
    apply tendsto_def.mpr
    intro A hA
    obtain ⟨O,sub,opened,unit⟩ := mem_nhds_iff.mp hA
    have covers : (H : Set G) ⊆ q ⁻¹' O := by
      rw [← fiber]
      exact preimage_mono (singleton_subset_iff.mpr unit)
    obtain ⟨n,smaller⟩ := refines _ (opened.preimage quot.continuous) covers
    exact (eventually_ge_atTop n).mono fun m le => sub (smaller (nested le (hit m)))
  obtain ⟨n,same⟩ := (theorem_14_1_5_a _ _ limit).exists
  apply miss n
  rw [← fiber]
  exact same
abbrev ExtremallyDisconnectedLocallyCompactHausdorffGroupDiscrete := @p360_l50_corrected

-- Give the plane of integers just the topology seen by the first
-- projection. Each fiber is compact and indistinguishable internally.
theorem p359_l55_counterexample :
    ∃ (Y : Type) (_ : Group Y) (_ : TopologicalSpace Y) (_ : IsTopologicalGroup Y),
      NormalSpace Y ∧ LocallyCompactSpace Y ∧ ¬ DiscreteTopology Y ∧
      (∃ K ∈ 𝓝 (1 : Y), @TotallyBounded Y (LeftStructure Y) K) ∧
      RealUniform Y (LeftStructure Y) ∧ ¬ CountablyCompactSpace Y := by
  let A := Multiplicative ℤ
  letI : TopologicalSpace A := ⊥
  haveI : DiscreteTopology A := ⟨rfl⟩
  haveI : IsTopologicalGroup A := by infer_instance
  let p := MonoidHom.fst A A
  letI : TopologicalSpace (A × A) := induced p inferInstance
  haveI : IsTopologicalGroup (A × A) := topologicalGroup_induced p
  have first : IsInducing p := ⟨rfl⟩
  have onto : Function.Surjective p := fun a => ⟨(a,1),rfl⟩
  have full : IsClosed (range p) := by rw [onto.range_eq]; exact isClosed_univ
  have opened (S : Set (A × A)) (closed : IsClosed S) : IsOpen S := by
    obtain ⟨T,_,rfl⟩ := first.isClosed_iff.mp closed
    exact (isOpen_discrete T).preimage first.continuous
  have normal : NormalSpace (A × A) :=
    ⟨fun S T hs ht apart => ⟨S,T,opened S hs,opened T ht,Subset.rfl,Subset.rfl,apart⟩⟩
  have ties (x y : A × A) (same : p x = p y) : Inseparable x y :=
    first.inseparable_iff.mp (Inseparable.of_eq same)
  let K := p ⁻¹' {(1 : A)}
  have near : K ∈ 𝓝 1 :=
    ((isOpen_discrete _).preimage first.continuous).mem_nhds (map_one p)
  refine ⟨A × A,inferInstance,inferInstance,inferInstance,normal,
    first.locallyCompactSpace full.isLocallyClosed,?_,⟨K,near,?_⟩,⟨rfl,?_⟩,?_⟩
  · intro discrete
    obtain ⟨a,different⟩ := exists_ne (1 : A)
    exact different (congrArg Prod.snd (ties (1,a) (1,1) rfl).eq)
  · have compact : IsCompact K := first.isCompact_preimage full isCompact_singleton
    letI := LeftStructure (A × A)
    exact compact.totallyBounded
  · intro f
    apply (theorem_12_1_1.1.tendsto_iff Metric.uniformity_basis_dist).mpr
    intro ε positive
    refine ⟨K,near,?_⟩
    rintro ⟨x,y⟩ (hit : p (x⁻¹ * y) = 1)
    rw [map_mul,map_inv,inv_mul_eq_one] at hit
    change dist (f x) (f y) < ε
    rw [((ties x y hit).map f.continuous).eq,dist_self]
    exact positive
  · intro compact
    have image := CountablyCompactSpace.isCountablyCompact_univ.image first.continuous
    rw [image_univ,onto.range_eq] at image
    exact Chapter05.problem_5_4_13 (isCountablyCompact_univ_iff.mp image)
abbrev NormalLocallyPrecompactGroupTestNeedsSeparation := p359_l55_counterexample

theorem p355_l07_counterexample :
    ∃ (Y : Type) (_ : Group Y) (_ : TopologicalSpace Y) (_ : IsTopologicalGroup Y),
      LocallyCompactSpace Y ∧ ¬ DiscreteTopology Y ∧ RealUniform Y (LeftStructure Y) ∧
      ¬ CompactSpace Y := by
  obtain ⟨Y,group,top,law,_,locality,nondiscrete,_,tests,failure⟩ := p359_l55_counterexample
  exact ⟨Y,group,top,law,locality,nondiscrete,tests,fun compact =>
    failure (isCountablyCompact_univ_iff.mp isCompact_univ.isCountablyCompact)⟩
abbrev LocallyCompactGroupTestNeedsSeparation := p355_l07_counterexample

theorem p360_l50_counterexample (Y : Type*) [Group Y] [Nontrivial Y] :
    letI : TopologicalSpace Y := ⊤
    IsTopologicalGroup Y ∧ LocallyCompactSpace Y ∧ ExtremallyDisconnected Y ∧
      ¬ DiscreteTopology Y := by
  letI : TopologicalSpace Y := ⊤
  haveI : IndiscreteTopology Y := ⟨rfl⟩
  haveI : IsTopologicalGroup Y := by infer_instance
  haveI := theorem_12_1_4_regular (G := Y)
  refine ⟨inferInstance,Chapter05.theorem_5_4_11_a,p319_l09_b,fun discrete => ?_⟩
  obtain ⟨y,different⟩ := exists_ne (1 : Y)
  have same : Inseparable y 1 := by
    change 𝓝 y = 𝓝 (1 : Y)
    rw [nhds_top,nhds_top]
  exact different same.eq
abbrev IndiscreteGroupRefutesUnseparatedDiscreteness := @p360_l50_counterexample

end Wilansky.TopologyForAnalysis.Appendix
