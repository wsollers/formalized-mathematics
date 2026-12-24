import Wilansky.TopologyForAnalysis.Chapter11.RealChanges
import Wilansky.TopologyForAnalysis.Chapter03.NetProblems
import Wilansky.TopologyForAnalysis.Chapter09.Examples
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Topology.UniformSpace.DiscreteUniformity
import Mathlib.Logic.Denumerable

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace Chapter03
open scoped Uniformity SetRel
universe u
variable {X : Type u} {Y : Type*} {B D : Set (Set X)}

def p233_l13 (U : SetRel X X) (A : Set X) := A ×ˢ A ⊆ U
abbrev SmallOfOrder := @p233_l13 -- 233:12-14
def p233_l09 [UniformSpace X] {B : Set (Set X)} (_ : IsFilterBase B) :=
  ∀ U ∈ 𝓤 X, ∃ A ∈ B, SmallOfOrder U A
abbrev UniformCauchyBase := @p233_l09 -- 233:9-16
abbrev p233_l27 (X : Type*) [UniformSpace X] := CompleteSpace X
abbrev UniformCompleteness := p233_l27 -- 233:27-29 =CompleteSpace
def p233_l30 (X : Type*) [UniformSpace X] :=
  ∀ x : ℕ → X, CauchySeq x → ∃ a, Tendsto x atTop (𝓝 a)
abbrev SequentialCompleteness := p233_l30 -- 233:29-31

section
variable [UniformSpace X] [UniformSpace Y]

theorem p233_l16 (base : IsFilterBase B) :
    UniformCauchyBase base ↔ Cauchy (BaseFilter base) := by
  rw [cauchy_iff]
  constructor
  · intro small
    refine ⟨baseProper base,fun U member => ?_⟩
    obtain ⟨A,basic,inside⟩ := small U member
    exact ⟨A,⟨A,basic,Subset.rfl⟩,inside⟩
  · intro small U member
    obtain ⟨A,⟨C,basic,inside⟩,bound⟩ := small.2 U member
    exact ⟨C,basic,(prod_mono inside inside).trans bound⟩
abbrev UniformCauchyGeneratedFilter := @p233_l16 -- 233:15-16 cauchy_iff

theorem theorem_11_3_1 (base : IsFilterBase B) {x : X} (limit : BaseLimit base x) :
    UniformCauchyBase base :=
  (p233_l16 base).mpr (cauchy_nhds.mono' (baseProper base) limit)
abbrev ConvergentUniformBaseCauchy := @theorem_11_3_1 -- 233:17-26 cauchy_nhds
theorem theorem_11_3_2 (base : IsFilterBase B) (small : UniformCauchyBase base)
    {f : X → Y} (uniform : UniformContinuous f) :
    UniformCauchyBase (problem_3_2_5_a f base) := by
  rw [p233_l16,imageBaseFilter]
  exact ((p233_l16 base).mp small).map uniform
abbrev UniformMapPreservesCauchyBases := @theorem_11_3_2 -- 233:35-44 Cauchy.map
theorem theorem_11_3_3 [CompleteSpace Y] (e : X ≃ₜ Y) (uniform : UniformContinuous e) :
    CompleteSpace X := by
  refine ⟨fun {F} small => ?_⟩
  obtain ⟨y,limit⟩ := CompleteSpace.complete (small.map uniform)
  refine ⟨e.symm y,?_⟩
  simpa [map_map,Function.comp_def] using
    (map_mono (m := e.symm) limit).trans (e.symm.continuous.continuousAt (x := y))
abbrev CompleteSourceOfUniformHomeomorphismForward := @theorem_11_3_3 -- 233:45-53 CompleteSpace.complete
theorem lemma_11_3_1 (base : IsFilterBase B) (small : UniformCauchyBase base)
    {x : X} (cluster : ClusterPt x (BaseFilter base)) : BaseLimit base x :=
  le_nhds_of_cauchy_adhp ((p233_l16 base).mp small) cluster
abbrev UniformCauchyClusterLimit := @lemma_11_3_1 -- 234:14-24 le_nhds_of_cauchy_adhp
theorem problem_11_3_4 {U V : SetRel X X} [V.IsSymm] (small : V ○ V ⊆ U) (x : X) :
    SmallOfOrder U (ball x V) := (problem_11_1_106_b x).trans small
abbrev SymmetricRootSectionSmall := @problem_11_3_4 -- 236:41-44
theorem problem_11_3_7_a (base : IsFilterBase B) (other : IsFilterBase D)
    (equal : BaseFilter base = BaseFilter other) :
    UniformCauchyBase base ↔ UniformCauchyBase other := by rw [p233_l16,p233_l16,equal]
abbrev CommonFilterSameCauchyStatus := @problem_11_3_7_a -- 236:50
theorem problem_11_3_7_b {F G : Filter X} [G.NeBot] (small : Cauchy F) (finer : G ≤ F)
    {x : X} (limit : G ≤ 𝓝 x) : F ≤ 𝓝 x :=
  le_nhds_of_cauchy_adhp small (neBot_of_le (le_inf limit finer))
abbrev UniformCauchyConvergesWithRefinement := @problem_11_3_7_b -- 236:50
theorem problem_11_3_8_a [CompleteSpace X] {S : Set X} (closed : IsClosed S) :
    CompleteSpace S := closed.isComplete.completeSpace_coe
abbrev ClosedSubspaceComplete := @problem_11_3_8_a -- 236:51-53 IsClosed.isComplete
theorem problem_11_3_8_b [CompleteSpace X] [T0Space X] (S : Set X) :
    CompleteSpace S ↔ IsClosed S :=
  completeSpace_coe_iff_isComplete.trans ⟨fun complete => complete.isClosed,IsClosed.isComplete⟩
abbrev CompleteSubspaceExactlyClosed := @problem_11_3_8_b -- 236:53-237:13 completeSpace_coe_iff_isComplete
theorem problem_11_3_8_filter (universal : ∀ U ∈ 𝓤 X, U = univ) (F : Filter X) (x : X) :
    F ≤ 𝓝 x := by
  intro N near
  obtain ⟨U,member,inside⟩ := UniformSpace.mem_nhds_iff.mp near
  rw [universal U member] at inside
  exact mem_of_superset univ_mem inside
abbrev UniversalEntouragesGiveEveryLimit := @problem_11_3_8_filter -- 236:54-237:13
theorem problem_11_3_8_c (universal : ∀ U ∈ 𝓤 X, U = univ) : CompleteSpace X := by
  refine ⟨fun {F} small => ?_⟩
  obtain ⟨x,_⟩ := small.1.nonempty_of_mem (univ_mem : univ ∈ F)
  exact ⟨x,problem_11_3_8_filter universal F x⟩
abbrev UniversalEntouragesComplete := @problem_11_3_8_c -- 236:54-237:13
theorem problem_11_3_101_a (base : IsFilterBase B) (small : UniformCauchyBase base)
    {S : Set X} (member : S ∈ B) (complete : IsComplete S) : ∃ x ∈ S, BaseLimit base x :=
  complete _ ((p233_l16 base).mp small) (le_principal_iff.mpr ⟨S,member,Subset.rfl⟩)
abbrev CompleteBaseMemberCapturesLimit := @problem_11_3_101_a -- 238:29
theorem problem_11_3_101_b (base : IsFilterBase B) (small : UniformCauchyBase base)
    {S : Set X} (member : S ∈ B) (compact : IsCompact S) : ∃ x ∈ S, BaseLimit base x :=
  problem_11_3_101_a base small member compact.isComplete
abbrev CompactBaseMemberCapturesLimit := @problem_11_3_101_b -- 238:29 IsCompact.isComplete

def p237_l35 {ι : Type*} [Preorder ι] (x : ι → X) :=
  ∀ U ∈ 𝓤 X, ∃ start, ∀ i ≥ start, ∀ j ≥ start, (x i,x j) ∈ U
abbrev UniformCauchyNet := @p237_l35 -- 237:35-36
theorem problem_11_3_14 {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] (x : ι → X) :
    UniformCauchyNet x ↔ Cauchy (map x atTop) := by
  rw [cauchy_iff]
  constructor
  · intro small
    refine ⟨inferInstance,fun U member => ?_⟩
    obtain ⟨n,tail⟩ := small U member
    refine ⟨x '' Ici n,image_mem_map (Ici_mem_atTop n),?_⟩
    rintro ⟨_,_⟩ ⟨⟨i,first,rfl⟩,⟨j,last,rfl⟩⟩
    exact tail i first j last
  · intro small U member
    obtain ⟨A,hit,inside⟩ := small.2 U member
    obtain ⟨n,tail⟩ := mem_atTop_sets.mp (mem_map.mp hit)
    exact ⟨n,fun i first j last => inside ⟨tail i first,tail j last⟩⟩
abbrev CauchyNetTailFilter := @problem_11_3_14 -- 237:35-40 cauchy_iff
theorem problem_11_3_15 (base : IsFilterBase B) (small : UniformCauchyBase base)
    {x : Bᵒᵈ → X} (chosen : Associated base x) : UniformCauchyNet x := by
  letI : Nonempty Bᵒᵈ := base.inhabited.to_subtype
  letI := Chapter03.example_3_3_5 base
  exact (problem_11_3_14 x).mpr (((p233_l16 base).mp small).mono (associatedLe base chosen))
abbrev CauchySelections := @problem_11_3_15 -- 237:41
theorem problem_11_3_16 : CompleteSpace X ↔
    ∀ (ι : Type u) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] (x : ι → X),
      UniformCauchyNet x → ∃ a, Tendsto x atTop (𝓝 a) := by
  constructor
  · intro complete ι order inhabited directed x small
    exact CompleteSpace.complete ((problem_11_3_14 x).mp small)
  · intro limits
    refine ⟨fun {F} small => ?_⟩
    haveI := small.1
    obtain ⟨inhabited,directed⟩ := example_3_4_6_a (p052_l50 F)
    rw [← problem_3_4_103 F] at small ⊢
    exact limits _ _ ((problem_11_3_14 _).mpr small)
abbrev CompleteByAllCauchyNets := @problem_11_3_16 -- 237:42-44
end

theorem problem_11_3_1_a [PseudoMetricSpace X] (base : IsFilterBase B) :
    UniformCauchyBase base ↔ Chapter09.CauchyBase base :=
  (p233_l16 base).trans (Chapter09.problem_9_1_1_generated base).symm
abbrev SemimetricAndUniformCauchyAgree := @problem_11_3_1_a -- 236:35-36
theorem problem_11_3_1_b [PseudoMetricSpace X] :
    CompleteSpace X ↔ SequentialCompleteness X :=
  ⟨fun _ _ small => cauchySeq_tendsto_of_complete small,complete_of_cauchySeq_tendsto⟩
abbrev SemimetricSequentialCompleteness := @problem_11_3_1_b -- 236:35-36 complete_of_cauchySeq_tendsto
theorem problem_11_3_2_a (X : Type*) : @CompleteSpace X ⊥ := by
  letI : UniformSpace X := ⊥
  refine ⟨fun {F} small => ?_⟩
  obtain ⟨A,member,inside⟩ := (cauchy_iff.mp small).2 (diagonal X) Subset.rfl
  obtain ⟨x,hit⟩ := small.1.nonempty_of_mem member
  refine ⟨x,le_trans (show F ≤ pure x from ?_) (pure_le_nhds x)⟩
  intro U near
  refine mem_of_superset member fun y hy => ?_
  have same : x = y := show (x,y) ∈ diagonal X from inside ⟨hit,hy⟩
  exact same ▸ (mem_pure.mp near)
abbrev DiscreteComplete := problem_11_3_2_a -- 236:37
theorem problem_11_3_2_b (X : Type*) : @CompleteSpace X ⊤ :=
  @problem_11_3_8_c X ⊤ fun _ member => mem_top.mp member
abbrev IndiscreteComplete := problem_11_3_2_b -- 236:37
private theorem incompleteReciprocals :
    ∃ u : UniformSpace ℕ, u.toTopologicalSpace = ⊥ ∧ ¬ @CompleteSpace ℕ u := by
  let metric := Chapter02.asSpace Chapter02.reciprocalMetric.1
  obtain ⟨discrete,small,diverges⟩ := Chapter09.example_9_1_2_reciprocals
  refine ⟨metric.toUniformSpace,discrete.eq_bot,fun complete => ?_⟩
  exact diverges (@CompleteSpace.complete ℕ metric.toUniformSpace complete (map id atTop) small)

theorem problem_11_3_3 : ∃ u : UniformSpace ℤ, u.toTopologicalSpace = ⊥ ∧ ¬ @CompleteSpace ℤ u := by
  obtain ⟨u,same,incomplete⟩ := incompleteReciprocals
  let e := Denumerable.eqv ℤ
  letI := u
  letI := u.comap e
  letI : TopologicalSpace ℕ := u.toTopologicalSpace
  letI : TopologicalSpace ℤ := (u.comap e).toTopologicalSpace
  haveI : DiscreteTopology ℕ := ⟨same⟩
  have inducing : IsUniformInducing e := ⟨rfl⟩
  have embedding : IsEmbedding e := ⟨inducing.isInducing,e.injective⟩
  exact ⟨u.comap e,embedding.discreteTopology.eq_bot,
    mt (inducing.completeSpace_congr e.surjective).mp incomplete⟩
abbrev IncompleteDiscreteIntegerCarrier := problem_11_3_3 -- 236:38-40

theorem corollary_11_3_1_a {u v : UniformSpace X} (finer : v ≤ u)
    (same : u.toTopologicalSpace = v.toTopologicalSpace) [@CompleteSpace X u] :
    @CompleteSpace X v := by
  refine ⟨fun {F} small => ?_⟩
  rw [← same]
  exact CompleteSpace.complete (small.mono_uniformSpace finer)
abbrev CompleteFinerEquivalentUniformity := @corollary_11_3_1_a -- 233:54-234:7 Cauchy.mono_uniformSpace
theorem corollary_11_3_1_b {u v : UniformSpace X} (finer : v ≤ u)
    (same : u.toTopologicalSpace = v.toTopologicalSpace) (complete : @SequentialCompleteness X u) :
    @SequentialCompleteness X v := by
  intro x small
  rw [← same]
  exact complete x (Cauchy.mono_uniformSpace finer small)
abbrev SequentiallyCompleteFinerEquivalent := @corollary_11_3_1_b -- 233:54-234:7

def p237_l45 (u v : UniformSpace X) :=
  ∀ F : Filter X, @Cauchy X u F ↔ @Cauchy X v F
abbrev CauchyEquivalent := @p237_l45 -- 237:45-47
theorem problem_11_3_17_a (u v : UniformSpace X) : CauchyEquivalent u v ↔
    ∀ (ι : Type u) [Preorder ι] [Nonempty ι] [IsDirectedOrder ι] (x : ι → X),
      @p237_l35 X u ι _ x ↔ @p237_l35 X v ι _ x := by
  constructor
  · intro same ι order inhabited directed x
    exact (@problem_11_3_14 X u ι order inhabited directed x).trans
      ((same _).trans (@problem_11_3_14 X v ι order inhabited directed x).symm)
  · intro same F
    by_cases proper : F.NeBot
    · obtain ⟨inhabited,directed⟩ := example_3_4_6_a (p052_l50 F)
      let net := CanonicalNet (B := F.sets)
      rw [← problem_3_4_103 F]
      exact (@problem_11_3_14 X u _ _ inhabited directed net).symm.trans
        ((same _ net).trans (@problem_11_3_14 X v _ _ inhabited directed net))
    · exact ⟨fun small => (proper small.1).elim,fun small => (proper small.1).elim⟩
abbrev CauchyEquivalenceByNets := @problem_11_3_17_a -- 237:45-48

private theorem topologyOrder {u v : UniformSpace X}
    (transfer : ∀ F : Filter X, @Cauchy X u F → @Cauchy X v F) :
    u.toTopologicalSpace ≤ v.toTopologicalSpace := by
  apply le_of_nhds_le_nhds
  intro x
  apply @le_nhds_of_cauchy_adhp X v _ x (transfer _ (@cauchy_nhds X u x))
  exact neBot_of_le (le_inf (@pure_le_nhds X v.toTopologicalSpace x)
    (@pure_le_nhds X u.toTopologicalSpace x))
theorem problem_11_3_110 {u v : UniformSpace X} (same : CauchyEquivalent u v) :
    EquivalentUniformities u v :=
  le_antisymm (topologyOrder fun F => (same F).mp) (topologyOrder fun F => (same F).mpr)
abbrev CauchyEquivalentTopologiesAgree := @problem_11_3_110 -- 239:9-15
theorem problem_11_3_17_d {u v : UniformSpace X} [@CompleteSpace X u] [@CompleteSpace X v] :
    CauchyEquivalent u v ↔ EquivalentUniformities u v := by
  refine ⟨problem_11_3_110,fun same F => ?_⟩
  by_cases proper : F.NeBot
  · rw [@cauchy_iff_exists_le_nhds X u,@cauchy_iff_exists_le_nhds X v]
    rw [show u.toTopologicalSpace = v.toTopologicalSpace from same]
  exact ⟨fun small => (proper small.1).elim,fun small => (proper small.1).elim⟩
abbrev CompleteCauchyEquivalenceCriterion := @problem_11_3_17_d -- 237:53-56
theorem problem_11_3_17_c :
    ∃ u v : UniformSpace ℕ, EquivalentUniformities u v ∧ ¬ CauchyEquivalent u v := by
  obtain ⟨u,same,incomplete⟩ := incompleteReciprocals
  refine ⟨u,⊥,same,fun transfer => incomplete ⟨fun {F} small => ?_⟩⟩
  rw [same]
  exact @CompleteSpace.complete ℕ ⊥ (problem_11_3_2_a _) F ((transfer F).mp small)
abbrev EqualTopologiesDifferentCauchyFilters := problem_11_3_17_c -- 237:50-53

end Wilansky.TopologyForAnalysis.Chapter11
