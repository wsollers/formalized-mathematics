import Wilansky.TopologyForAnalysis.Chapter06.InfiniteProducts
import Wilansky.TopologyForAnalysis.Chapter06.Graphs
import Wilansky.TopologyForAnalysis.Chapter06.Gluing
import Wilansky.TopologyForAnalysis.Chapter04.Maps
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Topology Filter Function TopologicalSpace Cardinal
open scoped Cardinal

theorem problem_6_4_201_a : IsNowhereDense cantorSet := by
  rw [IsNowhereDense,isClosed_cantorSet.closure_eq,eq_empty_iff_forall_notMem]
  intro x member
  obtain ⟨a,b,⟨left,right⟩,inside⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (mem_interior_iff_mem_nhds.mp member)
  let encode : Ioo a b → ℕ → Bool :=
    fun y => cantorSetHomeomorphNatToBool ⟨y.val,inside y.property⟩
  have continuous : Continuous encode :=
    cantorSetHomeomorphNatToBool.continuous.comp (continuous_subtype_val.subtype_mk _)
  haveI : PreconnectedSpace (Ioo a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have trivialImage := (isPreconnected_range continuous).subsingleton
  obtain ⟨y,lower,below⟩ := exists_between left
  have same : encode ⟨y,lower,below.trans right⟩ = encode ⟨x,left,right⟩ :=
    trivialImage (mem_range_self _) (mem_range_self _)
  exact below.ne (congrArg Subtype.val (cantorSetHomeomorphNatToBool.injective same))
abbrev CantorSetNowhereDense := problem_6_4_201_a
theorem problem_6_4_201_c : #cantorSet = 𝔠 := by
  rw [mk_congr cantorSetHomeomorphNatToBool.toEquiv,← power_def,mk_bool,mk_nat,two_power_aleph0]
abbrev CantorCardinality := problem_6_4_201_c

theorem problem_6_4_202_counterexample :
    ∃ A B : Set ℝ, IsNowhereDense A ∧ Perfect A ∧ Bornology.IsBounded A ∧
      IsNowhereDense B ∧ Perfect B ∧ Bornology.IsBounded B ∧ ¬ Nonempty (A ≃ₜ B) := by
  have emptyPerfect : Perfect (∅ : Set ℝ) :=
    ⟨isClosed_empty,fun _ absent => absent.elim⟩
  refine ⟨∅,cantorSet,by simp [IsNowhereDense],emptyPerfect,by simp,
    problem_6_4_201_a,problem_6_4_201_b,?_,?_⟩
  · exact (isCompact_Icc.isBounded.subset cantorSet_subset_unitInterval)
  rintro ⟨e⟩
  exact (e.symm (problem_6_4_103 fun _ => false)).property.elim
abbrev PerfectEmptySetNotCantorSet := problem_6_4_202_counterexample
def problem_6_4_206_def (X : Type*) [TopologicalSpace X] :=
  ∃ (Y Z : Type) (_t : TopologicalSpace Y) (_u : TopologicalSpace Z),
    Nontrivial Y ∧ Nontrivial Z ∧ Nonempty (X ≃ₜ Y × Z)
abbrev Composite := problem_6_4_206_def

theorem puncturedProduct {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [Nontrivial Y] [Nontrivial Z] [PreconnectedSpace Y] [PreconnectedSpace Z] (p : Y × Z) :
    IsPreconnected ({p}ᶜ : Set (Y × Z)) := by
  obtain ⟨a,apartY⟩ := exists_ne p.1
  obtain ⟨b,apartZ⟩ := exists_ne p.2
  apply isPreconnected_of_forall (a,b)
  rintro ⟨y,z⟩ outside
  by_cases left : y = p.1
  · have right : z ≠ p.2 := fun same => outside (Prod.ext left same)
    refine ⟨({a} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {z}),?_,.inl ⟨rfl,trivial⟩,.inr ⟨trivial,rfl⟩,
      IsPreconnected.union (a,z) ⟨rfl,trivial⟩ ⟨trivial,rfl⟩
        (isPreconnected_singleton.prod isPreconnected_univ)
        (isPreconnected_univ.prod isPreconnected_singleton)⟩
    rintro _ (one|two) rfl
    · exact apartY one.1.symm
    exact right two.2.symm
  refine ⟨(Set.univ ×ˢ {b}) ∪ ({y} ×ˢ Set.univ),?_,.inl ⟨trivial,rfl⟩,.inr ⟨rfl,trivial⟩,
    IsPreconnected.union (y,b) ⟨trivial,rfl⟩ ⟨rfl,trivial⟩
      (isPreconnected_univ.prod isPreconnected_singleton)
      (isPreconnected_singleton.prod isPreconnected_univ)⟩
  rintro _ (one|two) rfl
  · exact apartZ one.2.symm
  exact left two.1.symm

theorem problem_6_4_206 : ¬ Composite ℝ := by
  rintro ⟨Y,Z,t,u,nontrivialY,nontrivialZ,⟨e⟩⟩
  haveI : PreconnectedSpace (Y × Z) := by
    apply preconnectedSpace_iff_univ.mpr
    rw [← e.surjective.range_eq]
    exact isPreconnected_range e.continuous
  haveI : PreconnectedSpace Y := by
    apply preconnectedSpace_iff_univ.mpr
    rw [← (show Surjective (Prod.fst : Y × Z → Y) from
      fun y => ⟨(y,Classical.arbitrary Z),rfl⟩).range_eq]
    exact isPreconnected_range continuous_fst
  haveI : PreconnectedSpace Z := by
    apply preconnectedSpace_iff_univ.mpr
    rw [← (show Surjective (Prod.snd : Y × Z → Z) from
      fun z => ⟨(Classical.arbitrary Y,z),rfl⟩).range_eq]
    exact isPreconnected_range continuous_snd
  have connected := puncturedProduct (e 0)
  have punctured : IsPreconnected ({0}ᶜ : Set ℝ) := by
    have pointPreimage : e ⁻¹' {e 0} = {0} := by
      ext x
      exact e.injective.eq_iff
    rwa [← e.isPreconnected_preimage,preimage_compl,pointPreimage] at connected
  exact (punctured.ordConnected.out (show (-1:ℝ) ∈ ({0}ᶜ : Set ℝ) by norm_num)
    (show (1:ℝ) ∈ ({0}ᶜ : Set ℝ) by norm_num)
    (show (0:ℝ) ∈ Icc (-1) 1 by norm_num)) rfl
abbrev RealLineNotComposite := problem_6_4_206

theorem problem_6_6_101_a (G : Type*) [Group G] :
    Continuous[.cofinite,.cofinite] (fun x : G => x⁻¹) := by
  letI : TopologicalSpace G := .cofinite
  exact (Chapter04.problem_4_2_106 _ inv_injective).continuous
abbrev InversionContinuousCofinite := problem_6_6_101_a
theorem problem_6_6_101_b (G : Type*) [Group G] :
    letI : TopologicalSpace G := .cofinite
    ∀ x y, SeparateContinuity (fun p : G × G => p.1 * p.2) x y := by
  letI : TopologicalSpace G := .cofinite
  exact fun x y => ⟨(Chapter04.problem_4_2_106 _ (mul_left_injective y)).continuous,
    (Chapter04.problem_4_2_106 _ (mul_right_injective x)).continuous⟩
abbrev MultiplicationSeparatelyContinuousCofinite := problem_6_6_101_b
theorem problem_6_6_101_c (G : Type*) [Group G] [Infinite G] :
    letI : TopologicalSpace G := .cofinite
    ¬ Continuous (fun p : G × G => p.1 * p.2) := by
  letI : TopologicalSpace G := .cofinite
  haveI := Chapter04.p067_l08 G
  intro joint
  have closed : IsClosed (diagonal G) := by
    have regular : Continuous (fun p : G × G => p.1 * p.2⁻¹) :=
      joint.comp (continuous_fst.prodMk ((problem_6_6_101_a G).comp continuous_snd))
    convert (isClosed_singleton (x := (1:G))).preimage regular using 1
    ext p
    simp [diagonal,mul_inv_eq_one]
  exact Chapter04.p067_l26 G (t2_iff_isClosed_diagonal.mpr closed)
abbrev MultiplicationNotJointCofinite := problem_6_6_101_c

variable {X : Type*} [MetricSpace X] [SeparableSpace X]
theorem problem_6_6_203 : ∃ f : X → ℕ → unitInterval, IsEmbedding f :=
  Metric.PiNatEmbed.exists_embedding_to_hilbert_cube
abbrev SeparableMetricIntoHilbertCube := @problem_6_6_203
theorem problem_6_6_202 : ∃ f : X → ℕ → ℝ, IsEmbedding f := by
  obtain ⟨f,embedding⟩ := problem_6_6_203 (X := X)
  have includeAll := IsEmbedding.piMap (fun _ : ℕ =>
    (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : unitInterval → ℝ)))
  exact ⟨_,includeAll.comp embedding⟩
abbrev SeparableMetricIntoRealSequences := @problem_6_6_202

theorem problem_6_7_201_a : SeparableSpace (ℝ → unitInterval) := by
  let evaluate : C(ℝ,ℝ) → ℝ → unitInterval := fun g x => projIcc _ _ zero_le_one (g x)
  have regular : Continuous evaluate :=
    continuous_pi fun x => continuous_projIcc.comp (continuous_eval_const x)
  suffices dense : DenseRange evaluate from dense.separableSpace regular
  intro f
  apply mem_closure_iff_nhds.mpr
  intro N near
  obtain ⟨S,finite,inside⟩ := p119_l36 near
  haveI : Finite S := finite.to_subtype
  let prescribed : C(S,ℝ) := ⟨fun x => (f x.val).val,continuous_of_discreteTopology⟩
  obtain ⟨g,agrees⟩ := prescribed.exists_restrict_eq finite.isClosed
  refine ⟨evaluate g,inside _ ?_,mem_range_self _⟩
  intro x member
  have equal : g x = (f x).val := DFunLike.congr_fun agrees ⟨x,member⟩
  simp [evaluate,equal]
abbrev RealIndexedCubeSeparable := problem_6_7_201_a

def spike (x y : ℝ) : unitInterval := if x = y then 1 else 0
abbrev spikes := range spike
private theorem spikeInjective : Injective spike := by
  intro x y same
  by_contra different
  have evalAt := congrFun same y
  simp [spike,different] at evalAt
theorem problem_6_7_201_b : IsDiscrete spikes := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro _ ⟨x,rfl⟩
  refine ⟨_,(isOpen_compl_singleton (x := (0 : unitInterval))).preimage
    (continuous_apply (A := fun _ : ℝ => unitInterval) x),?_⟩
  ext f
  constructor
  · rintro ⟨inside,y,rfl⟩
    have same : y = x := Classical.byContradiction fun different =>
      inside (show spike y x = 0 by simp [spike,different])
    rw [same]; rfl
  rintro rfl
  exact ⟨by simp [spike],mem_range_self _⟩
abbrev SinglePointIndicatorsDiscrete := problem_6_7_201_b
theorem problem_6_7_201_c : Uncountable spikes := by
  constructor
  intro small
  exact not_countable (Function.Injective.countable (f := fun x => (⟨spike x,mem_range_self _⟩ : spikes))
    (fun _ _ same => spikeInjective (congrArg Subtype.val same)))
abbrev SinglePointIndicatorsUncountable := problem_6_7_201_c
theorem problem_6_7_201_d : ¬ SeparableSpace spikes := by
  haveI := problem_6_7_201_c
  haveI : DiscreteTopology spikes := isDiscrete_iff_discreteTopology.mp problem_6_7_201_b
  exact fun small => not_countable (separableSpace_iff_countable.mp small)
abbrev SinglePointIndicatorsNotSeparable := problem_6_7_201_d
theorem problem_6_7_201_e :
    Tendsto (Subtype.val : spikes → ℝ → unitInterval) Filter.cofinite (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro x
  have eventual : ∀ᶠ s : spikes in Filter.cofinite, s.val x = 0 := by
    filter_upwards [(finite_singleton (⟨spike x,mem_range_self _⟩ : spikes)).compl_mem_cofinite]
    rintro ⟨_,y,rfl⟩ notSame
    exact if_neg (show y ≠ x by rintro rfl; exact notSame rfl)
  exact tendsto_const_nhds.congr' (eventual.mono fun _ same => same.symm)
abbrev CofiniteIndicatorsConvergeToZero := problem_6_7_201_e

theorem problem_6_7_207 :
    ∃ f : Circle → Ico (0:ℝ) 1, ClosedGraph f ∧ IsPreconnected (Graph f) ∧ ¬ Continuous f := by
  let e := Equiv.ofBijective wrapHalf wrapHalfBijective
  have regular : Continuous e := wrapContinuous.comp
    (continuous_subtype_val.subtype_mk (fun x => Ico_subset_Icc_self x.property))
  refine ⟨e.symm,problem_6_7_7 e (problem_6_7_6 regular),?_,fun continuous => ?_⟩
  · have graphRange : Graph e.symm = range (fun t => (e t,t)) := by
      ext p
      exact ⟨fun same => ⟨p.2,Prod.ext (e.apply_eq_iff_eq_symm_apply.mpr same) rfl⟩,
        by rintro ⟨x,rfl⟩; exact (e.symm_apply_apply x).symm⟩
    rw [graphRange]
    haveI : PreconnectedSpace (Ico (0:ℝ) 1) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ico
    exact isPreconnected_range (regular.prodMk continuous_id)
  exact problem_6_5_9.2 (problem_6_5_10 regular continuous e.apply_symm_apply)
abbrev ConnectedClosedGraphDiscontinuousInverse := problem_6_7_207

theorem problem_6_7_211 :
    ∃ t : TopologicalSpace (ℝ → Bool), @T35Space _ t ∧
      t ≠ sInf {u | t ≤ u ∧ @MetrizableSpace _ u} := by
  let t := (inferInstance : TopologicalSpace (ℝ → Bool))
  have impossible : ¬ @MetrizableSpace _ t := by
    intro metric
    exact not_countable (problem_6_4_6_a (A := fun _ : ℝ => Bool)
      fun _ => ⟨{true},isOpen_discrete _,singleton_nonempty _,fun full =>
        Bool.false_ne_true (show false ∈ ({true} : Set Bool) by rw [full]; trivial)⟩)
  have empty : {u | t ≤ u ∧ @MetrizableSpace _ u} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro u ⟨weaker,metric⟩
    have same := Chapter05.p104_l14 weaker inferInstance inferInstance
    exact impossible (same.symm ▸ metric)
  refine ⟨t,theorem_6_7_3_t35,?_⟩
  rw [empty]
  intro same
  have indiscrete : t = ⊤ := same.trans (top_unique (le_sInf fun _ member => member.elim))
  exact Chapter04.example_4_1_1 _ (indiscrete ▸ (inferInstance : T0Space (ℝ → Bool)))
abbrev CompactTychonoffWithoutCoarserMetric := problem_6_7_211

end Wilansky.TopologyForAnalysis.Chapter06
