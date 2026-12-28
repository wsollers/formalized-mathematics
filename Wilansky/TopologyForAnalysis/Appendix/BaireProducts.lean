import Wilansky.TopologyForAnalysis.Chapter06.FactorProperties
import Wilansky.TopologyForAnalysis.Chapter06.InfiniteProducts
import Wilansky.TopologyForAnalysis.Chapter08.Realcompact
import Wilansky.TopologyForAnalysis.Chapter09.Local
import Wilansky.TopologyForAnalysis.Chapter09.Pseudocomplete
import Wilansky.TopologyForAnalysis.Chapter10.Finiteness
import Wilansky.TopologyForAnalysis.Appendix.VectorCategory
import Mathlib.Topology.Algebra.Module.LocallyConvex

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter04 Chapter08 Chapter09 Chapter12

theorem p353_l38 {M : Type*} [PseudoMetricSpace M] (locality : LocallyComplete M) :
    BaireSpace M := by
  apply theorem_9_3_3.mpr
  rintro U opened ⟨x,member⟩ small
  obtain ⟨V,near,inside,complete⟩ := locality x U (opened.mem_nhds member)
  haveI : CompleteSpace V := complete.completeSpace_coe
  haveI : BaireSpace V := theorem_9_3_2
  haveI : BaireSpace (↥(interior V)) :=
    (IsOpenEmbedding.inclusion (interior_subset : interior V ⊆ V)
      (isOpen_interior.preimage continuous_subtype_val)).baireSpace
  haveI : Nonempty (↥(interior V)) := ⟨⟨x,mem_interior_iff_mem_nhds.mpr near⟩⟩
  apply not_isMeagre_of_isOpen isOpen_univ (univ_nonempty (α := ↥(interior V)))
  apply (problem_9_3_7 isOpen_interior univ).mpr
  exact small.mono (by rintro _ ⟨y,_,rfl⟩; exact inside (interior_subset y.property))
abbrev LocallyCompleteSemimetricBaire := @p353_l38

theorem p353_l40 {I : Type*} {A : I → Type*} [∀ i, MetricSpace (A i)]
    [∀ i, CompleteSpace (A i)] : BaireSpace (∀ i, A i) :=
  problem_9_3_206
abbrev CompleteMetricProductsBaire := @p353_l40

variable {X : Type*} [TopologicalSpace X]

private theorem pseudocompleteOfBounded [CompletelyRegularSpace X] (bounded : Pseudocompact X) :
    Pseudocomplete X := by
  let B := {U : Set X | IsOpen U ∧ U.Nonempty}
  refine ⟨fun _ => B,fun _ => ⟨fun _ h => h,fun U h p => ⟨U,⟨h,p⟩,Subset.rfl⟩⟩,?_⟩
  intro V chosen nested
  have decreasing : Antitone V := antitone_nat_of_succ_le fun n => subset_closure.trans (nested n)
  by_contra missed
  refine Chapter10.finiteOpenSequence bounded (U := V) ?_ (fun n => (chosen n).1)
    (fun n => (chosen n).2)
  intro x
  obtain ⟨n,outside⟩ : ∃ n, x ∉ V n := by
    by_contra! all
    exact missed ⟨x,mem_iInter.mpr all⟩
  -- The complement of the next closure misses the entire remaining tail.
  refine ⟨(closure (V (n+1)))ᶜ,isClosed_closure.isOpen_compl.mem_nhds
    (fun hit => outside (nested n hit)),(finite_lt_nat (n+1)).subset ?_⟩
  rintro k ⟨y,hit,away⟩
  exact lt_of_not_ge fun later => away (subset_closure (decreasing later hit))

theorem p353_l44 [T35Space X] (bounded : Pseudocompact X) : BaireSpace X :=
  problem_9_3_205_baire (pseudocompleteOfBounded bounded)
abbrev PseudocompactTychonoffBaire := @p353_l44

theorem p353_l55 {I : Type*} {A : I → Type*} [∀ i, TopologicalSpace (A i)]
    [T35Space (∀ i, A i)] (bounded : ∀ i, Pseudocompact (A i)) : BaireSpace (∀ i, A i) := by
  cases isEmpty_or_nonempty (∀ i, A i) with
  | inl empty =>
    apply theorem_9_3_3.mpr
    rintro _ _ ⟨x,_⟩
    exact (empty.false x).elim
  | inr points =>
    obtain ⟨x⟩ := points
    haveI inhabited (i : I) : Nonempty (A i) := ⟨x i⟩
    haveI regular (i : I) : CompletelyRegularSpace (A i) :=
      Chapter06.problem_6_7_102_cr (A := A) i
    exact problem_9_3_205_baire (problem_9_3_205_c fun i => pseudocompleteOfBounded (bounded i))
abbrev TychonoffProductOfPseudocompactFactorsBaire := @p353_l55

theorem p353_l50 [T35Space X] [BaireSpace (↥(Upsilon X))] : BaireSpace X := by
  let e := upsilonMap (X := X)
  have inducing : IsDenseInducing e := ⟨upsilonEmbedding.isInducing,upsilonDense⟩
  constructor
  intro G opened dense
  choose V openV trace using fun n => inducing.isInducing.isOpen_iff.mp (opened n)
  have denseV (n : ℕ) : Dense (V n) := by
    apply (inducing.dense_image.mpr (dense n)).mono
    rw [← trace n]
    exact image_preimage_subset _ _
  apply dense_iff_inter_open.mpr
  intro U openU points
  obtain ⟨W,openW,rfl⟩ := inducing.isInducing.isOpen_iff.mp openU
  obtain ⟨z,member⟩ := dense_iff_inter_open.mp (dense_iInter_of_isOpen_nat openV denseV)
    W openW (points.image e |>.mono (image_preimage_subset _ _))
  -- A dense copy alone would not suffice. Real extension reflects zeros.
  obtain ⟨f,zero,inside⟩ := zeroInsideGDelta member
    (openW.isGδ.inter (IsGδ.iInter_of_isOpen openV))
  obtain ⟨x,hit⟩ := problem_8_5_9 upsilonEmbedding upsilonDense upsilonExtends (F := f) zero
  have good := inside (e x) hit
  refine ⟨x,good.1,mem_iInter.mpr fun n => ?_⟩
  rw [← trace n]
  exact mem_iInter.mp good.2 n
abbrev BaireRealcompactificationReflectsBaire := @p353_l50

theorem p353_l52 [T35Space X] [BaireSpace X] : BaireSpace (↥(Upsilon X)) := by
  let e := upsilonMap (X := X)
  have inducing : IsDenseInducing e := ⟨upsilonEmbedding.isInducing,upsilonDense⟩
  constructor
  intro G opened dense
  have traces (n : ℕ) : Dense (e ⁻¹' G n) := by
    rw [← inducing.dense_image,image_preimage_eq_inter_range]
    exact (dense n).inter_of_isOpen_left inducing.dense (opened n)
  apply (inducing.dense_image.mpr
    (dense_iInter_of_isOpen_nat (fun n => (opened n).preimage inducing.continuous) traces)).mono
  rintro _ ⟨x,all,rfl⟩
  exact mem_iInter.mpr fun n => mem_iInter.mp all n
abbrev BaireSourceGivesBaireRealcompactification := @p353_l52

theorem p367_l67 : SeparableSpace (ℕ → ℝ) ∧ BaireSpace (ℕ → ℝ) ∧
    IsTopologicalAddGroup (ℕ → ℝ) ∧ ¬ LocallyCompactSpace (ℕ → ℝ) :=
  ⟨inferInstance,p353_l40,inferInstance,fun compact =>
    p376_l65.2.1 (FiniteDimensional.of_locallyCompactSpace ℝ)⟩
abbrev SeparableBaireGroupWithoutCompactNeighborhood := p367_l67

theorem p378_l66 : VectorTopology (E := ℝ → ℝ) inferInstance ∧
    LocallyConvexSpace ℝ (ℝ → ℝ) ∧ BaireSpace (ℝ → ℝ) ∧ T2Space (ℝ → ℝ) ∧
    CompleteSpace (ℝ → ℝ) ∧ ¬ PseudoMetrizableSpace (ℝ → ℝ) :=
  ⟨⟨inferInstance,inferInstance⟩,inferInstance,p353_l40,inferInstance,inferInstance,
    Chapter06.p111_l16.2⟩
abbrev CompleteLocallyConvexBairePowerNotSemimetrizable := p378_l66

end Wilansky.TopologyForAnalysis.Appendix
