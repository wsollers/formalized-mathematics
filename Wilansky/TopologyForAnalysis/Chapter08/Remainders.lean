import Wilansky.TopologyForAnalysis.Chapter08.Extensions
import Wilansky.TopologyForAnalysis.Chapter07.Countable
import Wilansky.TopologyForAnalysis.Chapter08.CompactTests

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology TopologicalSpace Filter Chapter02 Chapter03 Chapter04 Chapter05
universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

theorem closedTrace [T35Space X] {z : Beta X} (outside : z ∉ range eta)
    {u : ℕ → X} (limit : Tendsto (eta ∘ u) atTop (𝓝 z)) : IsClosed (range u) := by
  have equality : eta ⁻¹' insert z (range (eta ∘ u)) = range u := by
    ext x
    rw [mem_preimage,mem_insert_iff,range_comp,etaEmbedding.injective.mem_set_image]
    exact or_iff_right (fun equal => outside ⟨x,equal⟩)
  rw [← equality]; exact limit.isCompact_insert_range.isClosed.preimage etaContinuous

theorem theorem_8_3_2_b [T4Space X] {z : Beta X} (outside : z ∉ range eta)
    (sequence : ℕ → X) : ¬ Tendsto (eta ∘ sequence) atTop (𝓝 z) := by
  intro limit
  have large : (range sequence).Infinite := by
    intro finite
    have member := (finite.image eta).isClosed.mem_of_tendsto limit
      (.of_forall fun n => mem_image_of_mem _ (mem_range_self n))
    exact outside (image_subset_range _ _ member)
  let enumeration := Set.Infinite.natEmbedding (range sequence) large
  let sample : ℕ → X := Subtype.val ∘ enumeration
  have distinct : Function.Injective sample := Subtype.val_injective.comp enumeration.injective
  choose index hit using (show ∀ n, sample n ∈ range sequence from
    fun n => (enumeration n).property)
  have oneToOne : Function.Injective index := fun i j equal => distinct
    ((hit i).symm.trans ((congrArg sequence equal).trans (hit j)))
  have escapes : Tendsto index atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using oneToOne.tendsto_cofinite
  have sampled : Tendsto (eta ∘ sample) atTop (𝓝 z) :=
    (limit.comp escapes).congr' (.of_forall fun n => congrArg eta (hit n))
  let even := fun n : ℕ => 2*n
  let odd := fun n : ℕ => 2*n+1
  have evenLimit := sampled.comp (show StrictMono even by intro a b less; unfold even; omega).tendsto_atTop
  have oddLimit := sampled.comp (show StrictMono odd by intro a b less; unfold odd; omega).tendsto_atTop
  have apart : Disjoint (range (sample ∘ even)) (range (sample ∘ odd)) := by
    apply disjoint_left.mpr
    rintro _ ⟨a,rfl⟩ ⟨b,equality⟩
    have collision : 2*b+1 = 2*a := distinct equality
    omega
  obtain ⟨f,zero,one,bounds⟩ := theorem_4_2_11
    (closedTrace outside (u := sample ∘ even) evenLimit)
    (closedTrace outside (u := sample ∘ odd) oddLimit) apart
  obtain ⟨F,agrees⟩ := problem_8_3_1 f ⟨⟨1,by rintro _ ⟨x,rfl⟩; exact (bounds x).2⟩,
    ⟨0,by rintro _ ⟨x,rfl⟩; exact (bounds x).1⟩⟩
  have atZero : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (F z)) :=
    ((F.continuous.tendsto z).comp evenLimit).congr' (.of_forall fun n =>
      (congrFun agrees _).trans (zero (mem_range_self n)))
  have atOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (F z)) :=
    ((F.continuous.tendsto z).comp oddLimit).congr' (.of_forall fun n =>
      (congrFun agrees _).trans (one (mem_range_self n)))
  exact zero_ne_one ((tendsto_nhds_unique tendsto_const_nhds atZero).trans
    (tendsto_nhds_unique atOne tendsto_const_nhds))
abbrev NormalSpaceNoSequenceToBetaRemainder := @theorem_8_3_2_b

theorem theorem_8_3_2_a [T4Space X] {z : Beta X} (outside : z ∉ range eta) :
    ¬ FirstCountableAt z := by
  intro countable
  obtain ⟨u,inside,limit⟩ := (theorem_3_1_1 countable).mp (etaDense z)
  choose lift agrees using inside
  exact theorem_8_3_2_b outside lift (by rwa [show eta ∘ lift = u from funext agrees])
abbrev NormalSpaceNoCountableCharacterAtRemainder := @theorem_8_3_2_a

theorem compactOfEtaOnto [T35Space X] (onto : Function.Surjective (eta (X := X))) :
    CompactSpace X :=
  (show IsClosedEmbedding (eta (X := X)) from
    ⟨etaEmbedding,by rw [onto.range_eq]; exact isClosed_univ⟩).compactSpace

theorem corollary_8_3_1 [T35Space X] [MetrizableSpace (Beta X)] : CompactSpace X := by
  haveI : MetrizableSpace X := etaEmbedding.metrizableSpace
  apply compactOfEtaOnto
  intro z
  by_contra missing
  exact theorem_8_3_2_a missing (show (𝓝 z).IsCountablyGenerated from inferInstance)
abbrev MetrizableBetaForcesCompactSource := @corollary_8_3_1

theorem problem_8_3_3 : ¬ SeqCompactSpace (Beta ℕ) := by
  intro sequential
  obtain ⟨z,indices,rises,limit⟩ := SeqCompactSpace.tendsto_subseq (eta (X := ℕ))
  by_cases original : z ∈ range eta
  · obtain ⟨n,rfl⟩ := original
    have fixed := limit.eventually ((problem_8_3_107 n).mem_nhds (mem_singleton _))
    obtain ⟨k,equal,larger⟩ := (fixed.and (rises.tendsto_atTop.eventually (eventually_gt_atTop n))).exists
    exact larger.ne' (etaEmbedding.injective equal)
  · exact theorem_8_3_2_b original indices limit
abbrev BetaNaturalsNotSequentiallyCompact := problem_8_3_3

theorem problem_8_3_104 [T35Space X] : PreconnectedSpace (Beta X) ↔ PreconnectedSpace X := by
  refine ⟨fun connected => lemma_5_2_1.mpr fun f regular x y => ?_,
    fun _ => etaDense.preconnectedSpace etaContinuous⟩
  obtain ⟨F,agrees⟩ := lemma_8_3_2 (⟨f,regular⟩ : C(X,Bool))
  exact (congrFun agrees x).symm.trans
    ((connected.constant F.continuous (x := eta x) (y := eta y)).trans (congrFun agrees y))
abbrev BetaPreservesAndReflectsConnectedness := @problem_8_3_104

theorem problem_8_3_112 [T4Space X] {z : Beta X} (outside : z ∉ range eta) :
    ¬ IsGδ ({z} : Set (Beta X)) :=
  fun delta => theorem_8_3_2_a outside (problem_5_4_201 delta univ_mem isCompact_univ)
abbrev NormalBetaRemainderNotGDelta := @problem_8_3_112

def problem_8_3_116_def (X : Type u) [TopologicalSpace X] :=
  T2Space X ∧ ∀ (Y : Type v) [TopologicalSpace Y] [T2Space Y] (e : X → Y),
    IsEmbedding e → IsClosed (range e)
abbrev AbsolutelyClosed := @problem_8_3_116_def.{u,v}

theorem problem_8_3_116_a [T2Space X] [CompactSpace X] : AbsolutelyClosed.{u,v} X :=
  ⟨inferInstance,fun _ _ _ _ embedding => (isCompact_range embedding.continuous).isClosed⟩
abbrev CompactHausdorffAbsolutelyClosed := @problem_8_3_116_a

theorem problem_8_3_116_b [T35Space X] (absolute : AbsolutelyClosed.{u,u} X) :
    CompactSpace X := (show IsClosedEmbedding (eta (X := X)) from
      ⟨etaEmbedding,absolute.2 _ _ etaEmbedding⟩).compactSpace
abbrev AbsolutelyClosedTychonoffCompact := @problem_8_3_116_b

theorem transferCharacter [RegularSpace Y] {e : X → Y} (embedding : IsEmbedding e)
    (dense : DenseRange e) {x : X} {B : Set (Set X)} (basis : LocalBase x B) :
    LocalBase (e x) ((fun U => closure (e '' U)) '' B) := by
  have inducing : IsDenseInducing e := ⟨embedding.isInducing,dense⟩
  constructor
  · rintro _ ⟨U,member,rfl⟩
    exact inducing.closure_image_mem_nhds (basis.1 U member)
  · intro N near
    obtain ⟨V,small,closed,inside⟩ := exists_mem_nhds_isClosed_subset near
    obtain ⟨U,member,bound⟩ := basis.2 (e ⁻¹' V) (embedding.continuous.continuousAt small)
    exact ⟨_,⟨U,member,rfl⟩,(closure_minimal (image_subset_iff.mpr bound) closed).trans inside⟩

theorem problem_8_3_117 [T35Space X] {x : X} (countable : FirstCountableAt x) :
    FirstCountableAt (eta x) := by
  obtain ⟨B,small,basis⟩ := (p047_l27 x).mp countable
  exact (p047_l27 (eta x)).mpr ⟨_,small.image _,transferCharacter (e := eta)
    etaEmbedding etaDense basis⟩
abbrev BetaPreservesFirstCountabilityAtSourcePoints := @problem_8_3_117

theorem problem_8_3_122 {z : Beta ℕ} (outside : z ∉ range eta) {V : Set (Beta ℕ × Beta ℕ)}
    (near : V ∈ 𝓝 (z,z)) : ∃ m n : ℕ, m ≠ n ∧ (eta m,eta m) ∈ V ∧ (eta m,eta n) ∈ V := by
  obtain ⟨U,left,W,right,inside⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨_,⟨first,second⟩,m,rfl⟩ := mem_closure_iff_nhds.mp (etaDense z) _ (inter_mem left right)
  have further : {eta m}ᶜ ∈ 𝓝 z := isOpen_compl_singleton.mem_nhds
    (fun equal => outside ⟨m,Eq.symm equal⟩)
  obtain ⟨_,⟨last,different⟩,n,rfl⟩ := mem_closure_iff_nhds.mp (etaDense z) _ (inter_mem right further)
  exact ⟨m,n,fun equal => different (congrArg eta equal.symm),inside ⟨first,second⟩,
    inside ⟨first,last⟩⟩
abbrev EveryRemainderSquareNeighborhoodMeetsBothTraces := @problem_8_3_122

theorem betaNatOutside : ∃ z : Beta ℕ, z ∉ range eta := by
  by_contra! onto
  exact (not_compactSpace_iff.mpr inferInstance) (compactOfEtaOnto onto)

theorem problem_8_3_204 {A : Type*} : ¬ ∃ f : C(Cube A,Beta ℕ), Function.Surjective f := by
  rintro ⟨f,onto⟩
  haveI : PreconnectedSpace (Beta ℕ) :=
    (show DenseRange f from by rw [DenseRange,onto.range_eq]; exact dense_univ).preconnectedSpace
      f.continuous
  have connected := (problem_8_3_104 (X := ℕ)).mp inferInstance
  exact zero_ne_one (show (0 : ℕ) = 1 from connected.constant (continuous_of_discreteTopology
    (f := id)) (x := 0) (y := 1))
abbrev BetaNaturalsNotCubeImage := @problem_8_3_204

theorem problem_8_3_205 : ¬ ∃ F : C(Cube C(ℕ,unitInterval),Beta ℕ), F ∘ Evaluate = eta := by
  rintro ⟨F,agrees⟩
  exact problem_8_3_204 ⟨F,ontoOfDense F etaDense agrees⟩
abbrev CompactTargetExtensionCanFailOnWholeCube := problem_8_3_205

end Wilansky.TopologyForAnalysis.Chapter08
