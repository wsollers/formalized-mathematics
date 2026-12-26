import Wilansky.TopologyForAnalysis.Chapter09.CategoryExamples
import Wilansky.TopologyForAnalysis.Chapter04.BoundedFunctions
import Wilansky.TopologyForAnalysis.Chapter02.RightHalfOpen
import Mathlib.Topology.CompactOpen

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter02 Chapter04 Chapter09

private theorem intervalInRightOpen {U : Set ℝ} (opened : IsOpen[RightHalfOpenTopology] U)
    (inhabited : U.Nonempty) : (interior U).Nonempty := by
  obtain ⟨x,member⟩ := inhabited
  obtain ⟨b,greater,inside⟩ := (rightNeighborhood x U).mp
    (@IsOpen.mem_nhds ℝ RightHalfOpenTopology x U opened member)
  exact (nonempty_Ioo.mpr greater).mono
    (interior_maximal (Ioo_subset_Ico_self.trans inside) isOpen_Ioo)

theorem p353_l88 : @BaireSpace ℝ RightHalfOpenTopology := by
  refine @BaireSpace.mk ℝ RightHalfOpenTopology ?_
  intro G opened dense
  have large (n : ℕ) : Dense (interior (G n)) := by
    apply dense_iff_inter_open.mpr
    intro U openU inhabited
    have rightOpen := p044_l13.le _ openU
    have hit := (@dense_iff_inter_open ℝ RightHalfOpenTopology (G n)).mp
      (dense n) U rightOpen inhabited
    obtain ⟨x,member⟩ := intervalInRightOpen
      (@IsOpen.inter ℝ RightHalfOpenTopology U (G n) rightOpen (opened n)) hit
    exact ⟨x,(interior_subset member).1,interior_mono inter_subset_right member⟩
  have many := dense_iInter_of_isOpen (fun n => isOpen_interior (s := G n)) large
  apply (@dense_iff_inter_open ℝ RightHalfOpenTopology _).mpr
  intro U openU inhabited
  obtain ⟨x,inside,hit⟩ := dense_iff_inter_open.mp many _ isOpen_interior
    (intervalInRightOpen openU inhabited)
  exact ⟨x,interior_subset inside,mem_iInter.mpr fun n => interior_subset (mem_iInter.mp hit n)⟩
abbrev LowerLimitLineIsBaire := p353_l88

theorem p354_l20 :
    let part := range (Sum.inl : ℚ → ℚ ⊕ Unit)
    SecondInItself (ℚ ⊕ Unit) ∧ IsClosed part ∧ part.Nonempty ∧ IsMeagre (univ : Set part) := by
  intro part
  have negligible : IsMeagre part := by
    simpa only [image_univ] using
      (IsOpenEmbedding.inl (Y := Unit)).isInducing.isMeagre_image rationalSmall
  exact ⟨problem_9_3_103.2.1,isClosed_range_inl,⟨_,mem_range_self 0⟩,
    (problem_9_3_7 IsOpenEmbedding.inl.isOpen_range univ).mpr
      (negligible.mono (by rintro _ ⟨x,_,rfl⟩; exact x.property))⟩
abbrev ClosedRationalSummandCanBeMeagre := p354_l20

variable {X : Type*} [TopologicalSpace X]

def boundedLayer (X : Type*) [TopologicalSpace X] (n : ℕ) : Set C(X,ℝ) :=
  {f | ∀ x, |f x| ≤ (n : ℝ)}

theorem p387_l65 [T35Space X] (notCompact : ¬ CompactSpace X) (n : ℕ) :
    IsNowhereDense (boundedLayer X n) := by
  have closed : IsClosed (boundedLayer X n) := by
    unfold boundedLayer
    rw [setOf_forall]
    exact isClosed_iInter fun x => isClosed_le (continuous_eval_const x).abs continuous_const
  rw [closed.isNowhereDense_iff]
  apply eq_empty_iff_forall_notMem.mpr
  intro f inside
  obtain ⟨windows,finite,conditions,controls⟩ :=
    ContinuousMap.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inside)
  let support := ⋃ window ∈ windows, window.1
  have compact : IsCompact support :=
    finite.isCompact_biUnion fun window member => (conditions _ _ member).1
  obtain ⟨x,outside⟩ : ∃ x, x ∉ support := by
    by_contra! full
    exact notCompact (isCompact_univ_iff.mp ((eq_univ_of_forall full) ▸ compact))
  obtain ⟨mask,zero,one,_⟩ := p081_l10.mp inferInstance x support compact.isClosed outside
  let changed : C(X,ℝ) := ⟨fun y => f y * mask y + (n + 1 : ℝ) * (1 - mask y),
    (f.continuous.mul mask.continuous).add
      (continuous_const.mul (continuous_const.sub mask.continuous))⟩
  have accepted : changed ∈ boundedLayer X n := by
    apply controls
    intro K U member y hit
    have kept : mask y = 1 := one (show y ∈ support from mem_iUnion₂.mpr ⟨(K,U),member,hit⟩)
    simpa [changed,kept] using (conditions K U member).2.2 hit
  have erased : mask x = 0 := zero (mem_singleton x)
  have bound := (le_abs_self (changed x)).trans (accepted x)
  norm_num [changed,erased] at bound
abbrev CompactOpenUniformBoundLayersNowhereDense := @p387_l65

theorem p387_l65_a (bounded : Pseudocompact X) : (⋃ n, boundedLayer X n) = univ := by
  apply eq_univ_of_forall
  intro f
  obtain ⟨⟨a,upper⟩,⟨b,lower⟩⟩ := bounded f
  obtain ⟨n,large⟩ := exists_nat_ge (max a (-b))
  refine mem_iUnion.mpr ⟨n,fun x => abs_le.mpr ⟨?_,?_⟩⟩
  · exact (neg_le.mp ((le_max_right _ _).trans large)).trans (lower (mem_range_self x))
  · exact (upper (mem_range_self x)).trans ((le_max_left _ _).trans large)
abbrev PseudocompactRealMapsExhaustedByUniformBounds := @p387_l65_a

theorem p354_l51 [T35Space X] (notCompact : ¬ CompactSpace X) (bounded : Pseudocompact X) :
    ¬ SecondInItself C(X,ℝ) := by
  have small := isMeagre_iUnion fun n => (p387_l65 notCompact n).isMeagre
  rw [p387_l65_a bounded] at small
  exact fun large => large.elim (fun empty => empty.false (ContinuousMap.const X 0))
    (fun substantial => substantial small)
abbrev NoncompactPseudocompactSourceGivesMeagreCompactOpenSpace := @p354_l51

end Wilansky.TopologyForAnalysis.Appendix
