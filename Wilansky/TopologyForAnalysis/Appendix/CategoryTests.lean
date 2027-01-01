import Wilansky.TopologyForAnalysis.Chapter09.CategoryExamples
import Wilansky.TopologyForAnalysis.Chapter04.BoundedFunctions
import Wilansky.TopologyForAnalysis.Chapter02.RightHalfOpen
import Wilansky.TopologyForAnalysis.Chapter13.CompactMetrization
import Mathlib.Topology.CompactOpen

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter02 Chapter04 Chapter09

theorem p353_l60 :
    let S := range ((↑) : ℚ → ℝ) ∪ Icc (0:ℝ) 1
    BaireSpace ℝ ∧ SecondCategory S ∧ SecondInItself S ∧ ¬ BaireSpace S := by
  intro S
  have large : SecondCategory S := fun small =>
    not_isMeagre_of_isOpen isOpen_Ioo (nonempty_Ioo.mpr (zero_lt_one : (0:ℝ) < 1))
      (small.mono (Ioo_subset_Icc_self.trans subset_union_right))
  refine ⟨inferInstance,large,.inr (fun small => large (problem_9_3_6_first small)),?_⟩
  apply nonBairePatch (U := Ioi (1:ℝ)) isOpen_Ioi nonempty_Ioi
  intro x above
  constructor
  · rintro (rational | inside)
    · exact rational
    · exact ((not_le.mpr above) inside.2).elim
  · exact Or.inl
abbrev RationalsWithIntervalAreNonmeagreButNotBaire := p353_l60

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

private def boundedOnLayer (D : Set X) (n : ℕ) : Set C(X,ℝ) :=
  {f | ∀ x ∈ D, |f x| ≤ (n : ℝ)}

private theorem nowhereDenseBounds [T35Space X] {D : Set X}
    (escapes : ∀ K : Set X, IsCompact K → ¬ D ⊆ K) (n : ℕ) :
    IsNowhereDense (boundedOnLayer D n) := by
  have closed : IsClosed (boundedOnLayer D n) := by
    unfold boundedOnLayer
    simp only [setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (continuous_eval_const x).abs continuous_const
  rw [closed.isNowhereDense_iff]
  apply eq_empty_iff_forall_notMem.mpr
  intro f inside
  obtain ⟨windows,finite,conditions,controls⟩ :=
    ContinuousMap.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inside)
  let support := ⋃ window ∈ windows, window.1
  have compact : IsCompact support :=
    finite.isCompact_biUnion fun window member => (conditions _ _ member).1
  obtain ⟨x,member,outside⟩ := not_subset.mp (escapes support compact)
  obtain ⟨mask,zero,one,_⟩ := p081_l10.mp inferInstance x support compact.isClosed outside
  let changed : C(X,ℝ) := ⟨fun y => f y * mask y + (n + 1 : ℝ) * (1 - mask y),
    (f.continuous.mul mask.continuous).add
      (continuous_const.mul (continuous_const.sub mask.continuous))⟩
  have accepted : changed ∈ boundedOnLayer D n := by
    apply controls
    intro K U member y hit
    have kept : mask y = 1 := one (show y ∈ support from mem_iUnion₂.mpr ⟨(K,U),member,hit⟩)
    simpa [changed,kept] using (conditions K U member).2.2 hit
  have erased : mask x = 0 := zero (mem_singleton x)
  have bound := (le_abs_self (changed x)).trans (accepted x member)
  norm_num [changed,erased] at bound

theorem p387_l65 [T35Space X] (notCompact : ¬ CompactSpace X) (n : ℕ) :
    IsNowhereDense (boundedLayer X n) := by
  have escapes : ∀ K : Set X, IsCompact K → ¬ univ ⊆ K := by
    intro K compact full
    exact notCompact (isCompact_univ_iff.mp ((eq_univ_of_univ_subset full) ▸ compact))
  simpa only [boundedOnLayer,boundedLayer,mem_univ,forall_true_left] using
    nowhereDenseBounds escapes n
abbrev CompactOpenUniformBoundLayersNowhereDense := @p387_l65

-- Continuity bounds each map on some basic neighborhood of x. No compact
-- support controls that neighborhood, so each of the countably many layers is small.
private theorem meagreCompactOpen [T35Space X] [FirstCountableTopology X] (x : X)
    (thin : ∀ K : Set X, IsCompact K → interior K = ∅) : ¬ SecondInItself C(X,ℝ) := by
  obtain ⟨U,basis⟩ := (𝓝 x).exists_antitone_basis
  have escapes (i : ℕ) (K : Set X) (compact : IsCompact K) : ¬ U i ⊆ K := by
    intro inside
    have hit := mem_interior_iff_mem_nhds.mpr (mem_of_superset (basis.mem i) inside)
    rw [thin K compact] at hit
    exact hit
  have small := isMeagre_iUnion fun i => isMeagre_iUnion fun n =>
    (nowhereDenseBounds (escapes i) n).isMeagre
  rintro (empty | large)
  · exact empty.false (ContinuousMap.const X 0)
  apply large
  apply small.mono
  intro f _
  obtain ⟨n,above⟩ := exists_nat_gt |f x|
  obtain ⟨i,inside⟩ := basis.mem_iff.mp
    ((f.continuous.abs.tendsto x).eventually (gt_mem_nhds above))
  exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨n,fun y member =>
    le_of_lt (show |f y| < (n:ℝ) from inside member)⟩⟩

theorem p354_l37_a : ¬ SecondInItself C(ℚ,ℝ) :=
  meagreCompactOpen 0 fun _ compact =>
    Rat.isDenseEmbedding_coe_real.isDenseInducing.interior_compact_eq_empty dense_irrational compact
abbrev RationalCompactOpenFirstCategory := p354_l37_a

theorem p353_l91 : ¬ BaireSpace C(ℚ,ℝ) :=
  fun baire => p354_l37_a theorem_9_3_4
abbrev RationalCompactOpenNotBaire := p353_l91

theorem p353_l18_counterexample :
    letI := Chapter13.initialSegments
    Chapter08.Hemicompact (ℚ × ℕ) ∧ CompactlyCoherentSpace (ℚ × ℕ) ∧
      ¬ BaireSpace C(ℚ × ℕ,ℝ) := by
  letI := Chapter13.initialSegments
  obtain ⟨first,hemi,⟨maps⟩⟩ := Chapter13.initialSegmentModel ℚ
  haveI : FirstCountableTopology ℕ := first
  exact ⟨hemi,Chapter08.problem_8_1_119,fun baire =>
    p353_l91 maps.isOpenEmbedding.baireSpace⟩
abbrev ClosedCompactCobaseOnKSpaceDoesNotEnsureBaire := p353_l18_counterexample

-- The cobase is for all compact sets because of Errata Wilansky-084.
theorem p353_l18_corrected [CompactlyCoherentSpace X] (hemi : Chapter13.CompactCobase X) :
    BaireSpace C(X,ℝ) := by
  haveI := Chapter13.p305_l41 hemi
  haveI : CompleteSpace C(X,ℝ) := Chapter13.problem_13_2_201
  letI := UniformSpace.pseudoMetricSpace C(X,ℝ)
  exact theorem_9_3_2
abbrev AllCompactCobaseOnKSpaceGivesBaire := @p353_l18_corrected

theorem p354_l14 :
    IsCompletelyMetrizableSpace (↥Chapter01.IrrationalNumbers) ∧
      ¬ SecondInItself C(↥Chapter01.IrrationalNumbers,ℝ) := by
  let J := Chapter01.IrrationalNumbers
  haveI : IsCompletelyPseudoMetrizableSpace J := problem_9_1_205
  have dense : Dense J := dense_irrational
  have other : Dense (range (Subtype.val : J → ℝ))ᶜ := by
    rw [Subtype.range_coe]
    change Dense ((range ((↑) : ℚ → ℝ))ᶜ)ᶜ
    rw [compl_compl]
    exact Rat.denseRange_cast
  obtain ⟨x,member⟩ := dense.nonempty
  exact ⟨IsCompletelyMetrizableSpace_of_isCompletelyPseudoMetrizableSpace,
    meagreCompactOpen (⟨x,member⟩ : J) fun _ compact =>
      dense.isDenseInducing_val.interior_compact_eq_empty other compact⟩
abbrev CompletelyMetrizableIrrationalsHaveMeagreCompactOpenSpace := p354_l14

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
