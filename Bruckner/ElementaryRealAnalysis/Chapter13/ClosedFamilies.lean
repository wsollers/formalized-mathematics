import Mathlib.Tactic.Choose
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Perfect
import Mathlib.Topology.UnitInterval

/-! §13.15, Problems 1 and 3 (PDF 946–947), Notes 377 and 379 (PDF 962).
In the interval argument all interiors are relative to `[0,1]`, including
at the two endpoints. A countable partition may include empty pieces. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter
open scoped Topology unitInterval

variable {X : Type*} [MetricSpace X]

theorem note_377 (𝒜 : Set (Set X)) (hc : ∀ A ∈ 𝒜, IsClosed A)
    (ht : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ⊆ B ∨ B ⊆ A)
    (hn : ¬ ∃ 𝒞 ⊆ 𝒜, 𝒞.Countable ∧ ⋃₀ 𝒞 = ⋃₀ 𝒜) :
    IsClosed (⋃₀ 𝒜) := by
  classical
  refine IsSeqClosed.isClosed fun u x hu hx => ?_
  choose F hF huF using fun n => mem_sUnion.mp (hu n)
  have hsub : range F ⊆ 𝒜 := by
    rintro _ ⟨n, rfl⟩
    exact hF n
  have hmiss : ¬ ⋃₀ 𝒜 ⊆ ⋃₀ range F :=
    fun h => hn ⟨range F, hsub, countable_range F, (sUnion_subset_sUnion hsub).antisymm h⟩
  obtain ⟨y, hy, hyF⟩ := not_subset.mp hmiss
  obtain ⟨A, hA, hyA⟩ := mem_sUnion.mp hy
  -- Any member containing the missed point must contain every selected member.
  refine mem_sUnion_of_mem ((hc A hA).mem_of_tendsto hx (Eventually.of_forall ?_)) hA
  intro n
  rcases ht (F n) (hF n) A hA with h | h
  · exact h (huF n)
  · exact (hyF (mem_sUnion_of_mem (h hyA) (mem_range_self n))).elim

abbrev ClosedChainUnionWithoutCountableSubcoverIsClosed := @note_377

theorem exercise_13_15_1 (𝒜 : Set (Set X)) (hc : ∀ A ∈ 𝒜, IsClosed A)
    (ht : ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ⊆ B ∨ B ⊆ A) :
    ∃ 𝒞 : Set (Set X), 𝒞.Countable ∧ (∀ C ∈ 𝒞, IsClosed C) ∧ ⋃₀ 𝒞 = ⋃₀ 𝒜 := by
  by_cases h : ∃ 𝒞 ⊆ 𝒜, 𝒞.Countable ∧ ⋃₀ 𝒞 = ⋃₀ 𝒜
  · obtain ⟨𝒞, hs, hcount, heq⟩ := h
    exact ⟨𝒞, hcount, fun C hC => hc C (hs hC), heq⟩
  · refine ⟨{⋃₀ 𝒜}, countable_singleton _, ?_, sUnion_singleton _⟩
    rintro C hC
    rw [mem_singleton_iff.mp hC]
    exact note_377 𝒜 hc ht h

abbrev ClosedChainUnionIsCountableUnionOfClosedSets := @exercise_13_15_1

variable {ι : Type*} [Countable ι]

private theorem closedIntervalRefinement (E : ι → Set I) :
    ∃ 𝒥 : Set (Set I), 𝒥.Countable ∧
      (∀ J ∈ 𝒥, (∃ a b : I, a < b ∧ J = Icc a b) ∧ ∃ i, J ⊆ E i) ∧
      (⋃ J ∈ 𝒥, interior J) = ⋃ i, interior (E i) := by
  let 𝒮 : Set (Set I) := {J | (∃ a b : I, a < b ∧ J = Icc a b) ∧ ∃ i, J ⊆ E i}
  obtain ⟨𝒥, hsub, hc, heq⟩ := TopologicalSpace.isOpen_biUnion_countable 𝒮 interior
    (fun _ _ => isOpen_interior)
  refine ⟨𝒥, hc, fun _ h => hsub h, heq.trans (Subset.antisymm ?_ ?_)⟩
  · refine iUnion₂_subset fun J hJ => ?_
    obtain ⟨i, hi⟩ := hJ.2
    exact (interior_mono hi).trans (subset_iUnion (fun i => interior (E i)) i)
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨a, b, hab, hm, hs⟩ :=
      exists_Icc_mem_subset_of_mem_nhds (mem_interior_iff_mem_nhds.mp hi)
    have hxJ := mem_interior_iff_mem_nhds.mpr hm
    have hlt : a < b := by
      refine (hab.1.trans hab.2).lt_of_ne ?_
      intro he
      rw [he, Icc_self, interior_singleton] at hxJ
      exact hxJ
    exact mem_iUnion₂.mpr ⟨Icc a b, ⟨⟨a, b, hlt, rfl⟩, i, hs⟩, hxJ⟩

/-- Note 379. In a nontrivial partition, deleting the relative interiors
leaves a nonempty perfect nowhere dense set. No piece has interior on it. -/
theorem note_379 (E : ι → Set I) (hc : ∀ i, IsClosed (E i))
    (hd : Pairwise fun i j => Disjoint (E i) (E j)) (hU : ⋃ i, E i = univ) :
    (∃ i, ∃ a b : I, a < b ∧ Icc a b ⊆ E i) ∧
    ∃ 𝒥 : Set (Set I), 𝒥.Countable ∧
      (∀ J ∈ 𝒥, (∃ a b : I, a < b ∧ J = Icc a b) ∧ ∃ i, J ⊆ E i) ∧
      Dense (⋃₀ 𝒥) ∧ ∃ H : Set I, H = (⋃ J ∈ 𝒥, interior J)ᶜ ∧
        Perfect H ∧ IsNowhereDense H ∧ ((∀ i, E i ≠ univ) → H.Nonempty) ∧
        ∀ i, interior ((Subtype.val : H → I) ⁻¹' E i) = ∅ := by
  let G := ⋃ i, interior (E i)
  let H := Gᶜ
  have hG : Dense G := dense_iUnion_interior_of_closed hc hU
  have hopen : IsOpen G := isOpen_iUnion fun _ => isOpen_interior
  have hH : IsClosed H := hopen.isClosed_compl
  have covered (x : I) : ∃ i, x ∈ E i :=
    mem_iUnion.mp (hU.symm.subset (mem_univ x))
  have hOff {i : ι} {x : I} (hx : x ∈ E i) (hxH : x ∉ H) : x ∈ interior (E i) := by
    have hxG : x ∈ G := Classical.byContradiction hxH
    obtain ⟨j, hj⟩ := mem_iUnion.mp hxG
    have he : i = j := Classical.byContradiction fun h =>
      disjoint_left.mp (hd h) hx (interior_subset hj)
    exact he.symm ▸ hj
  -- If a neighborhood met H in just one piece, each other piece would
  -- split a smaller connected interval into two disjoint open parts.
  have escape (x : I) (hx : x ∈ H) (U : Set I) (hU' : U ∈ 𝓝 x) (i : ι) :
      ∃ y ∈ U ∩ H, y ∉ E i := by
    by_contra h
    have hsub : U ∩ H ⊆ E i :=
      fun y hy => Classical.byContradiction fun hn => h ⟨y, hy, hn⟩
    obtain ⟨a, b, hxJ, hm, hs⟩ := exists_Icc_mem_subset_of_mem_nhds hU'
    change x ∉ G at hx
    apply hx
    refine mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr (mem_of_superset hm ?_)⟩
    intro y hy
    obtain ⟨j, hj⟩ := covered y
    by_cases he : j = i
    · exact he ▸ hj
    have dis := disjoint_left.mp (hd he)
    have localOpen (z : I) (hz : z ∈ Icc a b) (hzj : z ∈ E j) : z ∈ interior (E j) :=
      hOff hzj (fun hzH => dis hzj (hsub ⟨hs hz, hzH⟩))
    have hSplit : Icc a b ⊆ (E j)ᶜ ∪ interior (E j) := by
      intro z hz
      by_cases hzj : z ∈ E j
      · exact Or.inr (localOpen z hz hzj)
      · exact Or.inl hzj
    have hpre : IsPreconnected (Icc a b) := isPreconnected_Icc
    obtain ⟨z, _, hnot, hint⟩ := hpre _ _ (hc j).isOpen_compl isOpen_interior
      hSplit ⟨x, hxJ, fun hxj => dis hxj (hsub ⟨hs hxJ, hx⟩)⟩ ⟨y, hy, localOpen y hy hj⟩
    exact (hnot (interior_subset hint)).elim
  obtain ⟨𝒥, hcount, hJ, heq⟩ := closedIntervalRefinement E
  have hD : Dense (⋃ J ∈ 𝒥, interior J) := heq.symm ▸ hG
  refine ⟨?_, 𝒥, hcount, hJ, hD.mono ?_, H, congrArg (·ᶜ) heq.symm,
    ⟨hH, preperfect_iff_nhds.mpr ?_⟩, hH.isNowhereDense_iff.mpr hG.interior_compl, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hD.nonempty
    obtain ⟨J, hJ', _⟩ := mem_iUnion₂.mp hx
    obtain ⟨⟨a, b, hab, rfl⟩, i, hi⟩ := hJ J hJ'
    exact ⟨i, a, b, hab, hi⟩
  · exact iUnion₂_subset fun J hj => interior_subset.trans (subset_sUnion_of_mem hj)
  · intro x hx U hU'
    obtain ⟨i, hi⟩ := covered x
    obtain ⟨y, hy, hyi⟩ := escape x hx U hU' i
    exact ⟨y, hy, fun he => hyi (he.symm ▸ hi)⟩
  · intro hproper
    by_contra h
    obtain ⟨i, hi⟩ := covered 0
    have ho : IsOpen (E i) := subset_interior_iff_isOpen.mp
      (fun x hx => hOff hx fun hxH => h ⟨x, hxH⟩)
    exact hproper i (IsClopen.eq_univ ⟨hc i, ho⟩ ⟨0, hi⟩)
  · intro i
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨U, hU', hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
      (preimage_coe_mem_nhds_subtype.mp (mem_interior_iff_mem_nhds.mp hx))
    obtain ⟨y, hy, hyi⟩ := escape x.val x.property U hU' i
    exact hyi (hs hy)

abbrev ClosedPartitionIntervalRefinementAndCantorRemainder := @note_379

theorem exercise_13_15_3 (E : ι → Set ℝ) (hc : ∀ i, IsClosed (E i))
    (hd : Pairwise fun i j => Disjoint (E i) (E j)) (hU : ⋃ i, E i = Icc 0 1) :
    ∃ i, E i = Icc 0 1 ∧ ∀ j, j ≠ i → E j = ∅ := by
  let F (i : ι) := (Subtype.val : I → ℝ) ⁻¹' E i
  have hF (i : ι) : IsClosed (F i) := (hc i).preimage continuous_subtype_val
  have hdF : Pairwise fun i j => Disjoint (F i) (F j) :=
    fun _ _ h => disjoint_left.mpr fun _ hx hy => disjoint_left.mp (hd h) hx hy
  have hUF : ⋃ i, F i = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show x.val ∈ ⋃ i, E i from hU.symm.subset x.property)
    exact mem_iUnion.mpr ⟨i, hi⟩
  have hfull : ∃ i, F i = univ := by
    by_contra h
    obtain ⟨_, _, _, _, _, H, _, hp, _, hne, hempty⟩ := note_379 F hF hdF hUF
    letI : Nonempty H := (hne (fun i hi => h ⟨i, hi⟩)).to_subtype
    letI : CompactSpace H := isCompact_iff_compactSpace.mp hp.closed.isCompact
    have cover : ⋃ i, (Subtype.val : H → I) ⁻¹' F i = univ := by
      rw [← preimage_iUnion, hUF, preimage_univ]
    obtain ⟨i, hi⟩ := nonempty_interior_of_iUnion_of_closed
      (fun i => (hF i).preimage (continuous_subtype_val : Continuous (Subtype.val : H → I))) cover
    exact hi.ne_empty (hempty i)
  obtain ⟨i, hi⟩ := hfull
  have hsub (j : ι) : E j ⊆ Icc 0 1 := (subset_iUnion E j).trans hU.subset
  have hall : Icc (0 : ℝ) 1 ⊆ E i := fun x hx => hi.symm.subset (mem_univ (⟨x, hx⟩ : I))
  exact ⟨i, (hsub i).antisymm hall, fun j hj => eq_empty_iff_forall_notMem.mpr
    fun _ hx => disjoint_left.mp (hd hj) hx (hall (hsub j hx))⟩

abbrev CountableDisjointClosedPartitionOfUnitIntervalIsTrivial := @exercise_13_15_3

end Bruckner.ElementaryRealAnalysis.Chapter13
