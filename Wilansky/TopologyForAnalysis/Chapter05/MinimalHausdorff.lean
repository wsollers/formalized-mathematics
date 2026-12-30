import Wilansky.TopologyForAnalysis.Chapter05.CompactMaps

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter05
open Set Filter Topology

-- Each row consists of two convergent sequences with a common limit.
-- The two ends see opposite arms of all sufficiently late rows.
inductive TwoEnds
  | cap (side : Bool)
  | joint (row : ℕ)
  | leaf (row : ℕ) (side : Bool) (index : ℕ)

namespace TwoEnds

instance space : TopologicalSpace TwoEnds where
  IsOpen U := (∀ b, cap b ∈ U → ∀ᶠ n in atTop, ∀ i, leaf n b i ∈ U) ∧
    (∀ n, joint n ∈ U → ∀ b, ∀ᶠ i in atTop, leaf n b i ∈ U)
  isOpen_univ := ⟨fun _ _ => .of_forall fun _ _ => trivial,
    fun _ _ _ => .of_forall fun _ => trivial⟩
  isOpen_inter _ _ a b := ⟨fun c h => ((a.1 c h.1).and (b.1 c h.2)).mono
    fun _ both i => ⟨both.1 i,both.2 i⟩,fun n h c => (a.2 n h.1 c).and (b.2 n h.2 c)⟩
  isOpen_sUnion _ opened := by
    constructor
    · rintro b ⟨U,member,hit⟩
      exact ((opened U member).1 b hit).mono fun _ h i => mem_sUnion.mpr ⟨U,member,h i⟩
    · rintro n ⟨U,member,hit⟩ b
      exact ((opened U member).2 n hit b).mono fun _ h => mem_sUnion.mpr ⟨U,member,h⟩

private def row (n : ℕ) : Set TwoEnds :=
  ⋃ b, insert (joint n) (range (leaf n b))

private theorem compactRow (n : ℕ) : IsCompact (row n) := by
  apply isCompact_iUnion
  intro b
  have limit : Tendsto (leaf n b) atTop (𝓝 (joint n)) :=
    tendsto_nhds.mpr fun _ opened hit => opened.2 n hit b
  exact limit.isCompact_insert_range

private theorem clopenRow (n : ℕ) : IsClopen (row n) := by
  constructor
  · apply isOpen_compl_iff.mp
    constructor
    · intro b _
      filter_upwards [eventually_gt_atTop n] with m later
      intro i hit
      obtain ⟨c,eq | ⟨j,eq⟩⟩ := mem_iUnion.mp hit
      · cases eq
      exact later.ne (leaf.inj eq).1
    · intro m outside b
      refine .of_forall fun i hit => ?_
      obtain ⟨c,eq | ⟨j,eq⟩⟩ := mem_iUnion.mp hit
      · cases eq
      exact outside (mem_iUnion.mpr ⟨c,Or.inl (congrArg joint (leaf.inj eq).1.symm)⟩)
  constructor
  · intro b hit
    obtain ⟨_,eq | ⟨_,eq⟩⟩ := mem_iUnion.mp hit <;> cases eq
  · intro m hit b
    obtain ⟨_,eq | ⟨_,eq⟩⟩ := mem_iUnion.mp hit
    · cases eq
      exact .of_forall fun i => mem_iUnion.mpr ⟨b,Or.inr (mem_range_self i)⟩
    cases eq

private def arm (b : Bool) : Set TwoEnds := insert (cap b) (⋃ n, range (leaf n b))

private theorem openArm (b : Bool) : IsOpen (arm b) := by
  constructor
  · rintro c (eq | hit)
    · cases eq
      exact .of_forall fun n i => Or.inr (mem_iUnion.mpr ⟨n,mem_range_self i⟩)
    obtain ⟨_,_,impossible⟩ := mem_iUnion.mp hit
    cases impossible
  · rintro n (eq | hit)
    · cases eq
    obtain ⟨_,_,impossible⟩ := mem_iUnion.mp hit
    cases impossible

private theorem clopenLeaf (n : ℕ) (b : Bool) (i : ℕ) :
    IsClopen ({leaf n b i} : Set TwoEnds) := by
  refine ⟨isOpen_compl_iff.mp ⟨?_,?_⟩,⟨fun _ eq => (by cases eq),fun _ eq => (by cases eq)⟩⟩
  · intro c _
    filter_upwards [eventually_gt_atTop n] with m later
    exact fun j eq => later.ne' (leaf.inj eq).1
  intro m _ c
  filter_upwards [eventually_gt_atTop i] with j later
  exact fun eq => later.ne' (leaf.inj eq).2.2

private theorem hausdorff : T2Space TwoEnds := by
  constructor
  intro x y different
  by_cases cut : ∃ U : Set TwoEnds, IsClopen U ∧ (x ∈ U ↔ y ∉ U)
  · obtain ⟨U,both,opposite⟩ := cut
    by_cases hit : x ∈ U
    · exact ⟨U,Uᶜ,both.2,both.1.isOpen_compl,hit,opposite.mp hit,disjoint_compl_right⟩
    exact ⟨Uᶜ,U,both.1.isOpen_compl,both.2,hit,not_not.mp (mt opposite.mpr hit),disjoint_compl_left⟩
  have same (U : Set TwoEnds) (both : IsClopen U) : x ∈ U ↔ y ∈ U := by
    by_contra h
    exact cut ⟨U,both,by tauto⟩
  cases x <;> cases y
  case cap.cap b c =>
    refine ⟨_,_,openArm b,openArm c,Or.inl rfl,Or.inl rfl,disjoint_left.mpr ?_⟩
    rintro z (rfl | left) (right | right)
    · exact different right
    · obtain ⟨_,_,eq⟩ := mem_iUnion.mp right; cases eq
    · obtain ⟨_,_,rfl⟩ := mem_iUnion.mp left; cases right
    · obtain ⟨_,_,rfl⟩ := mem_iUnion.mp left
      obtain ⟨_,_,eq⟩ := mem_iUnion.mp right
      exact different (congrArg cap (leaf.inj eq).2.1.symm)
  case cap.joint b n =>
    have h := (same _ (clopenRow n)).mpr (mem_iUnion.mpr ⟨b,Or.inl rfl⟩)
    obtain ⟨_,eq | ⟨_,eq⟩⟩ := mem_iUnion.mp h <;> cases eq
  case joint.cap n b =>
    have h := (same _ (clopenRow n)).mp (mem_iUnion.mpr ⟨b,Or.inl rfl⟩)
    obtain ⟨_,eq | ⟨_,eq⟩⟩ := mem_iUnion.mp h <;> cases eq
  case joint.joint n m =>
    have h := (same _ (clopenRow n)).mp (mem_iUnion.mpr ⟨false,Or.inl rfl⟩)
    obtain ⟨_,eq | ⟨_,eq⟩⟩ := mem_iUnion.mp h
    · exact (different (Eq.symm eq)).elim
    cases eq
  case cap.leaf _ n b i => exact (different ((same _ (clopenLeaf n b i)).mpr rfl)).elim
  case joint.leaf _ n b i => exact (different ((same _ (clopenLeaf n b i)).mpr rfl)).elim
  case leaf.cap n b i _ => exact (different (Eq.symm ((same _ (clopenLeaf n b i)).mp rfl))).elim
  case leaf.joint n b i _ => exact (different (Eq.symm ((same _ (clopenLeaf n b i)).mp rfl))).elim
  case leaf.leaf n b i _ _ _ => exact (different (Eq.symm ((same _ (clopenLeaf n b i)).mp rfl))).elim

private theorem noncompact : ¬ CompactSpace TwoEnds := by
  intro compact
  let U (n : ℕ) : Set TwoEnds := {p | ∀ m, p = joint m → m = n}
  have opened (n) : IsOpen (U n) :=
    ⟨fun _ _ => .of_forall fun _ _ _ eq => (by cases eq),
     fun _ _ _ => .of_forall fun _ _ eq => (by cases eq)⟩
  have cover : univ ⊆ ⋃ n, U n := by
    intro p _
    cases p with
    | cap _ => exact mem_iUnion.mpr ⟨0,fun _ eq => by cases eq⟩
    | joint m => exact mem_iUnion.mpr ⟨m,fun _ eq => (joint.inj eq).symm⟩
    | leaf _ _ _ => exact mem_iUnion.mpr ⟨0,fun _ eq => by cases eq⟩
  obtain ⟨J,finite⟩ := p100_l50.mp compact U opened cover
  obtain ⟨n,missing⟩ := J.finite_toSet.exists_notMem
  obtain ⟨m,chosen,hit⟩ := mem_iUnion₂.mp (finite (mem_univ (joint n)))
  exact missing ((hit n rfl).symm ▸ chosen)

-- A weak neighborhood disjoint from a neighborhood of one end misses
-- that entire late arm, and hence the common limits of the late rows.
private theorem minimal : MinimalHausdorff space := by
  refine ⟨hausdorff,fun t weaker separated => le_antisymm ?_ weaker⟩
  intro U opened
  apply (@isOpen_iff_mem_nhds TwoEnds t U).mpr
  intro p hit
  have avoid (b : Bool) : ∃ V : Set TwoEnds, IsOpen[t] V ∧ p ∈ V ∧
      (cap b ∈ V → cap b ∈ U) ∧
      (∀ᶠ n in atTop, (∀ i, leaf n b i ∈ V → leaf n b i ∈ U) ∧
        (joint n ∈ V → p = cap b)) := by
    by_cases endpt : p = cap b
    · refine ⟨univ,@isOpen_univ _ t,trivial,fun _ => endpt ▸ hit,?_⟩
      exact (opened.1 b (endpt ▸ hit)).mono fun _ h => ⟨fun i _ => h i,fun _ => endpt⟩
    obtain ⟨V,W,left,right,first,second,apart⟩ := @t2_separation _ t separated p (cap b) endpt
    refine ⟨V,left,first,fun h => (disjoint_left.mp apart h second).elim,?_⟩
    filter_upwards [(weaker _ right).1 b second] with n full
    refine ⟨fun i h => (disjoint_left.mp apart h (full i)).elim,fun h => ?_⟩
    obtain ⟨i,member⟩ := ((weaker _ left).2 n h b).exists
    exact (disjoint_left.mp apart member (full i)).elim
  choose V good around ends late using avoid
  obtain ⟨N,beyond⟩ := eventually_atTop.mp (eventually_all.mpr late)
  let K := ⋃ n ∈ Iio N, row n
  have closed : @IsClosed TwoEnds t (K ∩ Uᶜ) := by
    letI : TopologicalSpace TwoEnds := space
    have compact : IsCompact K := (finite_Iio N).isCompact_biUnion fun n _ => compactRow n
    have small := @IsCompact.image TwoEnds TwoEnds space t (K ∩ Uᶜ) id
      (compact.inter_right opened.isClosed_compl) (continuous_id_of_le weaker)
    rw [image_id] at small
    exact @IsCompact.isClosed _ t separated _ small
  letI := t
  have window : IsOpen (⋂ b, V b) := isOpen_iInter_of_finite good
  have member : p ∈ (⋂ b, V b) ∩ (K ∩ Uᶜ)ᶜ :=
    ⟨mem_iInter.mpr around,fun h => h.2 hit⟩
  apply Filter.mem_of_superset ((window.inter closed.isOpen_compl).mem_nhds member)
  intro q h
  have early : q ∈ K → q ∈ U := fun k => Classical.byContradiction fun no => h.2 ⟨k,no⟩
  cases q with
  | cap b => exact ends b (mem_iInter.mp h.1 b)
  | joint n =>
    rcases lt_or_ge n N with before | after
    · exact early (mem_iUnion₂.mpr ⟨n,before,mem_iUnion.mpr ⟨false,Or.inl rfl⟩⟩)
    have eq (b) := (beyond n after b).2 (mem_iInter.mp h.1 b)
    exact (Bool.false_ne_true (cap.inj ((eq false).symm.trans (eq true)))).elim
  | leaf n b i =>
    rcases lt_or_ge n N with before | after
    · exact early (mem_iUnion₂.mpr ⟨n,before,mem_iUnion.mpr ⟨b,Or.inr (mem_range_self i)⟩⟩)
    exact (beyond n after b).1 i (mem_iInter.mp h.1 b)

end TwoEnds

theorem p104_l28 : MinimalHausdorff TwoEnds.space ∧ ¬ CompactSpace TwoEnds :=
  ⟨TwoEnds.minimal,TwoEnds.noncompact⟩
abbrev NoncompactMinimalHausdorffSpace := p104_l28

end Wilansky.TopologyForAnalysis.Chapter05
