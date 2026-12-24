import Wilansky.TopologyForAnalysis.Chapter06.Suprema
import Wilansky.TopologyForAnalysis.Chapter05.LocalCompactness
import Mathlib.Topology.ExtremallyDisconnected

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Topology Filter TopologicalSpace Chapter04
universe u
variable {X : Type u}

def example_6_2_2 (original : TopologicalSpace X) (extra : Set X) :=
  original ⊓ generateFrom {extra}
abbrev SimpleExtension := @example_6_2_2

variable [original : TopologicalSpace X] {S U : Set X} {x : X}
theorem extraOpen (original : TopologicalSpace X) (S : Set X) :
    IsOpen[SimpleExtension original S] S :=
  (inf_le_right : SimpleExtension original S ≤ generateFrom {S}) _
    (isOpen_generateFrom_of_mem (mem_singleton S))

theorem p111_l23 : SimpleExtension original S = original ↔ IsOpen S := by
  constructor
  · intro same
    rw [← same]
    exact extraOpen _ _
  · intro opened
    exact inf_eq_left.mpr (le_generateFrom fun _ member => (mem_singleton_iff.mp member).symm ▸ opened)
abbrev ExtensionUnchangedIffOpen := @p111_l23

theorem p111_l31 (member : x ∈ S) :
    @nhds X (SimpleExtension original S) x = 𝓝 x ⊓ 𝓟 S := by
  rw [SimpleExtension,example_6_2_2,nhds_inf,nhds_generateFrom]
  simp only [mem_setOf_eq, @and_comm (x ∈ _), iInf_and]
  simp [member]
abbrev InsideExtensionNeighborhood := @p111_l31

theorem p111_l37 (outside : x ∉ S) :
    @nhds X (SimpleExtension original S) x = 𝓝 x := by
  rw [SimpleExtension,example_6_2_2,nhds_inf,nhds_generateFrom]
  simp only [mem_setOf_eq, @and_comm (x ∈ _), iInf_and]
  simp [outside]
abbrev OutsideExtensionNeighborhood := @p111_l37

private theorem insideOriginalInterior (opened : IsOpen[SimpleExtension original S] U) :
    U ⊆ interior (U ∪ Sᶜ) := by
  intro point member
  have near := @IsOpen.mem_nhds X (SimpleExtension original S) _ _ opened member
  apply mem_interior_iff_mem_nhds.mpr
  by_cases included : point ∈ S
  · rw [p111_l31 included,mem_inf_principal',union_comm] at near
    exact near
  · rw [p111_l37 included] at near
    exact mem_of_superset near subset_union_left

theorem denseOpenClosure (dense : Dense S) (opened : IsOpen[SimpleExtension original S] U) :
    @closure X (SimpleExtension original S) U = closure (interior (U ∪ Sᶜ)) := by
  have finer : SimpleExtension original S ≤ original := inf_le_left
  refine Subset.antisymm ((closure.mono finer).trans
    (closure_mono (insideOriginalInterior opened))) ?_
  intro point limit
  apply (@mem_closure_iff_nhds X (SimpleExtension original S) point U).mpr
  intro N near
  have restricted : {y | y ∈ S → y ∈ N} ∈ 𝓝 point := by
    by_cases member : point ∈ S
    · rw [p111_l31 member, mem_inf_principal] at near
      exact near
    rw [p111_l37 member] at near
    exact mem_of_superset near fun _ hy _ => hy
  obtain ⟨W,subset,openW,atPoint⟩ := mem_nhds_iff.mp restricted
  obtain ⟨y,inW,inV⟩ := mem_closure_iff_nhds.mp limit _ (openW.mem_nhds atPoint)
  obtain ⟨z,⟨inW',inV'⟩,inS⟩ := dense.inter_open_nonempty _ (openW.inter isOpen_interior)
    ⟨y,inW,inV⟩
  exact ⟨z,subset inW' inS,(interior_subset inV').resolve_right (not_not.mpr inS)⟩

theorem p111_l26 (dense : Dense S) (newOpen : ¬ IsOpen S) :
    ¬ @RegularSpace X (SimpleExtension original S) := by
  intro regular
  apply newOpen
  apply isOpen_iff_mem_nhds.mpr
  intro point member
  obtain ⟨F,near,closed,inside⟩ :=
    @exists_mem_nhds_isClosed_subset X (SimpleExtension original S) regular point S
      (@IsOpen.mem_nhds X (SimpleExtension original S) _ _ (extraOpen original S) member)
  obtain ⟨W,subset,opened,atPoint⟩ :=
    (@mem_nhds_iff X (SimpleExtension original S) _ _).mp near
  have contained := @closure_minimal X (SimpleExtension original S) W F subset closed
  rw [denseOpenClosure dense opened] at contained
  exact mem_of_superset (isOpen_interior.mem_nhds (insideOriginalInterior opened atPoint))
    (subset_closure.trans (contained.trans inside))
abbrev DenseNewOpenDestroysRegularity := @p111_l26

abbrev rationalExtension := SimpleExtension (inferInstance : TopologicalSpace ℝ)
  (range ((↑) : ℚ → ℝ))
theorem p111_l42 : @T2Space ℝ rationalExtension ∧ ¬ @RegularSpace ℝ rationalExtension := by
  refine ⟨t2Space_antitone inf_le_left (inferInstance : T2Space ℝ),
    p111_l26 Rat.denseRange_cast ?_⟩
  intro opened
  obtain ⟨x,⟨r,rfl⟩,irr⟩ := dense_irrational.inter_open_nonempty _ opened (range_nonempty _)
  exact irr (mem_range_self r)
abbrev RationalExtensionHausdorffNotRegular := p111_l42

theorem p111_l59 : ¬ @LocallyCompactSpace ℝ rationalExtension := by
  intro compact
  letI := rationalExtension
  haveI := p111_l42.1
  exact p111_l42.2 inferInstance
abbrev RationalExtensionNotLocallyCompact := p111_l59

def splitAlong (t : TopologicalSpace X) (S : Set X) :=
  SimpleExtension (SimpleExtension t S) Sᶜ

theorem splitProperties (t : TopologicalSpace X) (S : Set X) :
    splitAlong t S ≤ t ∧ @IsClopen X (splitAlong t S) S ∧
    induced (Subtype.val : S → X) (splitAlong t S) = induced Subtype.val t := by
  refine ⟨inf_le_left.trans inf_le_left,⟨(@isOpen_compl_iff X S (splitAlong t S)).mp
    (extraOpen (SimpleExtension t S) Sᶜ),
    (inf_le_left : splitAlong t S ≤ SimpleExtension t S) _ (extraOpen _ _)⟩,?_⟩
  have trivialGenerator (A : Set S) (opened : IsOpen[⊤] A) : generateFrom {A} = ⊤ :=
    top_unique (le_generateFrom fun _ member => (mem_singleton_iff.mp member).symm ▸ opened)
  simp [splitAlong,SimpleExtension,example_6_2_2,induced_inf,induced_generateFrom_eq,
    show (Subtype.val : S → X) ⁻¹' S = univ from by ext; simp,
    trivialGenerator univ (@isOpen_univ S ⊤),trivialGenerator ∅ (@isOpen_empty S ⊤)]

def LosesOnRefinement (P : SpaceProperty.{u}) :=
  ∃ (Y : Type u) (t finer : TopologicalSpace Y), finer < t ∧ @P Y t ∧ ¬ @P Y finer

theorem loseOnSplit {P : SpaceProperty.{u}} (fails : ¬ Hereditary P)
    (restriction : ∀ (Y : Type u) [TopologicalSpace Y], P Y →
      ∀ A : Set Y, IsClopen A → P A) : LosesOnRefinement P := by
  unfold Hereditary p069_l28 at fails
  push Not at fails
  obtain ⟨Y,t,initial,A,bad⟩ := fails
  obtain ⟨refines,clopen,unchanged⟩ := splitProperties t A
  have failsSplit : ¬ @P Y (splitAlong t A) := by
    intro good
    have restricted : @P A (induced Subtype.val (splitAlong t A)) :=
      @restriction Y (splitAlong t A) good A clopen
    rw [unchanged] at restricted
    exact bad restricted
  exact ⟨Y,t,_,lt_of_le_of_ne refines (fun same => failsSplit (same.symm ▸ initial)),
    initial,failsSplit⟩

theorem example_6_2_3 (P : SpaceProperty.{u}) (fails : ¬ Hereditary P)
    (hereditaryOnOneSide : ClosedHereditary P ∨ OpenHereditary P) : LosesOnRefinement P :=
  loseOnSplit fails fun Y t good A clopen => hereditaryOnOneSide.elim
    (fun closed => closed Y good A clopen.1) (fun opened => opened Y good A clopen.2)
abbrev NonhereditaryRefinementFailure := example_6_2_3

theorem problem_6_2_7 (P : SpaceProperty.{u}) (fails : ¬ Hereditary P)
    (preservedOnOpenClosures : ∀ (Y : Type u) [TopologicalSpace Y], P Y →
      ∀ A : Set Y, IsOpen A → P (closure A)) : LosesOnRefinement P := by
  apply loseOnSplit fails
  intro Y t good A clopen
  have restricted := preservedOnOpenClosures Y good A clopen.2
  rw [clopen.1.closure_eq] at restricted
  exact restricted
abbrev OpenClosureRefinementFailure := problem_6_2_7

theorem problem_6_2_111 (thin : IsNowhereDense S) (notClosed : ¬ IsClosed S) :
    ¬ @ExtremallyDisconnected X (SimpleExtension original S) := by
  intro disconnected
  have equal : @closure X (SimpleExtension original S) S = closure S := by
    refine Subset.antisymm (closure.mono (show SimpleExtension original S ≤ original from
      inf_le_left)) ?_
    intro point limit
    by_cases member : point ∈ S
    · exact (@subset_closure X (SimpleExtension original S) S) member
    rw [@mem_closure_iff_frequently X (SimpleExtension original S) point S,p111_l37 member]
    exact mem_closure_iff_frequently.mp limit
  have opened := @ExtremallyDisconnected.open_closure X (SimpleExtension original S)
    disconnected S (extraOpen original S)
  rw [equal] at opened
  apply notClosed
  apply isClosed_of_closure_subset
  intro point limit
  by_contra outside
  have near := @IsOpen.mem_nhds X (SimpleExtension original S) _ _ opened limit
  rw [p111_l37 outside] at near
  exact (show point ∉ interior (closure S) by rw [show interior (closure S) = ∅ from thin]; simp)
    (mem_interior_iff_mem_nhds.mpr near)
abbrev ThinNewOpenObstructsExtremeDisconnection := @problem_6_2_111

theorem problem_6_2_112 [ExtremallyDisconnected X] (dense : Dense S) :
    @ExtremallyDisconnected X (SimpleExtension original S) := by
  refine @ExtremallyDisconnected.mk X (SimpleExtension original S) ?_
  intro W opened
  rw [denseOpenClosure dense opened]
  exact (inf_le_left : SimpleExtension original S ≤ original) _
    (ExtremallyDisconnected.open_closure _ isOpen_interior)
abbrev DenseExtensionPreservesExtremeDisconnection := @problem_6_2_112

end Wilansky.TopologyForAnalysis.Chapter06
