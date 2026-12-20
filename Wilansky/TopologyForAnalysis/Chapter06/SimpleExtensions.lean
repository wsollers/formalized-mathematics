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
  simp [SimpleExtension,example_6_2_2,nhds_inf,nhds_generateFrom,member]
abbrev InsideExtensionNeighborhood := @p111_l31

theorem p111_l37 (outside : x ∉ S) :
    @nhds X (SimpleExtension original S) x = 𝓝 x := by
  simp [SimpleExtension,example_6_2_2,nhds_inf,nhds_generateFrom,outside]
abbrev OutsideExtensionNeighborhood := @p111_l37

theorem denseOpenClosure (dense : Dense S) (opened : IsOpen[SimpleExtension original S] U) :
    @closure X (SimpleExtension original S) U = closure (interior (U ∪ Sᶜ)) := by
  let V := interior (U ∪ Sᶜ)
  have inside : U ⊆ V := by
    intro point member
    have near := opened.mem_nhds member
    apply mem_interior_iff_mem_nhds.mpr
    by_cases included : point ∈ S
    · rw [p111_l31 included,mem_inf_principal] at near
      exact mem_of_superset near fun y implication => or_iff_not_imp_right.mpr
        fun notOutside => implication (not_not.mp notOutside)
    · rw [p111_l37 included] at near
      exact mem_of_superset near subset_union_left
  refine Subset.antisymm (closure_minimal inside ?_) ?_
  · exact isClosed_closure.preimage (show Continuous[SimpleExtension original S,original] id from
      continuous_id_of_le inf_le_left)
  intro point limit
  apply mem_closure_iff_nhds.mpr
  intro N near
  have restricted : ∀ᶠ y in 𝓝 point, y ∈ S → y ∈ N := by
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
      ((extraOpen original S).mem_nhds member)
  obtain ⟨W,subset,opened,atPoint⟩ := mem_nhds_iff.mp near
  have contained := closure_minimal subset closed
  rw [denseOpenClosure dense opened] at contained
  rw [p111_l31 member,mem_inf_principal] at near
  refine mem_of_superset (show interior (W ∪ Sᶜ) ∈ 𝓝 point from ?_)
    (subset_closure.trans (contained.trans inside))
  apply isOpen_interior.mem_nhds
  apply mem_interior_iff_mem_nhds.mpr
  have nearW := opened.mem_nhds atPoint
  rw [p111_l31 member,mem_inf_principal] at nearW
  exact mem_of_superset nearW fun y implication => or_iff_not_imp_right.mpr
    fun notOutside => implication (not_not.mp notOutside)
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
  refine ⟨inf_le_left.trans inf_le_left,⟨isOpen_compl_iff.mp (extraOpen _ _),
    (inf_le_left : splitAlong t S ≤ SimpleExtension t S) _ (extraOpen _ _)⟩,?_⟩
  simp [splitAlong,SimpleExtension,example_6_2_2,induced_inf,induced_generateFrom_eq,
    show (Subtype.val : S → X) ⁻¹' S = univ from by ext; simp]

def LosesOnRefinement (P : SpaceProperty.{u}) :=
  ∃ (Y : Type u) (t finer : TopologicalSpace Y), finer < t ∧ @P Y t ∧ ¬ @P Y finer

theorem loseOnSplit {P : SpaceProperty.{u}} (fails : ¬ Hereditary P)
    (restriction : ∀ (Y : Type u) [TopologicalSpace Y], P Y →
      ∀ A : Set Y, IsClopen A → P A) : LosesOnRefinement P := by
  unfold Hereditary p069_l28 at fails
  push Not at fails
  obtain ⟨Y,t,initial,A,bad⟩ := fails
  obtain ⟨refines,clopen,unchanged⟩ := splitProperties t A
  have failsSplit : ¬ @P Y (splitAlong t A) := fun good => bad
    (show @P A (induced Subtype.val t) from unchanged ▸ @restriction Y _ good A clopen)
  exact ⟨Y,t,_,lt_of_le_of_ne refines (fun same => failsSplit (same.symm ▸ initial)),
    initial,failsSplit⟩

theorem example_6_2_3 (P : SpaceProperty.{u}) (fails : ¬ Hereditary P)
    (partial : ClosedHereditary P ∨ OpenHereditary P) : LosesOnRefinement P :=
  loseOnSplit fails fun Y t good A clopen => partial.elim
    (fun closed => closed Y good A clopen.1) (fun opened => opened Y good A clopen.2)
abbrev NonhereditaryRefinementFailure := example_6_2_3

theorem problem_6_2_7 (P : SpaceProperty.{u}) (fails : ¬ Hereditary P)
    (partial : ∀ (Y : Type u) [TopologicalSpace Y], P Y →
      ∀ A : Set Y, IsOpen A → P (closure A)) : LosesOnRefinement P := by
  apply loseOnSplit fails
  intro Y t good A clopen
  simpa only [clopen.1.closure_eq] using partial Y good A clopen.2
abbrev OpenClosureRefinementFailure := problem_6_2_7

theorem problem_6_2_111 (thin : IsNowhereDense S) (notClosed : ¬ IsClosed S) :
    ¬ @ExtremallyDisconnected X (SimpleExtension original S) := by
  intro disconnected
  have equal : @closure X (SimpleExtension original S) S = closure S := by
    refine Subset.antisymm (closure_minimal subset_closure
      (isClosed_closure.preimage (show Continuous[SimpleExtension original S,original] id from
        continuous_id_of_le inf_le_left))) ?_
    intro point limit
    by_cases member : point ∈ S
    · exact subset_closure member
    rw [mem_closure_iff_frequently,p111_l37 member]
    exact mem_closure_iff_frequently.mp limit
  have opened := disconnected.open_closure _ (extraOpen original S)
  rw [equal] at opened
  apply notClosed
  apply isClosed_of_closure_subset
  intro point limit
  by_contra outside
  have near := opened.mem_nhds limit
  rw [p111_l37 outside] at near
  exact (show point ∉ interior (closure S) by rw [show interior (closure S) = ∅ from thin]; simp)
    (mem_interior_iff_mem_nhds.mpr near)
abbrev ThinNewOpenObstructsExtremeDisconnection := @problem_6_2_111

theorem problem_6_2_112 [ExtremallyDisconnected X] (dense : Dense S) :
    @ExtremallyDisconnected X (SimpleExtension original S) := by
  constructor
  intro W opened
  rw [denseOpenClosure dense opened]
  exact (inf_le_left : SimpleExtension original S ≤ original) _
    (ExtremallyDisconnected.open_closure _ isOpen_interior)
abbrev DenseExtensionPreservesExtremeDisconnection := @problem_6_2_112

end Wilansky.TopologyForAnalysis.Chapter06
