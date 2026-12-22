import OSearcoid.MetricSpaces.Chapter04.Universal
import OSearcoid.MetricSpaces.Chapter02.Questions

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter04

open Set Metric Chapter01 Chapter02 Chapter03
open scoped ENNReal
universe u
variable {X : Type u} [MetricSpace X] {F : Set (Set X)}

structure Nest (F : Set (Set X)) : Prop where
  existsMember : F.Nonempty
  inhabited : ∀ A ∈ F, A.Nonempty
  ordered : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A

def Shrinks (F : Set (Set X)) : Prop := (⨅ A ∈ F, ediam A) = 0
def commonLimits (F : Set (Set X)) := ⋂ A ∈ F, closure A
def limitingGap (F : Set (Set X)) (x : X) := ⨆ A ∈ F, PointDistance x A

theorem p083_l22 : Nest shrinkingIntervals ∧ ⋂₀ shrinkingIntervals = ∅ := by
  refine ⟨⟨exercise_2_8_c.1, ?_, ?_⟩, p296_l44.1⟩
  · rintro _ ⟨r, positive, rfl⟩
    exact nonempty_Ioo.mpr (mem_Ioi.mp positive)
  rintro _ ⟨r, _, rfl⟩ _ ⟨s, _, rfl⟩
  exact (le_total r s).imp (fun order _ member => ⟨member.1, member.2.trans_le order⟩)
    (fun order _ member => ⟨member.1, member.2.trans_le order⟩)
abbrev NestedNonemptyOpenIntervalsWithEmptyIntersection := p083_l22

theorem smallMember (shrinking : Shrinks F) {r : ℝ≥0∞} (positive : 0 < r) :
    ∃ A ∈ F, ediam A < r := by
  change (⨅ A ∈ F, ediam A) = 0 at shrinking
  rw [← shrinking] at positive
  simpa only [iInf_lt_iff, exists_prop] using positive

theorem p298_l45 (shrinking : Shrinks F) {z a : X} (inside : z ∈ ⋂₀ F) (apart : a ≠ z) :
    ∃ A ∈ F, ediam A < edist a z ∧ a ∉ A := by
  obtain ⟨A, belongs, small⟩ := smallMember shrinking
    (bot_lt_iff_ne_bot.mpr (mt edist_eq_zero.mp apart) : 0 < edist a z)
  exact ⟨A, belongs, small, fun member =>
    small.not_ge (edist_le_ediam_of_mem member (mem_sInter.mp inside A belongs))⟩
abbrev SmallNestMemberExcludesAnySecondPoint := @p298_l45

theorem exercise_4_14 (_nested : Nest F) (shrinking : Shrinks F) :
    ⋂₀ F = ∅ ∨ ∃ z, ⋂₀ F = {z} := by
  rcases (⋂₀ F).eq_empty_or_nonempty with void | ⟨z, inside⟩
  · exact Or.inl void
  right
  refine ⟨z, Subset.antisymm ?_ (singleton_subset_iff.mpr inside)⟩
  intro a member
  by_contra different
  obtain ⟨A, belongs, _, outside⟩ := p298_l45 shrinking inside different
  exact outside (mem_sInter.mp member A belongs)
abbrev ShrinkingNestIntersectionEmptyOrSingleton := @exercise_4_14

theorem p084_l30 (shrinking : Shrinks F) : (commonLimits F).Subsingleton := by
  intro x left y right
  apply edist_eq_zero.mp
  apply nonpos_iff_eq_zero.mp
  rw [← show (⨅ A ∈ F, ediam A) = 0 from shrinking]
  refine le_iInf₂ fun A belongs => ?_
  rw [← ediam_closure]
  exact edist_le_ediam_of_mem (mem_iInter₂.mp left A belongs) (mem_iInter₂.mp right A belongs)
abbrev CommonClosurePointUniqueAtZeroDiameterInfimum := @p084_l30

theorem gapLower (x : X) {A : Set X} (belongs : A ∈ F) :
    PointDistance x A ≤ limitingGap F x := le_iSup₂_of_le A belongs le_rfl

theorem p084_l09 (missing : commonLimits F = ∅) (x : X) : 0 < limitingGap F x := by
  by_contra! zero
  have common : x ∈ commonLimits F :=
    mem_iInter₂.mpr fun A belongs => mem_closure_iff_infEDist_zero.mpr
      (nonpos_iff_eq_zero.mp ((gapLower x belongs).trans zero))
  rw [missing] at common
  exact common
abbrev EmptyCommonClosureForcesPositiveLimitingGap := @p084_l09

theorem p084_l12 (nested : Nest F) {S : Set X} (member : S ∈ F) (x : X) :
    limitingGap F x ≤ PointDistance x S + ediam S := by
  refine iSup₂_le fun A belongs => ?_
  rcases nested.ordered A belongs S member with subset | contains
  · exact (theorem_2_3_1 x (nested.inhabited A belongs) subset).2
  exact (infEDist_anti contains).trans (le_add_of_nonneg_right bot_le)
abbrev ASingleDiameterControlsTheWholeGapProfile := @p084_l12

theorem p084_l14 (nested : Nest F) (shrinking : Shrinks F) (x : X) :
    limitingGap F x < ∞ := by
  obtain ⟨A, belongs, finite⟩ := smallMember shrinking (show (0 : ℝ≥0∞) < ∞ from ENNReal.zero_lt_top)
  exact (p084_l12 nested belongs x).trans_lt
    (ENNReal.add_lt_top.mpr ⟨((example_2_2_2 x).1 A (nested.inhabited A belongs)).2, finite⟩)
abbrev LimitingGapIsFinite := @p084_l14

theorem p084_l16 (nested : Nest F) (shrinking : Shrinks F) :
    Pointlike (fun x => (limitingGap F x).toReal) := by
  have finite (x : X) := (p084_l14 nested shrinking x).ne
  refine ⟨fun _ => ENNReal.toReal_nonneg, fun x y => ⟨?_, ?_⟩⟩
  · have triangle : limitingGap F x ≤ edist x y + limitingGap F y := by
      refine iSup₂_le fun A belongs => ?_
      exact (theorem_2_3_2_i x y A).trans (add_le_add_right (gapLower y belongs) _)
    have realBound := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨edist_ne_top _ _, finite y⟩)
      triangle
    rw [ENNReal.toReal_add (edist_ne_top _ _) (finite y), edist_dist, ENNReal.toReal_ofReal
      dist_nonneg] at realBound
    exact sub_le_iff_le_add.mpr realBound
  have triangle : edist x y ≤ limitingGap F x + limitingGap F y := by
    apply ENNReal.le_of_forall_pos_le_add
    intro ε positive _
    obtain ⟨A, belongs, small⟩ := smallMember shrinking (ENNReal.coe_pos.mpr positive)
    calc
      edist x y ≤ PointDistance x A + ediam A + PointDistance y A :=
        (theorem_2_3_2_ii x y (nested.inhabited A belongs)).2
      _ ≤ limitingGap F x + ε + limitingGap F y :=
        add_le_add (add_le_add (gapLower x belongs) small.le) (gapLower y belongs)
      _ = _ := add_right_comm _ _ _
  have realBound := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite x, finite y⟩) triangle
  rw [ENNReal.toReal_add (finite x) (finite y), edist_dist, ENNReal.toReal_ofReal
    dist_nonneg] at realBound
  exact realBound
abbrev LimitingGapObeysBothPointlikeInequalities := @p084_l16

theorem p084_l23 (nested : Nest F) {A C : Set X} (member : A ∈ F) (small : C ∈ F) :
    ∃ x ∈ A ∩ C, limitingGap F x ≤ ediam C := by
  have overlap : (A ∩ C).Nonempty := by
    rcases nested.ordered A member C small with subset | contains
    · obtain ⟨x, inside⟩ := nested.inhabited A member
      exact ⟨x, inside, subset inside⟩
    obtain ⟨x, inside⟩ := nested.inhabited C small
    exact ⟨x, contains inside, inside⟩
  obtain ⟨x, inside⟩ := overlap
  have upper := p084_l12 nested small x
  rw [p045_l41 inside.2, zero_add] at upper
  exact ⟨x, inside, upper⟩
abbrev EveryNestMemberMeetsSmallMembersNearNewPoint := @p084_l23

theorem theorem_4_7_1 (nested : Nest F) (shrinking : Shrinks F) (missing : commonLimits F = ∅) :
    ∃ space : MetricSpace (Option X),
      letI := space
      Isometry (some : X → Option X) ∧
      (∀ x : X, edist none (some x) = limitingGap F x) ∧
      (∀ A ∈ F, closure (some '' A) = insert none (some '' closure A)) ∧
      (⋂ A ∈ F, closure (some '' A)) = {none} := by
  obtain ⟨A₀, belongs₀⟩ := nested.existsMember
  obtain ⟨x₀, _⟩ := nested.inhabited A₀ belongs₀
  letI : Nonempty X := ⟨x₀⟩
  have finite (x : X) := (p084_l14 nested shrinking x).ne
  obtain ⟨d, metric, _, height, original⟩ := p050_l33 _
    (p084_l16 nested shrinking) (fun x =>
      (ENNReal.toReal_pos (p084_l09 missing x).ne' (finite x)).ne')
  letI := metric.toSpace
  have copy : Isometry (some : X → Option X) := isometry_iff_dist_eq.mpr original
  have gap (x : X) : edist none (some x) = limitingGap F x := by
    rw [edist_dist]
    change ENNReal.ofReal (d none (some x)) = _
    rw [(height x).1, ENNReal.ofReal_toReal (finite x)]
  have newPoint (A : Set X) (member : A ∈ F) : none ∈ closure (some '' A) := by
    apply mem_closure_iff_infEDist_zero.mpr
    apply nonpos_iff_eq_zero.mp
    rw [← show (⨅ C ∈ F, ediam C) = 0 from shrinking]
    refine le_iInf₂ fun C small => ?_
    obtain ⟨x, inside, bound⟩ := p084_l23 nested member small
    exact (infEDist_le_edist_of_mem (mem_image_of_mem some inside.1)).trans
      ((gap x).le.trans bound)
  have oldPoint (x : X) (A : Set X) : some x ∈ closure (some '' A) ↔ x ∈ closure A := by
    rw [mem_closure_iff_infEDist_zero, infEDist_image copy, mem_closure_iff_infEDist_zero]
  refine ⟨metric.toSpace, copy, gap, ?_, ?_⟩
  · intro A member
    ext point
    cases point with
    | none => simp [newPoint A member]
    | some x => simp [oldPoint]
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_iInter₂.mpr newPoint))
  rintro (_ | x) common
  · rfl
  have originalLimit : x ∈ commonLimits F :=
    mem_iInter₂.mpr fun A member => (oldPoint x A).mp (mem_iInter₂.mp common A member)
  rw [missing] at originalLimit
  exact originalLimit.elim
abbrev CantorOnePointIntersectionExtension := @theorem_4_7_1

theorem p084_l36 (nested : Nest F) (shrinking : Shrinks F) (missing : commonLimits F = ∅) :
    ¬ UniversallyClosed (X := X) := by
  intro complete
  obtain ⟨space, copy, _, formula, _⟩ := theorem_4_7_1 nested shrinking missing
  letI := space
  obtain ⟨A, member⟩ := nested.existsMember
  have limit : none ∈ closure (some '' A) := by rw [formula A member]; exact Or.inl rfl
  have inside : none ∈ range (some : X → Option X) :=
    closure_minimal (image_subset_range _ _) (complete _ _ copy) limit
  obtain ⟨x, impossible⟩ := inside
  cases impossible
abbrev MissingIntersectionDisprovesCompleteness := @p084_l36

end OSearcoid.MetricSpaces.Chapter04
