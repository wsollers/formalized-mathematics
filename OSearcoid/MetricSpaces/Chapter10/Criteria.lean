import OSearcoid.MetricSpaces.Chapter06.Completion
import OSearcoid.MetricSpaces.Chapter09.Lipschitz
import OSearcoid.MetricSpaces.Chapter02.Nearest
import Mathlib.Topology.Instances.ENNReal.Lemmas

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter10

open Set Filter Metric Chapter01 Chapter02 Chapter04 Chapter06 Chapter09
open scoped Topology ENNReal
universe u
variable {X : Type u} [MetricSpace X] {profile : X → ℝ}

def definition_10_1_1 (profile : X → ℝ) : Prop :=
  Pointlike profile ∧ IsGLB (range profile) 0 ∧ 0 ∉ range profile
abbrev VirtualPoint := @definition_10_1_1

def p182_l03 (X : Type*) [MetricSpace X] := {profile : X → ℝ | definition_10_1_1 profile}
abbrev VirtualPoints := @p182_l03

theorem p182_l04 (virtual : definition_10_1_1 profile) :
    Pointlike profile ∧ profile ∉ pointFamily X :=
  ⟨virtual.1, fun actual => virtual.2.2 (((theorem_1_2_6 profile).1.mp actual).2)⟩
abbrev VirtualProfilesArePointlikeButNotRealized := @p182_l04

theorem theorem_10_1_2 (virtual : definition_10_1_1 profile) :
    PositiveLipschitzConstant 1 profile := example_9_4_5_pointlike virtual.1
abbrev VirtualPointsHaveUnitLipschitzConstant := @theorem_10_1_2

theorem smallValue (zero : IsGLB (range profile) 0) {ε : ℝ} (positive : 0 < ε) :
    ∃ x, profile x < ε := by
  by_contra! lower
  exact positive.not_ge (zero.2 (by rintro _ ⟨x,rfl⟩; exact lower x))

theorem profileLower (valid : Pointlike profile)
    (small : ∀ ε > 0, ∃ x, profile x < ε) : IsGLB (range profile) 0 := by
  refine ⟨by rintro _ ⟨x,rfl⟩; exact valid.1 x, ?_⟩
  intro bound lower
  by_contra! positive
  obtain ⟨x, near⟩ := small bound positive
  exact near.not_ge (lower (mem_range_self x))

theorem p182_l29 {Y : Type*} [MetricSpace Y] {copy : X → Y} (embedding : Isometry copy)
    {z : Y} (limit : z ∈ closure (range copy)) (missing : z ∉ range copy) :
    definition_10_1_1 (fun x => dist z (copy x)) := by
  have valid := p050_l26 embedding z
  refine ⟨valid, profileLower valid ?_, ?_⟩
  · intro ε positive
    obtain ⟨_, ⟨x, rfl⟩, near⟩ := Metric.mem_closure_iff.mp limit ε positive
    exact ⟨x, near⟩
  rintro ⟨x, zero⟩
  exact missing ⟨x, (dist_eq_zero.mp zero).symm⟩
abbrev ExternalClosurePointDefinesAVirtualPoint := @p182_l29

def shrinkingSequenceTest (X : Type*) [MetricSpace X] : Prop :=
  ∀ sets : ℕ → Set X, (∀ n, (sets n).Nonempty) → (∀ n, IsClosed (sets n)) →
    Antitone sets → Tendsto (fun n => ediam (sets n)) atTop (𝓝 0) → (⋂ n, sets n).Nonempty

theorem completeSequenceTest [CompleteSpace X] : shrinkingSequenceTest X := by
  intro sets inhabited closed decreasing shrinking
  have nest : Nest (range sets) := by
    refine ⟨range_nonempty _, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩; exact inhabited n
    rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩
    exact (le_total n m).imp (@decreasing n m) (@decreasing m n)
  have small : Shrinks (range sets) := by
    refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds shrinking ?_) bot_le
    exact Eventually.of_forall fun n => iInf₂_le _ (mem_range_self n)
  obtain ⟨z, unique⟩ := (theorem_4_7_2 X).mp (universalIffComplete.mpr inferInstance)
    _ nest (by rintro _ ⟨n,rfl⟩; exact closed n) small
  exact ⟨z, mem_iInter.mpr fun n => mem_sInter.mp (unique.symm ▸ mem_singleton z : z ∈ ⋂₀ range sets)
    _ (mem_range_self n)⟩

def lowSets (profile : X → ℝ) (n : ℕ) := profile ⁻¹' Icc 0 (reciprocal n)

theorem p182_l37 (valid : Pointlike profile) (zero : IsGLB (range profile) 0) :
    (∀ n, (lowSets profile n).Nonempty) ∧ (∀ n, IsClosed (lowSets profile n)) ∧
    Antitone (lowSets profile) := by
  refine ⟨fun n => ?_, fun n => ?_, fun m n order => ?_⟩
  · obtain ⟨x, near⟩ := smallValue zero (reciprocalBounds n).1
    exact ⟨x, valid.1 x, near.le⟩
  · have lipschitz : LipschitzWith 1 profile := LipschitzWith.of_dist_le_mul fun x y => by
      simpa using (example_9_4_5_pointlike valid).2 x y
    exact isClosed_Icc.preimage lipschitz.continuous
  exact preimage_mono (Icc_subset_Icc_right
    (one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr order) _)))
abbrev LowProfileBandsAreClosedInhabitedAndNested := @p182_l37

theorem p183_l04 (valid : Pointlike profile) :
    (∀ n, ediam (lowSets profile n) ≤ ENNReal.ofReal (2 * reciprocal n)) ∧
    Tendsto (fun n => ediam (lowSets profile n)) atTop (𝓝 0) := by
  have bound : ∀ n, ediam (lowSets profile n) ≤ ENNReal.ofReal (2 * reciprocal n) := by
    intro n
    refine ediam_le_of_forall_dist_le fun x hx y hy => ?_
    have left : profile x ≤ reciprocal n := hx.2
    have right : profile y ≤ reciprocal n := hy.2
    linarith [(valid.2 x y).2]
  exact ⟨bound, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal (example_6_1_7.const_mul 2))
    (fun _ => bot_le) bound⟩
abbrev ProfileBandDiametersShrinkAtTwiceTheReciprocalScale := @p183_l04

theorem p183_l06 (test : shrinkingSequenceTest X) (valid : Pointlike profile)
    (zero : IsGLB (range profile) 0) : 0 ∈ range profile := by
  obtain ⟨inhabited, closed, decreasing⟩ := p182_l37 valid zero
  obtain ⟨x, inside⟩ := test _ inhabited closed decreasing (p183_l04 valid).2
  exact ⟨x, le_antisymm (ge_of_tendsto' example_6_1_7 fun n =>
    (show profile x ∈ Icc 0 (reciprocal n) from mem_iInter.mp inside n).2) (valid.1 x)⟩
abbrev NestedSequenceCriterionRealizesEveryZeroInfimum := @p183_l06

theorem theorem_10_2_1_i (X : Type u) [MetricSpace X] :
    CompleteSpace X ↔ p182_l03 X = ∅ := by
  constructor
  · intro complete
    exact eq_empty_iff_forall_notMem.mpr fun _ virtual =>
      virtual.2.2 (p183_l06 completeSequenceTest virtual.1 virtual.2.1)
  intro none
  apply universalIffComplete.mp
  intro Y metric copy embedding
  apply isClosed_of_closure_subset
  intro z limit
  by_contra outside
  exact (eq_empty_iff_forall_notMem.mp none) _ (p182_l29 embedding limit outside)
abbrev CompletenessExactlyAbsenceOfVirtualPoints := @theorem_10_2_1_i

theorem theorem_10_2_1_ii (X : Type u) [MetricSpace X] :
    CompleteSpace X ↔ UniversallyClosed (X := X) := universalIffComplete.symm
abbrev CompletenessExactlyUniversalClosedness := @theorem_10_2_1_ii

theorem theorem_10_2_1_iii (X : Type u) [MetricSpace X] :
    CompleteSpace X ↔ ∀ sequence : ℕ → X, CauchySeq sequence →
      ∃ limit, Tendsto sequence atTop (𝓝 limit) :=
  (theorem_10_2_1_ii X).trans (theorem_6_11_3 X)
abbrev CompletenessExactlyCauchyConvergence := @theorem_10_2_1_iii

theorem theorem_10_2_1_iv (X : Type u) [MetricSpace X] :
    CompleteSpace X ↔ ∀ family : Set (Set X), Nest family → (∀ A ∈ family, IsClosed A) →
      Shrinks family → ∃ z, ⋂₀ family = {z} :=
  (theorem_10_2_1_ii X).trans (theorem_4_7_2 X)
abbrev CompletenessExactlyUniqueIntersectionOfShrinkingClosedNests := @theorem_10_2_1_iv

theorem theorem_10_2_1_v (X : Type u) [MetricSpace X] :
    CompleteSpace X ↔ shrinkingSequenceTest X := by
  refine ⟨fun _ => completeSequenceTest, fun test => (theorem_10_2_1_i X).mpr ?_⟩
  exact eq_empty_iff_forall_notMem.mpr fun _ virtual =>
    virtual.2.2 (p183_l06 test virtual.1 virtual.2.1)
abbrev CompletenessExactlyIntersectionOfShrinkingClosedSequences := @theorem_10_2_1_v

end OSearcoid.MetricSpaces.Chapter10
