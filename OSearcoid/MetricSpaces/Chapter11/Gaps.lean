import OSearcoid.MetricSpaces.Chapter11.Components
import OSearcoid.MetricSpaces.Chapter03.Midpoints
import Mathlib.Logic.Denumerable

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter11

open Set Chapter03

variable {S : Set ℝ} {a b x : ℝ}

def Gap (S : Set ℝ) (a b : ℝ) :=
  a ∈ S ∧ b ∈ S ∧ a < b ∧ ∀ x ∈ Ioo a b, x ∉ S

theorem gapComponent (bounded : S ⊆ Icc 0 1) (gap : Gap S a b) (between : x ∈ Ioo a b) :
    connectedComponentIn (Icc 0 1 \ S) x = Ioo a b := by
  have inside : Ioo a b ⊆ Icc 0 1 \ S := fun y hy =>
    ⟨⟨(bounded gap.1).1.trans hy.1.le, hy.2.le.trans (bounded gap.2.1).2⟩, gap.2.2.2 y hy⟩
  refine Subset.antisymm ?_ (isPreconnected_Ioo.subset_connectedComponentIn between inside)
  intro y member
  have center := mem_connectedComponentIn (inside between)
  have interval := (isPreconnected_connectedComponentIn (F := Icc 0 1 \ S) (x := x)).ordConnected
  constructor
  · by_contra! left
    exact (connectedComponentIn_subset _ _ (interval.out member center
      (show a ∈ Icc y x from ⟨left, between.1.le⟩))).2 gap.1
  by_contra! right
  exact (connectedComponentIn_subset _ _ (interval.out center member
    (show b ∈ Icc x y from ⟨between.2.le, right⟩))).2 gap.2.1

theorem exercise_11_5 (proper : S ⊂ Icc 0 1) (closed : IsClosed S)
    (zero : 0 ∈ S) (one : 1 ∈ S) (point : x ∈ Icc 0 1 \ S) :
    ∃ a b, Gap S a b ∧ connectedComponentIn (Icc 0 1 \ S) x = Ioo a b := by
  have compact := isCompact_Icc.of_isClosed_subset closed proper.1
  obtain ⟨a, left⟩ := (compact.inter_right isClosed_Iic).exists_isGreatest ⟨0, zero, point.1.1⟩
  obtain ⟨b, right⟩ := (compact.inter_right isClosed_Ici).exists_isLeast ⟨1, one, point.1.2⟩
  have below : a < x := lt_of_le_of_ne left.1.2 fun same => point.2 (same ▸ left.1.1)
  have above : x < b := lt_of_le_of_ne right.1.2 fun same => point.2 (same.symm ▸ right.1.1)
  have gap : Gap S a b := by
    refine ⟨left.1.1, right.1.1, below.trans above, fun y between member => ?_⟩
    rcases le_total y x with low | high
    · exact between.1.not_ge (left.2 ⟨member, low⟩)
    exact between.2.not_ge (right.2 ⟨member, high⟩)
  exact ⟨a, b, gap, gapComponent proper.1 gap ⟨below, above⟩⟩
abbrev ComponentsBetweenClosedObstaclesAreOpenIntervalsWithBlockedEnds := @exercise_11_5

theorem p305_l67 (proper : S ⊂ Icc 0 1) (closed : IsClosed S)
    (zero : 0 ∈ S) (one : 1 ∈ S) (point : x ∈ Icc 0 1 \ S) :
    let C := connectedComponentIn (Icc 0 1 \ S) x
    sInf C ∈ S ∧ sSup C ∈ S ∧ sInf C ∉ C ∧ sSup C ∉ C ∧ Ioo (sInf C) (sSup C) ⊆ C := by
  obtain ⟨a, b, gap, equal⟩ := exercise_11_5 proper closed zero one point
  dsimp only
  rw [equal, csInf_Ioo gap.2.2.1, csSup_Ioo gap.2.2.1]
  exact ⟨gap.1, gap.2.1, fun hit => lt_irrefl _ hit.1, fun hit => lt_irrefl _ hit.2, Subset.rfl⟩
abbrev ComponentExtremaBelongToTheObstacleNotTheComponent := @p305_l67

theorem p305_l69 (closed : IsClosed S) {x : ℝ} (outside : x ∉ S) :
    0 < Metric.infEDist x S ∧ ∃ r : ℝ, 0 < r ∧ Disjoint (Ioo (x-r) (x+r)) S := by
  obtain ⟨r, positive, inside⟩ := Metric.isOpen_iff.mp closed.isOpen_compl x outside
  refine ⟨pos_iff_ne_zero.mpr (mt (Metric.mem_iff_infEDist_zero_of_closed closed).mpr outside),
    r, positive, disjoint_left.mpr fun y between => inside ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [between.1, between.2]
abbrev ClosedObstacleLeavesPositiveClearanceOnBothSides := @p305_l69

inductive DeletedThird : ℝ → ℝ → Prop where
  | middle : DeletedThird (1/3) (2/3)
  | branch {a b : ℝ} (d : ℕ) (digit : d = 0 ∨ d = 2) (previous : DeletedThird a b) :
      DeletedThird ((d+a)/3) ((d+b)/3)

theorem deletedGap (removed : DeletedThird a b) : Gap cantorSet a b := by
  induction removed with
  | middle =>
    refine ⟨by simpa using branchMember oneInCantor (d := 0) (.inl rfl),
      by simpa using branchMember zero_mem_cantorSet (d := 2) (.inr rfl),
      by norm_num, fun y between member => ?_⟩
    exact (splitGap member).elim between.1.not_ge between.2.not_ge
  | @branch a b d digit _ smaller =>
    refine ⟨branchMember smaller.1 digit, branchMember smaller.2.1 digit,
      by linarith [smaller.2.2.1], fun y between member => ?_⟩
    have within : 3*y-d ∈ Ioo a b := by constructor <;> linarith [between.1, between.2]
    apply smaller.2.2.2 _ within
    apply removeBranch digit
    · exact ⟨(cantorSet_subset_unitInterval smaller.1).1.trans within.1.le,
        within.2.le.trans (cantorSet_subset_unitInterval smaller.2.1).2⟩
    rwa [show ((d:ℝ) + (3*y-d))/3 = y by ring]

private theorem deletedAtStage (n : ℕ) (bounds : x ∈ Icc (0 : ℝ) 1)
    (missing : x ∉ preCantorSet n) : ∃ a b, DeletedThird a b ∧ x ∈ Ioo a b := by
  induction n generalizing x with
  | zero => exact (missing bounds).elim
  | succ n previous =>
    rw [preCantorSet_succ] at missing
    rcases le_or_gt x (1/3) with low | above
    · obtain ⟨a, b, third, near⟩ := previous (x := 3*x)
        ⟨by linarith [bounds.1], by linarith⟩ (fun hit => missing (.inl ⟨_, hit, by ring⟩))
      refine ⟨_, _, .branch 0 (.inl rfl) third, ?_⟩
      constructor <;> norm_num <;> linarith [near.1, near.2]
    rcases lt_or_ge x (2/3) with middle | high
    · exact ⟨_, _, .middle, above, middle⟩
    obtain ⟨a, b, third, near⟩ := previous (x := 3*x-2)
      ⟨by linarith, by linarith [bounds.2]⟩ (fun hit => missing (.inr ⟨_, hit, by ring⟩))
    refine ⟨_, _, .branch 2 (.inr rfl) third, ?_⟩
    constructor <;> norm_num <;> linarith [near.1, near.2]

theorem p217_l31 (point : x ∈ Icc 0 1 \ cantorSet) :
    ∃ a b, DeletedThird a b ∧ connectedComponentIn (Icc 0 1 \ cantorSet) x = Ioo a b := by
  obtain ⟨n, omitted, _⟩ := (p058_l74 point.2).1
  obtain ⟨a, b, third, between⟩ := deletedAtStage n point.1 omitted
  exact ⟨a, b, third, gapComponent cantorSet_subset_unitInterval (deletedGap third) between⟩
abbrev EveryCantorComplementComponentIsADeletedMiddleThird := @p217_l31

theorem p217_l32 (removed : DeletedThird a b) :
    a ∈ cantorSet ∧ b ∈ cantorSet ∧
    ∃ x ∈ Ioo a b, connectedComponentIn (Icc 0 1 \ cantorSet) x = Ioo a b := by
  have gap := deletedGap removed
  obtain ⟨x, between⟩ := exists_between gap.2.2.1
  exact ⟨gap.1, gap.2.1, x, between, gapComponent cantorSet_subset_unitInterval gap between⟩
abbrev EachDeletedThirdIsAComponentWithCantorEndpoints := @p217_l32

abbrev Deletion := {p : ℝ × ℝ // DeletedThird p.1 p.2}

theorem p217_l33 : Countable Deletion := by
  let intervals (p : Deletion) := Ioo p.val.1 p.val.2
  have disjoint : Pairwise (fun p q => Disjoint (intervals p) (intervals q)) := by
    intro p q different
    apply disjoint_left.mpr
    intro y first second
    have equal := (gapComponent cantorSet_subset_unitInterval (deletedGap p.property) first).symm.trans
      (gapComponent cantorSet_subset_unitInterval (deletedGap q.property) second)
    apply different
    apply Subtype.ext
    apply Prod.ext
    · simpa only [csInf_Ioo (deletedGap p.property).2.2.1, csInf_Ioo (deletedGap q.property).2.2.1]
        using congrArg sInf equal
    simpa only [csSup_Ioo (deletedGap p.property).2.2.1, csSup_Ioo (deletedGap q.property).2.2.1]
      using congrArg sSup equal
  exact Pairwise.countable_of_isOpen_disjoint (s := intervals) disjoint
    (fun _ => isOpen_Ioo) fun p => nonempty_Ioo.mpr (deletedGap p.property).2.2.1
abbrev DeletedMiddleThirdsFormACountableFamily := p217_l33

private def successiveLeftGaps : ℕ → Deletion
  | 0 => ⟨(1/3, 2/3), DeletedThird.middle⟩
  | n + 1 =>
    let gap := successiveLeftGaps n
    ⟨(((0 : ℕ) + gap.val.1)/3, ((0 : ℕ) + gap.val.2)/3),
      DeletedThird.branch 0 (.inl rfl) gap.property⟩

theorem p217_l33_enumeration : Nonempty (ℕ ≃ Deletion) := by
  have positive (n : ℕ) : 0 < (successiveLeftGaps n).val.1 := by
    induction n with
    | zero => change (0 : ℝ) < 1/3; norm_num
    | succ n previous =>
      change 0 < ((0 : ℕ) + (successiveLeftGaps n).val.1)/3
      push_cast
      linarith
  have decreasing : StrictAnti (fun n => (successiveLeftGaps n).val.1) := by
    apply strictAnti_nat_of_succ_lt
    intro n
    change ((0 : ℕ) + (successiveLeftGaps n).val.1)/3 < (successiveLeftGaps n).val.1
    push_cast
    linarith [positive n]
  letI : Infinite Deletion := Infinite.of_injective successiveLeftGaps
    (fun _ _ same => decreasing.injective (congrArg (fun gap : Deletion => gap.val.1) same))
  letI := p217_l33
  infer_instance
abbrev EnumerateTheDeletedThirdsWithoutRepetition := p217_l33_enumeration

end OSearcoid.MetricSpaces.Chapter11
