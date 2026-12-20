import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter01
open Set
open scoped Topology

def rightAngle (corner : ℝ) : Set (ℝ × ℝ) :=
  {p | (p.1 = corner ∧ p.2 ∈ Icc corner (corner + 1)) ∨
    (p.2 = corner ∧ p.1 ∈ Icc corner (corner + 1))}

theorem problem_1_2_207_angles : Uncountable ℝ ∧
    Pairwise (fun x y : ℝ => Disjoint (rightAngle x) (rightAngle y)) := by
  have level {corner : ℝ} {point : ℝ × ℝ} (belongs : point ∈ rightAngle corner) :
      min point.1 point.2 = corner := by
    rcases belongs with ⟨vertical, above⟩ | ⟨horizontal, after⟩
    · rw [vertical, min_eq_left above.1]
    · rw [horizontal, min_eq_right after.1]
  exact ⟨inferInstance, fun _ _ distinct => disjoint_left.mpr fun _ first second =>
    distinct ((level first).symm.trans (level second))⟩
abbrev UncountablyManyDisjointAngles := problem_1_2_207_angles

-- Swap axes for a vertical bar; flip the transverse coordinate for an upward stem.
def inFrame (frame : Bool × Bool) (x y : ℝ) : ℝ × ℝ :=
  let height := if frame.2 then -y else y
  if frame.1 then (height, x) else (x, height)

def ContainsT (figure : Set (ℝ × ℝ)) : Prop :=
  ∃ (frame : Bool × Bool) (a b : ℝ) (bar stemX stemY : ℝ → ℝ),
    Continuous bar ∧ Continuous stemX ∧ Continuous stemY ∧
    stemX 0 ∈ Ioo a b ∧ stemY 0 = bar (stemX 0) ∧
    (∀ x ∈ Icc a b, inFrame frame x (bar x) ∈ figure) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, inFrame frame (stemX t) (stemY t) ∈ figure) ∧
    ∀ t ∈ Ioc (0 : ℝ) 1, stemY t < bar (stemX t)

private structure Tag where
  frame : Bool × Bool
  left : ℚ
  right : ℚ
  tipLeft : ℚ
  tipRight : ℚ
  level : ℚ

private instance : Countable Tag := by
  let encode := fun tag : Tag =>
    (tag.frame, tag.left, tag.right, tag.tipLeft, tag.tipRight, tag.level)
  have unique : Function.Injective encode := by
    rintro ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ same
    simp only [encode, Prod.mk.injEq] at same
    rcases same with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl
  exact unique.countable

private structure Tagged (figure : Set (ℝ × ℝ)) (tag : Tag) where
  bar : ℝ → ℝ
  stemX : ℝ → ℝ
  stemY : ℝ → ℝ
  finish : ℝ
  duration : 0 ≤ finish
  barContinuous : Continuous bar
  xContinuous : Continuous stemX
  yContinuous : Continuous stemY
  attached : stemY 0 = bar (stemX 0)
  across : ∀ x ∈ Icc (tag.left : ℝ) tag.right, inFrame tag.frame x (bar x) ∈ figure
  stem : ∀ t ∈ Icc 0 finish, inFrame tag.frame (stemX t) (stemY t) ∈ figure
  within : ∀ t ∈ Icc 0 finish, stemX t ∈ Icc (tag.left : ℝ) tag.right
  tip : stemX finish ∈ Ioo (tag.tipLeft : ℝ) tag.tipRight
  below : stemY finish < tag.level
  above : ∀ x ∈ Ioo (tag.tipLeft : ℝ) tag.tipRight, (tag.level : ℝ) < bar x

private theorem tagExists {figure : Set (ℝ × ℝ)} (contains : ContainsT figure) :
    ∃ tag, Nonempty (Tagged figure tag) := by
  obtain ⟨frame, a, b, bar, stemX, stemY, barCont, xCont, yCont, inside, attached,
    across, along, drops⟩ := contains
  obtain ⟨left, after, beforeJoint⟩ := exists_rat_btwn inside.1
  obtain ⟨right, afterJoint, before⟩ := exists_rat_btwn inside.2
  have near : stemX ⁻¹' Ioo (left : ℝ) (right : ℝ) ∈ 𝓝 (0 : ℝ) :=
    (isOpen_Ioo.preimage xCont).mem_nhds ⟨beforeJoint, afterJoint⟩
  obtain ⟨start, stop, around, stays⟩ := mem_nhds_iff_exists_Ioo_subset.mp near
  obtain ⟨finish, positive, short⟩ :=
    exists_between (lt_min around.2 (zero_lt_one : (0 : ℝ) < 1))
  have brief := (lt_min_iff.mp short).2.le
  obtain ⟨level, below, lifts⟩ := exists_rat_btwn (drops finish ⟨positive, brief⟩)
  have high : bar ⁻¹' Ioi (level : ℝ) ∈ 𝓝 (stemX finish) :=
    (isOpen_Ioi.preimage barCont).mem_nhds lifts
  obtain ⟨lo, hi, enclosing, highEnough⟩ := mem_nhds_iff_exists_Ioo_subset.mp high
  obtain ⟨tipLeft, outerLeft, innerLeft⟩ := exists_rat_btwn enclosing.1
  obtain ⟨tipRight, innerRight, outerRight⟩ := exists_rat_btwn enclosing.2
  refine ⟨⟨frame, left, right, tipLeft, tipRight, level⟩,
    ⟨⟨bar, stemX, stemY, finish, positive.le, barCont, xCont, yCont, attached, ?_, ?_, ?_,
      ⟨innerLeft, innerRight⟩, below, ?_⟩⟩⟩
  · exact fun x belongs => across x (Icc_subset_Icc after.le before.le belongs)
  · exact fun t belongs => along t ⟨belongs.1, belongs.2.trans brief⟩
  · intro t belongs
    exact Ioo_subset_Icc_self (stays (Icc_subset_Ioo around.1 (lt_min_iff.mp short).1 belongs))
  · exact fun x belongs => highEnough
      ⟨outerLeft.trans belongs.1, belongs.2.trans outerRight⟩

private theorem jointBelow {first second : Set (ℝ × ℝ)} {tag : Tag}
    (one : Tagged first tag) (other : Tagged second tag) (apart : Disjoint first second) :
    one.bar (one.stemX 0) < other.bar (one.stemX 0) := by
  by_contra! reversed
  rw [← one.attached] at reversed
  have below := one.below.trans (other.above _ one.tip)
  obtain ⟨time, inside, equal⟩ := isPreconnected_Icc.intermediate_value₂
    (left_mem_Icc.mpr one.duration) (right_mem_Icc.mpr one.duration)
    (other.barContinuous.comp one.xContinuous).continuousOn one.yContinuous.continuousOn
    reversed below.le
  have hit := other.across _ (one.within time inside)
  change other.bar (one.stemX time) = one.stemY time at equal
  rw [equal] at hit
  exact disjoint_left.mp apart (one.stem time inside) hit

private theorem sharedTag {first second : Set (ℝ × ℝ)} {tag : Tag}
    (one : Tagged first tag) (other : Tagged second tag) : ¬Disjoint first second := by
  intro apart
  obtain ⟨x, inside, equal⟩ := isPreconnected_Icc.intermediate_value₂
    (one.within 0 (left_mem_Icc.mpr one.duration))
    (other.within 0 (left_mem_Icc.mpr other.duration))
    one.barContinuous.continuousOn other.barContinuous.continuousOn
    (jointBelow one other apart).le (jointBelow other one apart.symm).le
  have hit := one.across x inside
  rw [equal] at hit
  exact disjoint_left.mp apart hit (other.across x inside)

theorem problem_1_2_207_tees {Index : Type*} (figures : Index → Set (ℝ × ℝ))
    (shape : ∀ i, ContainsT (figures i))
    (apart : Pairwise fun i j => Disjoint (figures i) (figures j)) : Countable Index := by
  choose tag tagged using fun i => tagExists (shape i)
  have unique : Function.Injective tag := by
    intro i j same
    by_contra different
    obtain ⟨first⟩ := tagged i
    obtain ⟨second⟩ := tagged j
    rw [same] at first
    exact sharedTag first second (apart different)
  exact unique.countable
abbrev DisjointTeesAreCountable := @problem_1_2_207_tees

def straightTee (n : ℕ) : Set (ℝ × ℝ) :=
  {point | (point.1 ∈ Icc (3 * (n : ℝ) - 1) (3 * (n : ℝ) + 1) ∧ point.2 = 0) ∨
    (point.1 = 3 * (n : ℝ) ∧ point.2 ∈ Icc (-1 : ℝ) 0)}

theorem problem_1_2_207_sharp : (∀ n, ContainsT (straightTee n)) ∧
    Pairwise (fun i j => Disjoint (straightTee i) (straightTee j)) := by
  constructor
  · intro n
    let center := 3 * (n : ℝ)
    refine ⟨(false, false), center - 1, center + 1, fun _ => 0, fun _ => center,
      fun t => -t, continuous_const, continuous_const, continuous_id.neg,
      ⟨by linarith, by linarith⟩, neg_zero, ?_, ?_, ?_⟩
    · exact fun _ belongs => Or.inl ⟨belongs, rfl⟩
    · exact fun _ belongs => Or.inr ⟨rfl, neg_le_neg belongs.2, neg_nonpos.mpr belongs.1⟩
    · exact fun _ belongs => neg_neg_of_pos belongs.1
  · have width {point : ℝ × ℝ} {n : ℕ} (belongs : point ∈ straightTee n) :
        point.1 ∈ Icc (3 * (n : ℝ) - 1) (3 * (n : ℝ) + 1) := by
      rcases belongs with ⟨inside, _⟩ | ⟨onStem, _⟩
      · exact inside
      · rw [onStem]
        exact ⟨by linarith, by linarith⟩
    have orderedApart {i j : ℕ} (before : i < j) : Disjoint (straightTee i) (straightTee j) := by
      have step : (i : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt before
      apply disjoint_left.mpr
      intro point first second
      linarith [(width first).2, (width second).1]
    intro i j different
    rcases lt_or_gt_of_ne different with before | after
    · exact orderedApart before
    · exact (orderedApart after).symm
abbrev CountablyManyDisjointTees := problem_1_2_207_sharp

end Wilansky.TopologyForAnalysis.Chapter01
