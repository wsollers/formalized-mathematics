import OSearcoid.MetricSpaces.Chapter05.Neighborhoods
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter05

open Set Metric Chapter01 Chapter02 Chapter04

abbrev Ray := Ioi (0 : ℝ)
def rayInterval (a b : ℝ) : Set Ray := {x | a < x.val ∧ x.val < b}
def reciprocalBall (x : Ray) (r : ℝ) : Set Ray := {y | |y.val⁻¹ - x.val⁻¹| < r}

-- The left endpoint can be zero because of Errata OSearcoid-011.
theorem example_5_3_2_usual (x : Ray) {r : ℝ} (positive : 0 < r) :
    ball x r = rayInterval (max 0 (x.val-r)) (x.val+r) ∧
    max 0 (x.val-r) < x.val+r := by
  have posCenter : 0 < x.val := x.property
  refine ⟨?_, max_lt (by linarith) (by linarith)⟩
  ext y
  change y.val ∈ ball x.val r ↔ _
  rw [Real.ball_eq_Ioo]
  simp [rayInterval, max_lt_iff, show 0 < y.val from y.property]
abbrev UsualRayBallHasPossiblyZeroLowerEndpoint := @example_5_3_2_usual

-- `0 < a` is needed because of Errata OSearcoid-011.
theorem example_5_3_2_interval {a b : ℝ} (positive : 0 < a) (order : a < b) :
    let center : Ray := ⟨2*a*b/(a+b), by
      have posB : 0 < b := positive.trans order
      change 0 < 2*a*b/(a+b)
      positivity⟩
    0 < (b-a)/(2*a*b) ∧ rayInterval a b = reciprocalBall center ((b-a)/(2*a*b)) := by
  intro center
  have posB := positive.trans order
  have sumPositive : 0 < a+b := by positivity
  have lower : center.val⁻¹ - (b-a)/(2*a*b) = b⁻¹ := by
    dsimp [center]; field_simp <;> ring
  have upper : center.val⁻¹ + (b-a)/(2*a*b) = a⁻¹ := by
    dsimp [center]; field_simp <;> ring
  refine ⟨div_pos (sub_pos.mpr order) (by positivity), ?_⟩
  ext y
  change a < y.val ∧ y.val < b ↔ y.val⁻¹ ∈ ball center.val⁻¹ ((b-a)/(2*a*b))
  rw [Real.ball_eq_Ioo, lower, upper, mem_Ioo, inv_lt_inv₀ posB y.property,
    inv_lt_inv₀ y.property positive, and_comm]
abbrev PositiveEndpointIntervalHasHarmonicCenter := @example_5_3_2_interval

private theorem inverseBounds (x y : Ray) (r : ℝ) :
    y ∈ reciprocalBall x r ↔ x.val⁻¹-r < y.val⁻¹ ∧ y.val⁻¹ < x.val⁻¹+r := by
  change y.val⁻¹ ∈ ball x.val⁻¹ r ↔ _
  rw [Real.ball_eq_Ioo, mem_Ioo]

private theorem lowerEndpoint (x y : Ray) {r : ℝ} (positive : 0 < r) :
    y.val⁻¹ < x.val⁻¹+r ↔ x.val/(1+r*x.val) < y.val := by
  have posCenter : 0 < x.val := x.property
  rw [inv_lt_comm₀ y.property (by positivity)]
  have formula : (x.val⁻¹+r)⁻¹ = x.val/(1+r*x.val) := by
    rw [show x.val⁻¹+r = (1+r*x.val)/x.val by field_simp, inv_div]
  rw [formula]

theorem example_5_3_2_bounded (x : Ray) {r : ℝ} (positive : 0 < r)
    (small : r*x.val < 1) :
    reciprocalBall x r = rayInterval (x.val/(1+r*x.val)) (x.val/(1-r*x.val)) := by
  have posCenter : 0 < x.val := x.property
  have formula : x.val⁻¹-r = (1-r*x.val)/x.val := by field_simp
  ext y
  rw [rayInterval, mem_setOf_eq, inverseBounds, lowerEndpoint x y positive, formula,
    lt_inv_comm₀ (div_pos (sub_pos.mpr small) posCenter) y.property, inv_div, and_comm]
abbrev ReciprocalBallBeforeThePole := @example_5_3_2_bounded

theorem example_5_3_2_unbounded (x : Ray) {r : ℝ} (positive : 0 < r)
    (large : 1 ≤ r*x.val) :
    reciprocalBall x r = {y | x.val/(1+r*x.val) < y.val} := by
  have posCenter : 0 < x.val := x.property
  have nonpositive : x.val⁻¹-r ≤ 0 := by
    rw [sub_nonpos, ← one_div, div_le_iff₀ posCenter]
    exact large
  ext y
  rw [mem_setOf_eq, inverseBounds, lowerEndpoint x y positive, and_iff_right
    (nonpositive.trans_lt (inv_pos.mpr (show 0 < y.val from y.property)))]
abbrev ReciprocalBallFromPoleOnwardIsARay := @example_5_3_2_unbounded

theorem p095_l07_counterexample :
    let one : Ray := ⟨1, mem_Ioi.mpr zero_lt_one⟩
    (∀ a b : ℝ, 0 < a → ball one 1 ≠ rayInterval a b) ∧
    (∀ x : Ray, ∀ r > 0, ball one 1 ≠ reciprocalBall x r) := by
  intro one
  have arbitrarilySmall (a : ℝ) (positive : 0 < a) : ∃ y ∈ ball one 1, y.val ≤ a := by
    let y : Ray := ⟨min 1 a, lt_min zero_lt_one positive⟩
    refine ⟨y, ?_, min_le_right _ _⟩
    change |min 1 a - (1:ℝ)| < 1
    rw [abs_lt]
    constructor <;> linarith [lt_min zero_lt_one positive, min_le_left (1:ℝ) a]
  constructor
  · intro a b positive same
    obtain ⟨y, inside, small⟩ := arbitrarilySmall a positive
    rw [same] at inside
    exact small.not_gt inside.1
  intro x r positive same
  have posCenter : 0 < x.val := x.property
  obtain ⟨y, inside, small⟩ := arbitrarilySmall (x.val/(1+r*x.val)) (by positivity)
  rw [same, inverseBounds, lowerEndpoint x y positive] at inside
  exact small.not_gt inside.2
abbrev RayBallReachingZeroIsNotAReciprocalBall := p095_l07_counterexample

theorem example_5_3_2_open (x : Ray) {r : ℝ} (positive : 0 < r) :
    IsOpen (reciprocalBall x r) := by
  rcases lt_or_ge (r*x.val) 1 with small | large
  · rw [example_5_3_2_bounded x positive small]
    exact isOpen_Ioo.preimage continuous_subtype_val
  rw [example_5_3_2_unbounded x positive large]
  exact isOpen_Ioi.preimage continuous_subtype_val
abbrev ReciprocalBallsAreOrdinaryRayOpens := @example_5_3_2_open

theorem example_5_3_2_topology :
    TopologicallyEquivalent example_1_1_12.1.toSpace (inferInstance : MetricSpace Ray) := by
  have inverseOpen (x : Ray) (r : ℝ) :
      reciprocalBall x r ∈ MetricTopology example_1_1_12.1.toSpace := by
    exact @Metric.isOpen_ball Ray example_1_1_12.1.toSpace.toPseudoMetricSpace x r
  apply Subset.antisymm
  · intro U opened
    have localCover : ∀ x ∈ U, ∃ r > 0, reciprocalBall x r ⊆ U := by
      exact (@Metric.isOpen_iff Ray example_1_1_12.1.toSpace.toPseudoMetricSpace U).mp opened
    change IsOpen U
    apply isOpen_iff_forall_mem_open.mpr
    intro x inside
    obtain ⟨r, positive, contained⟩ := localCover x inside
    exact ⟨_, contained, example_5_3_2_open x positive, by simp [reciprocalBall, positive]⟩
  intro U opened
  have intervals : ∀ x ∈ U, ∃ V ⊆ U, V ∈ MetricTopology example_1_1_12.1.toSpace ∧ x ∈ V := by
    intro x inside
    obtain ⟨r, positive, contained⟩ := Metric.isOpen_iff.mp (show IsOpen U from opened) x inside
    let t := min r (x.val/2)
    have posCenter : 0 < x.val := x.property
    have posT : 0 < t := lt_min positive (half_pos posCenter)
    have left : 0 < x.val-t := by unfold t; linarith [min_le_right r (x.val/2)]
    have interval : ball x t = rayInterval (x.val-t) (x.val+t) := by
      rw [(example_5_3_2_usual x posT).1, max_eq_right left.le]
    refine ⟨ball x t, (ball_subset_ball (min_le_left _ _)).trans contained, ?_, mem_ball_self posT⟩
    rw [interval, (example_5_3_2_interval left (show x.val-t < x.val+t by linarith)).2]
    exact inverseOpen _ _
  exact (@isOpen_iff_forall_mem_open Ray (underlyingTopology example_1_1_12.1.toSpace) U).mpr
    intervals
abbrev ReciprocalAndUsualRayMetricsAreTopologicallyEquivalent := example_5_3_2_topology

theorem p095_l12 (x : Ray) {r : ℝ} (_positive : 0 < r) :
    ball x r ∈ MetricTopology example_1_1_12.1.toSpace := by
  have same : MetricTopology example_1_1_12.1.toSpace =
      MetricTopology (inferInstance : MetricSpace Ray) := example_5_3_2_topology
  rw [same]
  change IsOpen (ball x r)
  exact isOpen_ball
abbrev OrdinaryRayBallsAreOpenForReciprocalDistance := @p095_l12

theorem example_5_3_2_diameter (x : Ray) {r : ℝ} (positive : 0 < r) (large : 1 ≤ r*x.val) :
    Diameter (reciprocalBall x r) = ⊤ ∧ ∀ a : Ray, ∀ s > 0, reciprocalBall x r ≠ ball a s := by
  have posCenter : 0 < x.val := x.property
  let cutoff := x.val/(1+r*x.val)
  have posCutoff : 0 < cutoff := by unfold cutoff; positivity
  have projection : Subtype.val '' reciprocalBall x r = Ioi cutoff := by
    rw [example_5_3_2_unbounded x positive large]
    exact Subset.antisymm (by rintro _ ⟨y, inside, rfl⟩; exact inside)
      (fun y above => ⟨⟨y, posCutoff.trans above⟩, above, rfl⟩)
  have infinite : Diameter (reciprocalBall x r) = ⊤ := by
    apply top_unique
    rw [← (example_2_1_5_unbounded cutoff 0).1, ← projection]
    refine iSup₂_le ?_
    rintro _ ⟨a, left, rfl⟩
    refine iSup₂_le ?_
    rintro _ ⟨b, right, rfl⟩
    exact dist_le_diameter left right
  refine ⟨infinite, fun a s pos same => ?_⟩
  have finite := theorem_5_1_10_i a pos
  rw [← same, infinite] at finite
  exact (EReal.coe_ne_top _ (top_unique finite))
abbrev LargeReciprocalBallsHaveInfiniteUsualDiameter := @example_5_3_2_diameter

end OSearcoid.MetricSpaces.Chapter05
