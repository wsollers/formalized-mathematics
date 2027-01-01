import OSearcoid.MetricSpaces.Chapter04.Topologies
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Order.Interval.Set.Infinite

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter04

open Set Metric Chapter01 Chapter02
open scoped ENNReal

section Products
variable {ι : Type*} [Fintype ι] [indices : Nonempty ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]

def openBoxes (X : ι → Type*) [∀ i, MetricSpace (X i)] : Set (Set (∀ i, X i)) :=
  {B | ∃ U : ∀ i, Set (X i), (∀ i, IsOpen (U i)) ∧ B = univ.pi U}

def definition_4_5_2_topology (X : ι → Type*) [∀ i, MetricSpace (X i)] :
    Set (Set (∀ i, X i)) :=
  {W | ∃ C ⊆ openBoxes X, W = ⋃₀ C}
abbrev ProductTopology := @definition_4_5_2_topology

def definition_4_5_2_metric (space : MetricSpace (∀ i, X i)) :=
  MetricTopology space = definition_4_5_2_topology X
abbrev IsProductMetric := @definition_4_5_2_metric

theorem boxTopology (W : Set (∀ i, X i)) :
    W ∈ definition_4_5_2_topology X ↔ IsOpen W := by
  constructor
  · rintro ⟨C, boxes, rfl⟩
    refine isOpen_sUnion fun B member => ?_
    obtain ⟨U, opened, rfl⟩ := boxes member
    exact isOpen_pi_iff'.mpr fun x inside => ⟨U, fun i => ⟨opened i, inside i trivial⟩, Subset.rfl⟩
  intro opened
  refine ⟨{B | B ∈ openBoxes X ∧ B ⊆ W}, fun _ member => member.1,
    Subset.antisymm ?_ (sUnion_subset fun _ member => member.2)⟩
  intro x member
  obtain ⟨U, localBox, subset⟩ := isOpen_pi_iff'.mp opened x member
  exact mem_sUnion.mpr ⟨univ.pi U, ⟨⟨U, fun i => (localBox i).1, rfl⟩, subset⟩,
    fun i _ => (localBox i).2⟩

theorem p081_l16_counterexample :
    ∃ U : Set ℝ, IsOpen U ∧ ∃ x ∈ U, PointDistance x Uᶜ = ∞ := by
  refine ⟨univ, isOpen_univ, 0, trivial, ?_⟩
  rw [compl_univ, (example_2_2_2 _).2]
abbrev FullFactorHasInfiniteComplementDistance := p081_l16_counterexample

include indices in
-- The common lower bound is a finite positive number because of Errata OSearcoid-007.
theorem p081_l17 {U : ∀ i, Set (X i)} (opened : ∀ i, IsOpen (U i))
    {x : ∀ i, X i} (inside : x ∈ univ.pi U) :
    ∃ t : ℝ, 0 < t ∧ ∀ i, ENNReal.ofReal t ≤ PointDistance (x i) (U i)ᶜ := by
  obtain ⟨r, positive, included⟩ := Metric.isOpen_iff.mp
    ((boxTopology (univ.pi U)).mp ⟨{univ.pi U}, singleton_subset_iff.mpr
      ⟨U, opened, rfl⟩, by simp⟩) x inside
  classical
  refine ⟨r, positive, fun i => le_infEDist.mpr fun y outside => ?_⟩
  rw [edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg]
  by_contra! close
  have near : Function.update x i y ∈ ball x r := by
    rw [mem_ball, dist_pi_lt_iff positive]
    intro j
    by_cases same : j = i
    · subst j; simpa [dist_comm] using close
    simp [Function.update_of_ne same, positive]
  have belongs := included near i trivial
  rw [Function.update_self] at belongs
  exact outside belongs
abbrev FinitePositiveCommonCoordinateClearance := @p081_l17

variable {d : (∀ i, X i) → (∀ i, X i) → ℝ}

include indices in
theorem p081_l29 (conserving : definition_1_6_2 d) {r : ℝ} (positive : 0 < r)
    (x y : ∀ i, X i) (near : ∀ i, dist (y i) (x i) < r / Fintype.card ι) :
    d y x < r := by
  have size : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  apply (conserving.2 y x).2.trans_lt
  calc
    sumDistance y x < ∑ _i : ι, r / (Fintype.card ι : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => near i
    _ = r := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ size.ne']
abbrev CoordinateBallsFitConservingBall := @p081_l29

include indices in
theorem theorem_4_5_1 (conserving : definition_1_6_2 d) :
    definition_4_5_2_metric (X := X) conserving.1.toSpace := by
  have same : MetricTopology conserving.1.toSpace =
      MetricTopology (inferInstance : MetricSpace (∀ i, X i)) := by
    apply Subset.antisymm
    · apply opensTransfer
      intro r positive
      have size : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
      exact ⟨r / Fintype.card ι, div_pos positive size, fun y x near =>
        p081_l29 conserving positive x y ((dist_pi_lt_iff (div_pos positive size)).mp near)⟩
    apply opensTransfer
    exact fun r positive => ⟨r, positive, fun a b near => (conserving.2 a b).1.trans_lt near⟩
  unfold definition_4_5_2_metric
  rw [same]
  exact Set.ext fun W => (boxTopology W).symm
abbrev ConservingMetricGeneratesAllBoxUnions := @theorem_4_5_1

include indices in
theorem p080_l29 {e : (∀ i, X i) → (∀ i, X i) → ℝ}
    (first : definition_1_6_2 d) (second : definition_1_6_2 e) :
    TopologicallyEquivalent first.1.toSpace second.1.toSpace :=
  Eq.trans (theorem_4_5_1 first) (Eq.symm (theorem_4_5_1 second))
abbrev ConservingMetricsAgreeTopologically := @p080_l29

end Products

theorem note_4_5_3_pair :
    ¬ ∃ A B : Set ℝ, ({(0,1), (1,0)} : Set (ℝ × ℝ)) = A ×ˢ B := by
  rintro ⟨A, B, equal⟩
  have first : ((0,1) : ℝ × ℝ) ∈ A ×ˢ B := by rw [← equal]; simp
  have second : ((1,0) : ℝ × ℝ) ∈ A ×ˢ B := by rw [← equal]; simp
  have mixed : ((0,0) : ℝ × ℝ) ∈ A ×ˢ B := ⟨first.1, second.2⟩
  rw [← equal] at mixed
  norm_num at mixed
abbrev TwoCrossedPointsDoNotFormARectangle := note_4_5_3_pair

def unitDisk : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 1}

theorem note_4_5_3_disk :
    IsOpen unitDisk ∧ ¬ ∃ A B : Set ℝ, unitDisk = A ×ˢ B := by
  refine ⟨isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const, ?_⟩
  rintro ⟨A, B, equal⟩
  have first : ((4/5,0) : ℝ × ℝ) ∈ A ×ˢ B := by rw [← equal]; norm_num [unitDisk]
  have second : ((0,4/5) : ℝ × ℝ) ∈ A ×ˢ B := by rw [← equal]; norm_num [unitDisk]
  have mixed : ((4/5,4/5) : ℝ × ℝ) ∈ A ×ˢ B := ⟨first.1, second.2⟩
  rw [← equal] at mixed
  norm_num [unitDisk] at mixed
abbrev OpenUnitDiskNotCartesian := note_4_5_3_disk

theorem exercise_4_4 :
    unitDisk = ⋃₀ {B | ∃ a b c d : ℝ, a < b ∧ c < d ∧
      B = Ioo a b ×ˢ Ioo c d ∧ B ⊆ unitDisk} := by
  refine Subset.antisymm ?_ (sUnion_subset fun _ ⟨_, _, _, _, _, _, _, subset⟩ => subset)
  rintro ⟨x, y⟩ member
  obtain ⟨U, V, left, right, inside, above, included⟩ :=
    isOpen_prod_iff.mp note_4_5_3_disk.1 x y member
  obtain ⟨a, b, horizontal, narrow⟩ := mem_nhds_iff_exists_Ioo_subset.mp (left.mem_nhds inside)
  obtain ⟨c, d, vertical, short⟩ := mem_nhds_iff_exists_Ioo_subset.mp (right.mem_nhds above)
  exact mem_sUnion.mpr ⟨_, ⟨a, b, c, d, horizontal.1.trans horizontal.2,
    vertical.1.trans vertical.2, rfl, fun _ p => included ⟨narrow p.1, short p.2⟩⟩,
    horizontal, vertical⟩
abbrev OpenDiskAsUnionOfInscribedIntervalRectangles := exercise_4_4

theorem p081_l66 (C : Set (Set (ℝ × ℝ))) (rectangles : ∀ R ∈ C, ∃ A B, R = A ×ˢ B)
    (cover : unitDisk = ⋃₀ C) : C.Infinite := by
  let active (x : ℝ) := {R ∈ C | ∃ y : ℝ, (x,y) ∈ R}
  have separate (x y : ℝ) (left : x ∈ Ioo 0 1) (right : y ∈ Ioo 0 1)
      (before : x < y) : active x ≠ active y := by
    intro equal
    let height := √(1 - y^2)
    have square : height^2 = 1 - y^2 := Real.sq_sqrt (by nlinarith [right.1, right.2])
    have inside : (x, height) ∈ unitDisk := by
      change x^2 + height^2 < 1
      nlinarith [left.1]
    rw [cover] at inside
    obtain ⟨R, belongs, point⟩ := mem_sUnion.mp inside
    have activated : R ∈ active y := equal ▸ (show R ∈ active x from ⟨belongs, height, point⟩)
    obtain ⟨h, next⟩ := activated.2
    obtain ⟨A, B, rfl⟩ := rectangles R belongs
    have boundary : (y,height) ∈ unitDisk :=
      cover.symm.subset (mem_sUnion.mpr ⟨_, belongs, next.1, point.2⟩)
    change y^2 + height^2 < 1 at boundary
    linarith
  have injective : InjOn active (Ioo 0 1) := by
    intro x left y right equal
    exact le_antisymm (le_of_not_gt fun later => separate y x right left later equal.symm)
      (le_of_not_gt fun earlier => separate x y left right earlier equal)
  intro finite
  apply (infinite_image_iff injective).mpr (Ioo_infinite zero_lt_one)
  refine finite.powerset.subset ?_
  rintro _ ⟨x, _, rfl⟩
  exact fun _ member => member.1
abbrev NoFiniteRectangleUnionEqualsTheDisk := p081_l66

end OSearcoid.MetricSpaces.Chapter04
