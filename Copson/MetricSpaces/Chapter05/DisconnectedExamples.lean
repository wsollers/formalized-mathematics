import Copson.MetricSpaces.Chapter05.Components
import Copson.MetricSpaces.Chapter02.RealLines
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.RatLemmas

open Set Metric
namespace Copson.MetricSpaces.Chapter05

theorem p072_l32 (center : EuclideanSpace ℝ (Fin 2)) {radius : ℝ} (positive : 0 < radius) :
    IsConnected (ball center radius) :=
  ⟨⟨center, mem_ball_self positive⟩, (convex_ball center radius).isPreconnected⟩
abbrev PlaneDiscsConnected := p072_l32

theorem p072_l35 (x y : ℚ) : dist x y = |(x : ℝ) - y| := Rat.dist_eq x y
abbrev RationalDistance := p072_l35

theorem p072_l36 : ball (1 : ℚ) 1 = Ioo 0 2 := by
  ext x
  rw [mem_ball, p072_l35, Rat.cast_one, abs_lt, mem_Ioo]
  constructor
  · rintro ⟨left, right⟩
    exact ⟨by exact_mod_cast (show 0 < (x : ℝ) by linarith),
      by exact_mod_cast (show (x : ℝ) < 2 by linarith)⟩
  · rintro ⟨left, right⟩
    have lower : 0 < (x : ℝ) := by exact_mod_cast left
    have upper : (x : ℝ) < 2 := by exact_mod_cast right
    constructor <;> linarith
abbrev RationalUnitBallAtOne := p072_l36

theorem p073_l02 {cut : ℝ} (irrational : Irrational cut) (positive : 0 < cut)
    (bounded : cut < 2) :
    Separated {q : ℚ | (q : ℝ) < cut} {q : ℚ | cut < (q : ℝ)} ∧
    ball (1 : ℚ) 1 ⊆ {q : ℚ | (q : ℝ) < cut} ∪ {q : ℚ | cut < (q : ℝ)} ∧
    (ball (1 : ℚ) 1 ∩ {q : ℚ | (q : ℝ) < cut}).Nonempty ∧
    (ball (1 : ℚ) 1 ∩ {q : ℚ | cut < (q : ℝ)}).Nonempty := by
  rw [p072_l36]
  obtain ⟨a, lower, left⟩ := exists_rat_btwn positive
  obtain ⟨b, right, upper⟩ := exists_rat_btwn bounded
  have continuous : Continuous (fun q : ℚ => (q : ℝ)) := Rat.continuous_coe_real
  refine ⟨(p068_l30 (isOpen_lt continuous continuous_const)
    (isOpen_lt continuous_const continuous)).mpr (disjoint_left.mpr fun q below above =>
      lt_asymm (show (q : ℝ) < cut from below) (show cut < (q : ℝ) from above)),
    fun q _ => lt_or_gt_of_ne (irrational.ne_rat q).symm,
    ⟨a, ⟨?_, ?_⟩, left⟩, ⟨b, ⟨?_, ?_⟩, right⟩⟩
  · exact_mod_cast lower
  · exact_mod_cast left.trans bounded
  · exact_mod_cast positive.trans right
  · exact_mod_cast upper
abbrev IrrationalCutsSplitRationalBall := @p073_l02

theorem p073_l03 :
    let low := ball (1 : ℚ) 1 ∩ {q : ℚ | 0 < q ^ 2 ∧ q ^ 2 < 2}
    let high := ball (1 : ℚ) 1 ∩ {q : ℚ | 2 < q ^ 2 ∧ q ^ 2 < 4}
    low.Nonempty ∧ high.Nonempty ∧ ball (1 : ℚ) 1 = low ∪ high ∧ Separated low high := by
  dsimp only
  rw [p072_l36]
  have continuous : Continuous (fun q : ℚ => q ^ 2) := continuous_id.pow 2
  refine ⟨⟨1, by norm_num, by norm_num⟩, ⟨3 / 2, by norm_num, by norm_num⟩,
    Subset.antisymm ?_ (union_subset inter_subset_left inter_subset_left),
    p068_l23 (fun _ member => member.2.2) (fun _ member => member.2.1)
      ((p068_l30 (isOpen_lt continuous (continuous_const (y := (2 : ℚ))))
        (isOpen_lt (continuous_const (y := (2 : ℚ))) continuous)).mpr
          (disjoint_left.mpr fun q below above =>
            lt_asymm (show q ^ 2 < 2 from below) (show 2 < q ^ 2 from above)))⟩
  rintro q ⟨positive, bounded⟩
  have notEqual : q ^ 2 ≠ 2 := by
    intro equal
    have castSquare : (q : ℝ) ^ 2 = 2 := by exact_mod_cast equal
    have nonnegative : 0 ≤ (q : ℝ) := by exact_mod_cast positive.le
    exact irrational_sqrt_two.ne_rat q (by rw [← castSquare, Real.sqrt_sq nonnegative])
  rcases lt_or_gt_of_ne notEqual with below | above
  · exact Or.inl ⟨⟨positive, bounded⟩, pow_pos positive _, below⟩
  · exact Or.inr ⟨⟨positive, bounded⟩, above, by nlinarith⟩
abbrev RationalBallSquarePartition := p073_l03

theorem p073_l04 : ¬ IsPreconnected (ball (1 : ℚ) 1) := by
  obtain ⟨left, right, cover, apart⟩ := p073_l03
  exact (p069_l21 _).mpr ⟨_, _, left, right, cover, apart⟩
abbrev DisconnectedRationalBall := p073_l04

abbrev p073_l06 {X : Type*} [MetricSpace X] (A : Set X) := IsTotallyDisconnected A
abbrev TotallyDisconnected := @p073_l06

theorem p073_l07 {X : Type*} [MetricSpace X] (A : Set X) :
    IsTotallyDisconnected A ↔ ∀ a b : A, LinkedIn A a b → a = b := by
  constructor
  · rintro totally a b ⟨D, within, left, right, connected⟩
    exact Subtype.ext (totally D within connected left right)
  · intro unique D within connected a left b right
    exact congrArg Subtype.val (unique ⟨a, within left⟩ ⟨b, within right⟩
      ⟨D, within, left, right, connected⟩)
abbrev TotalDisconnectionByLinks := @p073_l07

theorem p073_l08 : TotallyDisconnectedSpace ℚ := inferInstance
abbrev RationalsTotallyDisconnected := p073_l08

theorem p073_l09 : IsTotallyDisconnected {x : ℝ | Irrational x} := by
  intro D within connected
  have noIncrease : ∀ a ∈ D, ∀ b ∈ D, ¬ a < b := by
    intro a left b right strict
    obtain ⟨q, above, below⟩ := exists_rat_btwn strict
    exact q.not_irrational (within (connected.Icc_subset left right ⟨above.le, below.le⟩))
  exact fun a left b right => le_antisymm (le_of_not_gt (noIncrease _ right _ left))
    (le_of_not_gt (noIncrease _ left _ right))
abbrev IrrationalsTotallyDisconnected := p073_l09

theorem p073_l10 (X : Type*) :
    letI := Chapter02.metricOfLaws (Chapter02.p028_l26 X)
    TotallyDisconnectedSpace X := by
  classical
  letI := Chapter02.metricOfLaws (Chapter02.p028_l26 X)
  haveI : DiscreteTopology X := by
    apply discreteTopology_iff_isOpen_singleton.mpr
    intro x
    have singleton : ball x 1 = {x} := by
      ext y
      change Chapter02.DiscreteDistance y x < 1 ↔ y = x
      by_cases same : y = x <;> simp [Chapter02.DiscreteDistance, Chapter02.p028_l25, same]
    rw [← singleton]
    exact isOpen_ball
  infer_instance
abbrev DiscreteMetricTotallyDisconnected := p073_l10

end Copson.MetricSpaces.Chapter05
