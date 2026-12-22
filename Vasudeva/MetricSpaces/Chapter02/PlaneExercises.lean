import Vasudeva.MetricSpaces.Chapter02.Subspaces
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.MetricSpace.Bounded

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter02
open Set Metric Filter
open scoped Topology Real

def sineGraph := {z : ℂ | z.re ∈ Ioc 0 1 ∧ z.im = Real.sin (1 / z.re)}
def verticalLimit := {z : ℂ | z.re = 0 ∧ z.im ∈ Icc (-1) 1}

theorem p107_l07 (z : ℂ) (member : z ∈ verticalLimit) : z ∈ closure sineGraph := by
  rw [Metric.mem_closure_iff]
  intro ε positive
  obtain ⟨n, large⟩ := exists_nat_gt ((max 1 (1/ε) - Real.arcsin z.im) / (2 * π))
  let t := Real.arcsin z.im + (n : ℝ) * (2 * π)
  have lower : max 1 (1/ε) < t := by
    unfold t; linarith [(div_lt_iff₀ (by positivity : 0 < 2 * π)).mp large]
  have one := (le_max_left _ _).trans_lt lower
  have pos : 0 < t := zero_lt_one.trans one
  have small : 1/t < ε := by
    rw [div_lt_iff₀ pos, mul_comm]
    exact (div_lt_iff₀ positive).mp ((le_max_right _ _).trans_lt lower)
  refine ⟨z + ((1/t : ℝ) : ℂ), ?_, ?_⟩
  · simp only [sineGraph, mem_setOf_eq, Complex.add_re, Complex.ofReal_re, member.1,
      zero_add, Complex.add_im, Complex.ofReal_im, add_zero, one_div, inv_inv]
    exact ⟨⟨inv_pos.mpr pos, inv_le_one_of_one_le₀ one.le⟩,
      by unfold t; rw [Real.sin_add_nat_mul_two_pi, Real.sin_arcsin' member.2]⟩
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact small
abbrev VerticalSineLimits := p107_l07

theorem exercise_2_5_10 : closure sineGraph = sineGraph ∪ verticalLimit := by
  refine Subset.antisymm ?_ (union_subset subset_closure (fun z => p107_l07 z))
  intro z limit
  obtain ⟨u, belongs, tends⟩ := mem_closure_iff_seq_limit.mp limit
  have realLimit := (Complex.continuous_re.tendsto z).comp tends
  have imagLimit := (Complex.continuous_im.tendsto z).comp tends
  have realBound : z.re ∈ Icc 0 1 :=
    isClosed_Icc.mem_of_tendsto realLimit (Eventually.of_forall fun n =>
      ⟨(belongs n).1.1.le, (belongs n).1.2⟩)
  rcases realBound.1.eq_or_lt with zero | positive
  · refine Or.inr ⟨zero.symm, isClosed_Icc.mem_of_tendsto imagLimit ?_⟩
    refine Eventually.of_forall fun n => ?_
    change (u n).im ∈ Icc (-1) 1
    rw [(belongs n).2]
    exact ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  · refine Or.inl ⟨⟨positive, realBound.2⟩, tendsto_nhds_unique imagLimit ?_⟩
    exact ((Real.continuous_sin.tendsto _).comp
      (tendsto_const_nhds.div realLimit positive.ne')).congr'
        (Eventually.of_forall fun n => (belongs n).2.symm)
abbrev SineCurveClosure := exercise_2_5_10

def rectangle := {z : ℂ | |z.re| < 2 ∧ |z.im| < 1}

private lemma squaredDistance (w z : ℂ) :
    dist w z ^ 2 = (w.re - z.re)^2 + (w.im - z.im)^2 := by
  rw [dist_eq_norm, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _)]
  simp [Complex.normSq_apply, sq]

private lemma rectangleDistance {w z : ℂ} (left : w ∈ rectangle) (right : z ∈ rectangle) :
    dist w z < 2 * Real.sqrt 5 := by
  have horizontal : |w.re - z.re| < 4 := by
    rw [abs_lt]; constructor <;> linarith [(abs_lt.mp left.1).1, (abs_lt.mp left.1).2,
      (abs_lt.mp right.1).1, (abs_lt.mp right.1).2]
  have vertical : |w.im - z.im| < 2 := by
    rw [abs_lt]; constructor <;> linarith [(abs_lt.mp left.2).1, (abs_lt.mp left.2).2,
      (abs_lt.mp right.2).1, (abs_lt.mp right.2).2]
  nlinarith [squaredDistance w z, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
    Real.sqrt_nonneg 5, sq_abs (w.re - z.re), sq_abs (w.im - z.im),
    sq_lt_sq.mpr (show |w.re-z.re| < |(4 : ℝ)| by simpa using horizontal),
    sq_lt_sq.mpr (show |w.im-z.im| < |(2 : ℝ)| by simpa using vertical)]

theorem exercise_2_5_11 (x : rectangle) {r : ℝ} (large : 2 * Real.sqrt 5 ≤ r) :
    ball x r = univ :=
  eq_univ_of_forall fun y => (rectangleDistance y.property x.property).trans_le large
abbrev RectangleFullBall := @exercise_2_5_11

theorem p107_l23 : diam rectangle = 2 * Real.sqrt 5 := by
  have bound := fun w (left : w ∈ rectangle) z (right : z ∈ rectangle) =>
    (rectangleDistance left right).le
  have bounded : Bornology.IsBounded rectangle := Metric.isBounded_iff.mpr ⟨_, bound⟩
  refine le_antisymm (diam_le_of_forall_dist_le (by positivity) bound) ?_
  by_contra! small
  have positive : 0 < 2 * Real.sqrt 5 := by positivity
  obtain ⟨t, lower, upper⟩ := exists_between ((div_lt_one positive).mpr small)
  have pos := (div_nonneg (diam_nonneg (s := rectangle)) positive.le).trans_lt lower
  let z : ℂ := ⟨2*t, t⟩
  have inside : z ∈ rectangle := by
    change |2*t| < 2 ∧ |t| < 1
    rw [abs_of_pos (by positivity), abs_of_pos pos]; constructor <;> linarith
  have other : -z ∈ rectangle := by simpa [rectangle] using inside
  have diagonal := squaredDistance z (-z)
  simp only [Complex.neg_re, Complex.neg_im, z] at diagonal
  have size : dist z (-z) = t * (2 * Real.sqrt 5) := by
    have equal : dist z (-z) ^ 2 = (t * (2 * Real.sqrt 5)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      nlinarith
    nlinarith [dist_nonneg (x := z) (y := -z), show 0 < t * (2 * Real.sqrt 5) by positivity]
  exact ((div_lt_iff₀ positive).mp lower).not_ge
    (size ▸ dist_le_diam_of_mem bounded inside other)
abbrev OpenRectangleDiameter := p107_l23

def leftDisk := {z : ℂ | ‖z + 1‖ ^ 2 ≤ 1}
def rightDisk := {z : ℂ | ‖z - 1‖ ^ 2 < 1}

theorem exercise_2_5_12 :
    (Subtype.val : (leftDisk ∪ rightDisk : Set ℂ) → ℂ) ''
      closure (Subtype.val ⁻¹' rightDisk) = rightDisk ∪ {0} := by
  have disk : rightDisk = ball (1 : ℂ) 1 := by
    ext z
    rw [mem_ball, dist_eq_norm]
    change ‖z-1‖ ^ 2 < 1 ↔ _
    constructor <;> intro bound <;> nlinarith [norm_nonneg (z-1)]
  have trace : (Subtype.val : (leftDisk ∪ rightDisk : Set ℂ) → ℂ) ''
      (Subtype.val ⁻¹' rightDisk) = rightDisk :=
    Subset.antisymm (by rintro _ ⟨z, inside, rfl⟩; exact inside)
      (fun z inside => ⟨⟨z, Or.inr inside⟩, inside, rfl⟩)
  rw [proposition_2_2_4, trace, disk, closure_ball _ one_ne_zero]
  apply Subset.antisymm
  · rintro _ ⟨⟨z, belongs⟩, member, rfl⟩
    rcases belongs with inside | inside
    · have left : dist z (-1) ^ 2 ≤ 1 := by
        simpa [dist_eq_norm, sub_neg_eq_add] using (show ‖z + 1‖ ^ 2 ≤ 1 from inside)
      have right : dist z 1 ^ 2 ≤ 1 := by
        have near : dist z 1 ≤ 1 := member
        nlinarith [dist_nonneg (x := z) (y := (1 : ℂ))]
      rw [squaredDistance] at left right
      simp only [Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im] at left right
      right
      change z = 0
      apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;>
        nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    · exact Or.inl inside
  · rintro z (inside | rfl)
    · exact ⟨⟨z, Or.inr inside⟩, ball_subset_closedBall inside, rfl⟩
    · exact ⟨⟨0, Or.inl (by simp [leftDisk])⟩, show (0 : ℂ) ∈ closedBall 1 1 by simp, rfl⟩
abbrev TangentDiskClosure := exercise_2_5_12
end Vasudeva.MetricSpaces.Chapter02
