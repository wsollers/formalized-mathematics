import Vasudeva.MetricSpaces.Chapter02.BoundaryExercises
import Mathlib.Analysis.Oscillation
import Mathlib.Topology.Instances.ENNReal.Lemmas

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter02
open Set Filter Metric
open scoped Topology ENNReal

def definition_2_4_9 (A : Set ℝ) := ∃ F : ℕ → Set ℝ, (∀ n, IsClosed (F n)) ∧ A = ⋃ n, F n
abbrev CountableClosedUnion := definition_2_4_9

theorem example_2_4_10_i {F : Set ℝ} (closed : IsClosed F) : CountableClosedUnion F :=
  ⟨fun _ => F, fun _ => closed, (iUnion_const (ι := ℕ) F).symm⟩
abbrev ClosedSetsAreFSigma := @example_2_4_10_i
theorem example_2_4_10_ii : CountableClosedUnion rationalPoints := by
  obtain ⟨u, enumerates⟩ := example_2_3_13_i.2.2.1.exists_eq_range
    (show rationalPoints.Nonempty from ⟨_, mem_range_self (0 : ℚ)⟩)
  exact ⟨fun n => {u n}, fun _ => isClosed_singleton, by rw [enumerates]; ext; simp [eq_comm]⟩
abbrev RationalFSigma := example_2_4_10_ii

theorem example_2_4_10_iii (a b : ℝ) (m : ℕ) :
    Ioo a b = (⋃ n, Icc (a + stepRadius (m+n)) (b - stepRadius (m+n))) ∧
    CountableClosedUnion (Ioo a b) := by
  suffices equality : Ioo a b = ⋃ n, Icc (a + stepRadius (m+n)) (b - stepRadius (m+n)) from
    ⟨equality, _, fun _ => isClosed_Icc, equality⟩
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨left, right⟩
    obtain ⟨k, small⟩ := smallRadius (lt_min (sub_pos.mpr left) (sub_pos.mpr right))
    have bound : stepRadius (m+k) ≤ stepRadius k := by
      unfold stepRadius
      exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
    exact ⟨k, by constructor <;> linarith [(lt_min_iff.mp small).1, (lt_min_iff.mp small).2]⟩
  · rintro ⟨n, lower, upper⟩
    constructor <;> linarith [radiusPositive (m+n)]
abbrev ClosedCoreExhaustion := example_2_4_10_iii

def definition_2_4_11_interval (f : ℝ → ℝ) (a b : ℝ) := ediam (f '' Ioo a b)
abbrev IntervalOscillation := definition_2_4_11_interval

theorem p102_l64 (f : ℝ → ℝ) (a b : ℝ) (bounded : Bornology.IsBounded (f '' Ioo a b)) :
    IntervalOscillation f a b =
      ENNReal.ofReal (sSup (f '' Ioo a b) - sInf (f '' Ioo a b)) := by
  rw [← Real.diam_eq bounded]
  exact (ENNReal.ofReal_toReal (isBounded_iff_ediam_ne_top.mp bounded)).symm
abbrev FiniteOscillationFormula := p102_l64

theorem definition_2_4_11_point (f : ℝ → ℝ) (x : ℝ) :
    oscillation f x = ⨅ a : ℝ, ⨅ b : ℝ, ⨅ _ : x ∈ Ioo a b, IntervalOscillation f a b := by
  apply le_antisymm
  · refine le_iInf fun a => le_iInf fun b => le_iInf fun inside => ?_
    exact biInf_le ediam (image_mem_map (isOpen_Ioo.mem_nhds inside))
  · refine le_iInf fun S => le_iInf fun member => ?_
    obtain ⟨r, positive, fits⟩ := Metric.mem_nhds_iff.mp (show f ⁻¹' S ∈ 𝓝 x from member)
    rw [Real.ball_eq_Ioo] at fits
    have inside : x ∈ Ioo (x-r) (x+r) := ⟨by linarith, by linarith⟩
    exact iInf_le_of_le (x-r) (iInf_le_of_le (x+r)
      (iInf_le_of_le inside (ediam_mono (image_subset_iff.mpr fits))))
abbrev PointOscillationByIntervals := definition_2_4_11_point

theorem p103_l01 (f : ℝ → ℝ) (x a b : ℝ) :
    0 ≤ IntervalOscillation f a b ∧ 0 ≤ oscillation f x := ⟨bot_le, bot_le⟩
abbrev OscillationsNonnegative := p103_l01
-- Errata Vasudeva-019 and 020: two bounds in the printed proof are wrong.
theorem proposition_2_4_12 (f : ℝ → ℝ) (x : ℝ) :
    oscillation f x = 0 ↔ ContinuousAt f x := Oscillation.eq_zero_iff_continuousAt _ _
abbrev ZeroOscillationContinuity := proposition_2_4_12

theorem p103_l15_counterexample :
    (∀ x ∈ Ioo (-1 : ℝ) 1, |x| < 1) ∧ IntervalOscillation id (-1) 1 = 2 := by
  have bounded : Bornology.IsBounded (id '' Ioo (-1 : ℝ) 1) := by
    rw [image_id]; exact isCompact_Icc.isBounded.subset Ioo_subset_Icc_self
  refine ⟨fun _ inside => abs_lt.mpr inside, ?_⟩
  rw [p102_l64 _ _ _ bounded, image_id, csSup_Ioo (by norm_num : (-1 : ℝ) < 1),
    csInf_Ioo (by norm_num : (-1 : ℝ) < 1)]
  norm_num
abbrev SharpOpenRangeWidth := p103_l15_counterexample

theorem p103_l23_counterexample :
    let f := fun x : ℝ => if x = 0 then (0 : ℝ) else 1
    (∀ r > 0, ∃ x ∈ Ioo (-r) r, 1 ≤ |f x - f 0|) ∧ oscillation f 0 ≤ 1 := by
  intro f
  constructor
  · intro r positive
    exact ⟨r/2, ⟨by linarith, by linarith⟩, by simp [f, (half_pos positive).ne']⟩
  · have bound : ediam (range f) ≤ ENNReal.ofReal 1 := by
      apply ediam_le_of_forall_dist_le
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      unfold f; split_ifs <;> norm_num [Real.dist_eq]
    rw [ENNReal.ofReal_one] at bound
    have covers : range f ∈ (𝓝 (0 : ℝ)).map f := range_mem_map
    exact (biInf_le ediam covers).trans bound
abbrev SingleJumpWidth := p103_l23_counterexample

def oscillationLevel (f : ℝ → ℝ) (n : ℕ) :=
  {x | ENNReal.ofReal (stepRadius n) ≤ oscillation f x}

theorem theorem_2_4_13 (f : ℝ → ℝ) :
    (∀ n, IsClosed (oscillationLevel f n)) ∧
    {x | ¬ContinuousAt f x} = (⋃ n, oscillationLevel f n) ∧
    CountableClosedUnion {x | ¬ContinuousAt f x} := by
  have closed (n : ℕ) : IsClosed (oscillationLevel f n) := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_mem_nhds.mpr
    intro x outside
    have small : oscillation f x < ENNReal.ofReal (stepRadius n) := not_le.mp outside
    simp only [definition_2_4_11_point, iInf_lt_iff] at small
    obtain ⟨a, b, contains, bound⟩ := small
    refine mem_of_superset (isOpen_Ioo.mem_nhds contains) fun y inside => ?_
    change ¬ENNReal.ofReal (stepRadius n) ≤ oscillation f y
    apply not_le.mpr
    rw [definition_2_4_11_point]
    refine lt_of_le_of_lt ?_ bound
    exact iInf_le_of_le a (iInf_le_of_le b (iInf_le _ inside))
  have union : {x | ¬ContinuousAt f x} = ⋃ n, oscillationLevel f n := by
    ext x
    simp only [mem_setOf_eq, ← proposition_2_4_12, mem_iUnion, oscillationLevel]
    constructor
    · intro nonzero
      by_cases infinite : oscillation f x = ∞
      · exact ⟨0, infinite.symm ▸ le_top⟩
      obtain ⟨n, small⟩ := smallRadius (ENNReal.toReal_pos nonzero infinite)
      exact ⟨n, (ENNReal.ofReal_le_ofReal small.le).trans (ENNReal.ofReal_toReal infinite).le⟩
    · rintro ⟨n, bound⟩
      exact ((ENNReal.ofReal_pos.mpr (radiusPositive n)).trans_le bound).ne'
  exact ⟨closed, union, _, closed, union⟩
abbrev DiscontinuityClosedLevels := theorem_2_4_13

theorem p104_l01 : ¬CountableClosedUnion {x : ℝ | Irrational x} := by
  rintro ⟨F, closed, equality⟩
  have complement : rationalPointsᶜ = ⋃ n, F n := equality
  apply exercise_2_5_17
  rw [← compl_compl rationalPoints, complement, compl_iUnion]
  exact IsGδ.iInter_of_isOpen fun n => (closed n).isOpen_compl
abbrev IrrationalsNotFSigma := p104_l01

theorem theorem_2_4_14 :
    ¬∃ f : ℝ → ℝ, (∀ x ∈ rationalPoints, ContinuousAt f x) ∧
      ∀ x : ℝ, Irrational x → ¬ ContinuousAt f x := by
  rintro ⟨f, rational, irrational⟩
  have equality : {x : ℝ | Irrational x} = {x | ¬ ContinuousAt f x} := by
    ext x
    exact ⟨irrational x, fun fails member => fails (rational x member)⟩
  exact p104_l01 (equality.symm ▸ (theorem_2_4_13 f).2.2)
abbrev ImpossibleRationalContinuitySet := theorem_2_4_14
end Vasudeva.MetricSpaces.Chapter02
