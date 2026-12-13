import Bruckner.ElementaryRealAnalysis.Chapter13.FixedSystems
import Bruckner.ElementaryRealAnalysis.Chapter13.SequenceSpaces
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Example 13.80 and §13.11.2. Both indices start at zero for the
book's first row and column. The equations use ordered sums; absolute
summability is proved before using `tsum` for an operator coordinate. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Function Chapter03
open scoped ENNReal

theorem example_13_80 {X : Type*} (v : X → ℕ → ℝ) (hv : Injective v)
    (c : ℕ → ℕ → ℝ) (b : ℕ → ℝ) (A : X → X)
    (hA : ∀ x i, OrderedSum (fun j => c i j * v x j) (v (A x) i - b i)) (x : X) :
    (∀ i, OrderedSum (fun j => c i j * v x j) (v x i - b i)) ↔ IsFixedPt A x := by
  constructor
  · intro h
    change A x = x
    apply hv
    funext i
    linarith only [theorem_3_7 (hA x i) (h i)]
  · intro hx
    have h := hA x
    rw [hx.eq] at h
    exact h

abbrev InfiniteSystemAsFixedPointOnASequenceSpace := @example_13_80

theorem p897_l22 (x y : BoundedRealSequences) :
    IsLUB (Set.range fun i => |x i - y i|) (dist x y) ∧
      IsLUB (Set.range fun i => |x i|) ‖x‖ := by
  refine ⟨?_, ?_⟩
  · rw [← p827_l29_value]
    exact p827_l29_lub x y
  · simpa only [Real.norm_eq_abs] using lp.isLUB_norm x

abbrev SupremumMetricAndNormForInfiniteSystems := p897_l22

theorem p897_l27 (b : ℕ → ℝ) : Memℓp b ∞ ↔ ∃ B : ℝ, ∀ i, |b i| < B := by
  rw [p827_l27_iff]
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M + 1, fun i => (hM i).trans_lt (lt_add_one M)⟩
  · rintro ⟨B, hB⟩
    exact ⟨B, fun i => (hB i).le⟩

abbrev BoundedRightHandSideIffStrictUniformBound := p897_l27

def p897_l31 (c : ℕ → ℕ → ℝ) (α : ℝ) : Prop :=
  ∀ i, Summable (fun j => |c i j|) ∧ (∑' j, |c i j|) ≤ α

abbrev AbsoluteRowBound := p897_l31

variable {c : ℕ → ℕ → ℝ} {b : ℕ → ℝ} {α B : ℝ}

theorem p897_l31_iff : AbsoluteRowBound c α ↔
    ∀ i, ∃ s ≤ α, OrderedSum (fun j => |c i j|) s := by
  constructor
  · intro h i
    exact ⟨_, (h i).2, (h i).1.hasSum.tendsto_sum_nat⟩
  · intro h i
    obtain ⟨s, hs, hlim⟩ := h i
    have hsum := (hasSum_iff_tendsto_nat_of_nonneg
      (fun j => abs_nonneg (c i j)) s).mpr hlim
    exact ⟨hsum.summable, hsum.tsum_eq.trans_le hs⟩

abbrev AbsoluteRowBoundIffOrderedAbsoluteSums := @p897_l31_iff

theorem p897_l39 (hc : AbsoluteRowBound c α) (x : BoundedRealSequences) (i : ℕ) :
    Summable (fun j => c i j * x j) ∧ |∑' j, c i j * x j| ≤ α * ‖x‖ := by
  have hmajor := (hc i).1.hasSum.mul_right ‖x‖
  have hcomp (j : ℕ) : ‖c i j * x j‖ ≤ |c i j| * ‖x‖ := by
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero x j)
      (abs_nonneg _)
  have hs := Summable.of_norm_bounded hmajor.summable hcomp
  refine ⟨hs, ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hs.hasSum.norm_le_of_bounded hmajor hcomp).trans
    (mul_le_mul_of_nonneg_right (hc i).2 (norm_nonneg _))

abbrev BoundedInputMakesEveryRowSummable := @p897_l39

theorem p898_l04 (hb : ∀ i, |b i| < B) (hc : AbsoluteRowBound c α)
    (x : BoundedRealSequences) (i : ℕ) :
    |(∑' j, c i j * x j) + b i| ≤ α * ‖x‖ + B :=
  (abs_add_le _ _).trans (add_le_add (p897_l39 hc x i).2 (hb i).le)

abbrev UniformBoundOnInfiniteSystemCoordinates := @p898_l04

def p897_l12 (hb : ∀ i, |b i| < B) (hc : AbsoluteRowBound c α)
    (x : BoundedRealSequences) : BoundedRealSequences :=
  ⟨fun i => (∑' j, c i j * x j) + b i, (p827_l27_iff _).mpr ⟨_, p898_l04 hb hc x⟩⟩

abbrev BoundedInfiniteSystemStep := @p897_l12

theorem p897_l04 (hb : ∀ i, |b i| < B) (hc : AbsoluteRowBound c α)
    (x : BoundedRealSequences) :
    (∀ i, OrderedSum (fun j => c i j * x j) (x i - b i)) ↔ IsFixedPt (p897_l12 hb hc) x := by
  refine example_13_80 (fun y : BoundedRealSequences => fun i => y i)
    (fun _ _ he => lp.ext he) c b (p897_l12 hb hc) ?_ x
  intro y i
  change OrderedSum (fun j => c i j * y j) (((∑' j, c i j * y j) + b i) - b i)
  rw [add_sub_cancel_right]
  exact (p897_l39 hc y i).1.hasSum.tendsto_sum_nat

abbrev InfiniteBoundedEquationsUseActualRowLimits := @p897_l04

theorem p898_l11 (hb : ∀ i, |b i| < B) (hc : AbsoluteRowBound c α)
    (x : BoundedRealSequences) : ‖p897_l12 hb hc x‖ ≤ α * ‖x‖ + B := by
  apply lp.norm_le_of_forall_le'
  intro i
  rw [Real.norm_eq_abs]
  exact p898_l04 hb hc x i

abbrev InfiniteSystemPreservesBoundedness := @p898_l11

theorem p898_l18 (hb : ∀ i, |b i| < B) (hc : AbsoluteRowBound c α)
    (x y : BoundedRealSequences) (i : ℕ) :
    p897_l12 hb hc x i - p897_l12 hb hc y i = ∑' j, c i j * (x j - y j) := by
  change (∑' j, c i j * x j) + b i - ((∑' j, c i j * y j) + b i) = _
  rw [add_sub_add_right_eq_sub, ← (p897_l39 hc x i).1.tsum_sub (p897_l39 hc y i).1]
  simp only [mul_sub]

abbrev InfiniteStepDifferenceByRows := @p898_l18

theorem p898_l27 (hb : ∀ i, |b i| < B) (hc : AbsoluteRowBound c α) (hα : α < 1) :
    ContractingWith α.toNNReal (p897_l12 hb hc) := by
  refine ⟨Real.toNNReal_lt_one.mpr hα, LipschitzWith.of_dist_le' ?_⟩
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  apply lp.norm_le_of_forall_le'
  intro i
  rw [Real.norm_eq_abs, lp.coeFn_sub, Pi.sub_apply, p898_l18]
  exact (p897_l39 hc (x - y) i).2

abbrev InfiniteRowBoundContractsInTheSupremumMetric := @p898_l27

theorem theorem_13_84 (c : ℕ → ℕ → ℝ) (b : ℕ → ℝ)
    (hb : ∃ B : ℝ, ∀ i, |b i| < B) (hc : ∃ α : ℝ, α < 1 ∧ AbsoluteRowBound c α) :
    ∃! x : BoundedRealSequences, ∀ i, OrderedSum (fun j => c i j * x j) (x i - b i) := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨α, hα, hr⟩ := hc
  exact p893_l13 (p897_l04 hB hr) (p898_l27 hB hr hα)

abbrev UniqueBoundedSolutionOfInfiniteLinearSystem := theorem_13_84

theorem p899_l15 : ∃! x : BoundedRealSequences, ∀ i, x i = (1 / 2 : ℝ) * x (i + 1) := by
  let d : ℕ → ℕ → ℝ := fun i j => if j = i + 1 then 1 / 2 else 0
  have hr : AbsoluteRowBound d (1 / 2) := by
    intro i
    have hs : HasSum (fun j => |d i j|) (1 / 2) := by
      have ht := hasSum_single (f := fun j => |d i j|) (i + 1)
        (fun j hj => by simp [d, hj])
      change HasSum (fun j => |d i j|) |d i (i + 1)| at ht
      rw [show |d i (i + 1)| = 1 / 2 by norm_num [d]] at ht
      exact ht
    exact ⟨hs.summable, hs.tsum_eq.le⟩
  have he (x : BoundedRealSequences) (i : ℕ) :
      OrderedSum (fun j => d i j * x j) ((1 / 2 : ℝ) * x (i + 1)) := by
    have ht := hasSum_single (f := fun j => d i j * x j) (i + 1)
      (fun j hj => by simp [d, hj])
    change HasSum (fun j => d i j * x j) (d i (i + 1) * x (i + 1)) at ht
    rw [show d i (i + 1) = 1 / 2 by simp [d]] at ht
    exact ht.tendsto_sum_nat
  obtain ⟨x, hx, hu⟩ := theorem_13_84 d 0
    ⟨1, by intro i; simp⟩ ⟨1 / 2, by norm_num, hr⟩
  refine ⟨x, fun i => ?_, fun y hy => hu y fun i => ?_⟩
  · simpa only [Pi.zero_apply, sub_zero] using theorem_3_7 (hx i) (he x i)
  · simpa only [Pi.zero_apply, sub_zero, ← hy i] using he y i

abbrev HalfShiftHasUniqueBoundedSolution := p899_l15

theorem p899_l21 (r : ℝ) :
    (∀ i : ℕ, 2 ^ i * r = (1 / 2 : ℝ) * (2 ^ (i + 1) * r)) ∧
    (Memℓp (fun i : ℕ => 2 ^ i * r) ∞ ↔ r = 0) := by
  have h (i : ℕ) : 2 ^ i * r = (1 / 2 : ℝ) * (2 ^ (i + 1) * r) := by
    rw [pow_succ]
    ring
  refine ⟨h, ?_, ?_⟩
  · intro hx
    let x : BoundedRealSequences := ⟨fun i => 2 ^ i * r, hx⟩
    have he : x = 0 := p899_l15.unique (y₁ := x) (y₂ := 0) h (by intro i; simp)
    have hz := congrArg (fun y : BoundedRealSequences => y 0) he
    change 2 ^ (0 : ℕ) * r = 0 at hz
    simpa using hz
  · rintro rfl
    exact (p827_l27_iff _).mpr ⟨0, fun i => by simp⟩

abbrev DoublingFamilyIsBoundedOnlyAtZero := p899_l21

end Bruckner.ElementaryRealAnalysis.Chapter13
