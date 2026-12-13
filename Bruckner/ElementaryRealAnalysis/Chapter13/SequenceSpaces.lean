import Bruckner.ElementaryRealAnalysis.Chapter03.Criteria
import Bruckner.ElementaryRealAnalysis.Chapter11.Norms
import Bruckner.ElementaryRealAnalysis.Chapter13.Metric
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries

/-! §13.3.1. Index `k : ℕ` represents the book's `k + 1`, so `range n` gives
exactly its first `n` terms. The carrier types use Mathlib's metrics. We also
give the book's formulas and prove they recover those metrics. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Finset
open scoped ENNReal

private theorem sequenceLawsOfDist {X : Type*} [MetricSpace X] {d : X → X → ℝ}
    (h : ∀ x y, d x y = dist x y) : MetricLaws d := by
  rw [show d = dist from funext fun x => funext (h x)]
  exact p819_l09

private theorem squareMem {E : Type} [NormedAddCommGroup E] (x : ℕ → E) :
    Memℓp x 2 ↔ Summable (fun k => ‖x k‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private theorem squareDist {E : Type} [NormedAddCommGroup E]
    (x y : lp (fun _ : ℕ => E) 2) :
    Real.sqrt (∑' k, ‖x k - y k‖ ^ 2) = dist x y := by
  rw [dist_eq_norm, lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow,
    lp.coeFn_sub, Pi.sub_apply]

abbrev p825_l21 : Type := lp (fun _ : ℕ => ℝ) 2

abbrev RealSquareSequences := p825_l21

theorem p825_l21_iff (x : ℕ → ℝ) : Memℓp x 2 ↔ Summable (fun k => x k ^ 2) := by
  simpa only [Real.norm_eq_abs, sq_abs] using squareMem x

abbrev SquareSequenceMembership := p825_l21_iff

def p825_l26 (x y : RealSquareSequences) : ℝ :=
  Real.sqrt (∑' k, (x k - y k) ^ 2)

abbrev SquareSequenceDistance := p825_l26

theorem p826_l04 (x y : RealSquareSequences) : SquareSequenceDistance x y = dist x y := by
  simpa only [SquareSequenceDistance, p825_l26, Real.norm_eq_abs, sq_abs] using squareDist x y

abbrev SquareSequenceDistanceIsDist := p826_l04

/-- Extend the tuple by zeros; no coordinates from the original tuple are lost. -/
def p825_l16 {n : ℕ} (x : Chapter11.Rn n) : RealSquareSequences := by
  let f : ℕ → ℝ := fun k => if hk : k < n then x ⟨k, hk⟩ else 0
  refine ⟨f, (p825_l21_iff f).mpr (summable_of_ne_finset_zero (s := range n) ?_)⟩
  intro k hk
  simp [f, show ¬ k < n from fun h => hk (mem_range.mpr h)]

abbrev ExtendTupleByZeros := @p825_l16

private theorem tupleExtensionApply {n : ℕ} (x : Chapter11.Rn n) (k : ℕ) :
    p825_l16 x k = if hk : k < n then x ⟨k, hk⟩ else 0 := rfl

theorem p825_l16_isometry (n : ℕ) : Isometry (p825_l16 (n := n)) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  rw [← p826_l04, dist_eq_norm, Chapter11.p669_l34]
  unfold SquareSequenceDistance p825_l26
  apply congrArg Real.sqrt
  rw [tsum_eq_sum (s := range n) (fun k hk => ?_), ← Fin.sum_univ_eq_sum_range]
  · apply sum_congr rfl
    intro i _
    simp [tupleExtensionApply, i.isLt]
  · simp [tupleExtensionApply, show ¬ k < n from fun h => hk (mem_range.mpr h)]

abbrev TupleExtensionPreservesEuclideanDistance := p825_l16_isometry

theorem p826_l13 :
    Nonempty (InnerProductSpace ℝ RealSquareSequences) ∧ CompleteSpace RealSquareSequences :=
  ⟨⟨inferInstance⟩, inferInstance⟩

abbrev RealSequenceHilbertSpace := p826_l13

theorem p826_l16 (a b : ℝ) :
    (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) ∧ (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  constructor
  · nlinarith [sq_nonneg (a - b)]
  · nlinarith [sq_nonneg (a + b)]

abbrev SumAndDifferenceSquareBounds := p826_l16

theorem p826_l20 (x y : RealSquareSequences) :
    Summable (fun k => (x k + y k) ^ 2) ∧ Summable (fun k => (x k - y k) ^ 2) := by
  have hx := (p825_l21_iff x).mp (lp.memℓp x)
  have hy := (p825_l21_iff y).mp (lp.memℓp y)
  have h := (hx.add hy).mul_left 2
  exact ⟨h.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => (p826_l16 (x k) (y k)).1),
    h.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => (p826_l16 (x k) (y k)).2)⟩

abbrev SquareSummabilityOfSumsAndDifferences := p826_l20

/-- Squaring leaves one mixed term, to which we apply Cauchy–Schwarz. -/
private theorem finiteSquareTriangle (a b : ℕ → ℝ) (n : ℕ) :
    Real.sqrt (∑ k ∈ range n, (a k + b k) ^ 2) ≤
      Real.sqrt (∑ k ∈ range n, a k ^ 2) + Real.sqrt (∑ k ∈ range n, b k ^ 2) := by
  have ha : 0 ≤ ∑ k ∈ range n, a k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0 ≤ ∑ k ∈ range n, b k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  apply (Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr
  calc
    _ = (∑ k ∈ range n, a k ^ 2) + 2 * (∑ k ∈ range n, a k * b k) +
        (∑ k ∈ range n, b k ^ 2) := by
      simp only [add_sq, sum_add_distrib, mul_sum, mul_assoc]
    _ ≤ _ := by
      linarith only [Real.sum_mul_le_sqrt_mul_sqrt (range n) a b,
        Real.sq_sqrt ha, Real.sq_sqrt hb]

theorem exercise_13_3_1 (x y z : ℕ → ℝ) (n : ℕ) :
    Real.sqrt (∑ k ∈ range n, (x k - y k) ^ 2) ≤
      Real.sqrt (∑ k ∈ range n, (x k - z k) ^ 2) +
      Real.sqrt (∑ k ∈ range n, (z k - y k) ^ 2) := by
  simpa only [sub_add_sub_cancel] using
    finiteSquareTriangle (fun k => x k - z k) (fun k => z k - y k) n

abbrev FiniteSequenceTriangleFromCauchySchwarz := exercise_13_3_1

theorem p826_l54 (x y z : RealSquareSequences) (n : ℕ) :
    Real.sqrt (∑ k ∈ range n, (x k - y k) ^ 2) ≤
      Real.sqrt (∑ k ∈ range n, (x k - z k) ^ 2) +
      Real.sqrt (∑ k ∈ range n, (z k - y k) ^ 2) :=
  exercise_13_3_1 x y z n

abbrev SquareSequencePrefixTriangle := p826_l54

theorem p826_l28 (x y z : RealSquareSequences) :
    SquareSequenceDistance x y ≤ SquareSequenceDistance x z + SquareSequenceDistance z y := by
  exact le_of_tendsto_of_tendsto' (p826_l20 x y).2.hasSum.tendsto_sum_nat.sqrt
    ((p826_l20 x z).2.hasSum.tendsto_sum_nat.sqrt.add
      (p826_l20 z y).2.hasSum.tendsto_sum_nat.sqrt) (p826_l54 x y z)

abbrev SquareSequenceTriangleByLimits := p826_l28

theorem example_13_7 : MetricLaws SquareSequenceDistance := by
  have h := sequenceLawsOfDist p826_l04
  exact ⟨h.1, h.2.1, h.2.2.1, p826_l28⟩

abbrev ClassicalHilbertSequenceMetric := example_13_7

abbrev p826_l83 : Type := lp (fun _ : ℕ => ℂ) 2

abbrev ComplexSquareSequences := p826_l83

theorem p826_l84 (z : ℕ → ℂ) : Memℓp z 2 ↔ Summable (fun k => ‖z k‖ ^ 2) :=
  squareMem z

abbrev ComplexSquareSequenceMembership := p826_l84

def p827_l04 (z w : ComplexSquareSequences) : ℝ :=
  Real.sqrt (∑' k, ‖z k - w k‖ ^ 2)

abbrev ComplexSquareSequenceDistance := p827_l04

theorem p827_l05 (z w : ComplexSquareSequences) :
    Summable (fun k => ‖z k - w k‖ ^ 2) ∧ ComplexSquareSequenceDistance z w = dist z w :=
  ⟨(p826_l84 (z - w)).mp (lp.memℓp (z - w)), squareDist z w⟩

abbrev ComplexSquareDistanceSeriesAndValue := p827_l05

theorem p827_l16 : MetricLaws ComplexSquareSequenceDistance := by
  have h := sequenceLawsOfDist (d := ComplexSquareSequenceDistance)
    (fun z w => (p827_l05 z w).2)
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro x y z
  refine le_of_tendsto_of_tendsto' (p827_l05 x y).1.hasSum.tendsto_sum_nat.sqrt
    ((p827_l05 x z).1.hasSum.tendsto_sum_nat.sqrt.add
      (p827_l05 z y).1.hasSum.tendsto_sum_nat.sqrt) ?_
  intro n
  refine le_trans ?_ (finiteSquareTriangle (fun k => ‖x k - z k‖) (fun k => ‖z k - y k‖) n)
  apply Real.sqrt_le_sqrt
  refine sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  simpa only [sub_add_sub_cancel] using norm_add_le (x k - z k) (z k - y k)

abbrev ComplexHilbertSequenceMetric := p827_l16

abbrev p827_l17 : Type := lp (fun _ : ℕ => ℝ) 1

abbrev RealAbsoluteSequences := p827_l17

theorem p827_l17_iff (x : ℕ → ℝ) : Memℓp x 1 ↔ Summable (fun k => |x k|) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]

abbrev AbsoluteSequenceMembership := p827_l17_iff

theorem p827_l24 (x : ℕ → ℝ) : Memℓp x 1 ↔ Chapter03.AbsolutelyConvergent x :=
  (p827_l17_iff x).trans (Chapter03.Criteria.nonneg (fun k => abs_nonneg (x k))).symm

abbrev AbsoluteSequenceIffAbsolutelyConvergentSeries := p827_l24

def p827_l19 (x y : RealAbsoluteSequences) : ℝ := ∑' k, |x k - y k|

abbrev AbsoluteSequenceDistance := p827_l19

theorem p827_l19_value (x y : RealAbsoluteSequences) :
    Summable (fun k => |x k - y k|) ∧ AbsoluteSequenceDistance x y = dist x y := by
  refine ⟨(p827_l17_iff (x - y)).mp (lp.memℓp (x - y)), ?_⟩
  rw [dist_eq_norm, lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal)]
  simp only [AbsoluteSequenceDistance, p827_l19, ENNReal.toReal_one, Real.rpow_one,
    div_one, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]

abbrev AbsoluteDistanceSeriesAndValue := p827_l19_value

theorem exercise_13_3_2 : MetricLaws AbsoluteSequenceDistance :=
  sequenceLawsOfDist (fun x y => (p827_l19_value x y).2)

abbrev AbsoluteSumSatisfiesMetricLaws := exercise_13_3_2

theorem example_13_8 : MetricLaws AbsoluteSequenceDistance := exercise_13_3_2

abbrev AbsolutelySummableSequenceMetric := example_13_8

abbrev p827_l27 : Type := lp (fun _ : ℕ => ℝ) ∞

abbrev BoundedRealSequences := p827_l27

theorem p827_l27_iff (x : ℕ → ℝ) : Memℓp x ∞ ↔ ∃ M : ℝ, ∀ k, |x k| ≤ M := by
  rw [memℓp_infty_iff]
  simp only [Real.norm_eq_abs]
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M, fun k => hM ⟨k, rfl⟩⟩
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hM k

abbrev BoundedSequenceMembership := p827_l27_iff

def p827_l29 (x y : BoundedRealSequences) : ℝ := ⨆ k, |x k - y k|

abbrev BoundedSequenceDistance := p827_l29

theorem p827_l29_value (x y : BoundedRealSequences) :
    BoundedSequenceDistance x y = dist x y := by
  rw [dist_eq_norm, lp.norm_eq_ciSup]
  simp only [BoundedSequenceDistance, p827_l29, lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs]

abbrev BoundedSequenceDistanceIsDist := p827_l29_value

theorem p827_l29_lub (x y : BoundedRealSequences) :
    IsLUB (Set.range fun k => |x k - y k|) (BoundedSequenceDistance x y) := by
  rw [p827_l29_value, dist_eq_norm]
  simpa only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] using lp.isLUB_norm (x - y)

abbrev BoundedSequenceDistanceIsLeastUpperBound := p827_l29_lub

theorem exercise_13_3_3 : MetricLaws BoundedSequenceDistance :=
  sequenceLawsOfDist p827_l29_value

abbrev SupremumSatisfiesSequenceMetricLaws := exercise_13_3_3

theorem example_13_9 : MetricLaws BoundedSequenceDistance := exercise_13_3_3

abbrev BoundedRealSequenceMetric := example_13_9

/-! Inclusions compare the underlying sequences, not the bundled subtypes.
The positive denominators of the harmonic witness start at one. -/

theorem p827_l37_harmonic :
    Memℓp (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ)) 2 ∧
    ¬ Memℓp (fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ)) 1 := by
  rw [p825_l21_iff, p827_l17_iff]
  constructor
  · simpa only [div_pow, one_pow] using
      (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ) ^ 2) 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
  · intro h
    apply Real.not_summable_one_div_natCast
    apply (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℝ)) 1).mp
    exact summable_abs_iff.mp h

abbrev HarmonicSquareButNotAbsolute := p827_l37_harmonic

theorem p827_l37_constant :
    Memℓp (fun _ : ℕ => (1 : ℝ)) ∞ ∧ ¬ Memℓp (fun _ : ℕ => (1 : ℝ)) 2 := by
  rw [p827_l27_iff, p825_l21_iff]
  exact ⟨⟨1, fun _ => by norm_num⟩, by simp [summable_const_iff]⟩

abbrev ConstantOneBoundedButNotSquare := p827_l37_constant

theorem p827_l35 :
    {x : ℕ → ℝ | Memℓp x 1} ⊂ {x : ℕ → ℝ | Memℓp x 2} ∧
    {x : ℕ → ℝ | Memℓp x 2} ⊂ {x : ℕ → ℝ | Memℓp x ∞} := by
  constructor
  · refine Set.ssubset_iff_exists.mpr
      ⟨?_, fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ), p827_l37_harmonic⟩
    intro x hx
    exact (show Memℓp x 1 from hx).of_exponent_ge one_le_two
  · refine Set.ssubset_iff_exists.mpr ⟨?_, fun _ : ℕ => (1 : ℝ), p827_l37_constant⟩
    intro x hx
    exact (show Memℓp x 2 from hx).of_exponent_ge le_top

abbrev StrictSequenceSpaceInclusions := p827_l35

abbrev p827_l37_one_two : RealAbsoluteSequences → RealSquareSequences :=
  lp.linearMapOfLE ℝ (fun _ : ℕ => ℝ) (one_le_two : (1 : ℝ≥0∞) ≤ 2)

abbrev IncludeAbsoluteInSquare := p827_l37_one_two

abbrev p827_l37_two_top : RealSquareSequences → BoundedRealSequences :=
  lp.linearMapOfLE ℝ (fun _ : ℕ => ℝ) (le_top : (2 : ℝ≥0∞) ≤ ∞)

abbrev IncludeSquareInBounded := p827_l37_two_top

abbrev p827_l37_one_top (x : RealAbsoluteSequences) : BoundedRealSequences :=
  IncludeSquareInBounded (IncludeAbsoluteInSquare x)

abbrev IncludeAbsoluteInBounded := p827_l37_one_top

abbrev p828_l04_square (x y : RealAbsoluteSequences) : ℝ :=
  SquareSequenceDistance (IncludeAbsoluteInSquare x) (IncludeAbsoluteInSquare y)

abbrev SquareDistanceOnAbsoluteSequences := p828_l04_square

abbrev p828_l04_sup (x y : RealAbsoluteSequences) : ℝ :=
  BoundedSequenceDistance (IncludeAbsoluteInBounded x) (IncludeAbsoluteInBounded y)

abbrev SupDistanceOnAbsoluteSequences := p828_l04_sup

private theorem restrictSequenceMetric {X Y : Type} {d : Y → Y → ℝ} (h : MetricLaws d)
    {i : X → Y} (hi : Function.Injective i) : MetricLaws (fun x y => d (i x) (i y)) :=
  ⟨fun _ _ => h.1 _ _, fun _ _ => (h.2.1 _ _).trans hi.eq_iff,
    fun _ _ => h.2.2.1 _ _, fun _ _ _ => h.2.2.2 _ _ _⟩

set_option maxHeartbeats 1600000 in
theorem p828_l04_metrics :
    MetricLaws AbsoluteSequenceDistance ∧ MetricLaws SquareDistanceOnAbsoluteSequences ∧
    MetricLaws SupDistanceOnAbsoluteSequences := by
  refine ⟨example_13_8, restrictSequenceMetric example_13_7 (i := IncludeAbsoluteInSquare) ?_,
    restrictSequenceMetric example_13_9 (i := IncludeAbsoluteInBounded) ?_⟩
  · intro x y h
    exact lp.ext (congrArg (fun z : RealSquareSequences => (z : ℕ → ℝ)) h)
  · intro x y h
    exact lp.ext (congrArg (fun z : BoundedRealSequences => (z : ℕ → ℝ)) h)

abbrev ThreeMetricsOnAbsoluteSequences := p828_l04_metrics

def p828_l05 : RealAbsoluteSequences := by
  let f : ℕ → ℝ := fun k => if k = 0 then 3 else if k = 1 then 4 else 0
  refine ⟨f, (p827_l17_iff f).mpr (summable_of_ne_finset_zero (s := {0, 1}) ?_)⟩
  intro k hk
  simp only [mem_insert, mem_singleton, not_or] at hk
  simp [f, hk.1, hk.2]

abbrev ThreeFourSequence := p828_l05

theorem p828_l06 (k : ℕ) :
    ThreeFourSequence k = if k = 0 then 3 else if k = 1 then 4 else 0 := rfl

abbrev ThreeFourSequenceTerms := p828_l06

private theorem threeFourTail (k : ℕ) (hk : k ∉ ({0, 1} : Finset ℕ)) :
    ThreeFourSequence k = 0 := by
  simp only [mem_insert, mem_singleton, not_or] at hk
  simp [p828_l06, hk.1, hk.2]

theorem p828_l09 :
    AbsoluteSequenceDistance ThreeFourSequence 0 = 7 ∧
    SquareDistanceOnAbsoluteSequences ThreeFourSequence 0 = 5 ∧
    SupDistanceOnAbsoluteSequences ThreeFourSequence 0 = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · change (∑' k, |ThreeFourSequence k - 0|) = 7
    rw [tsum_eq_sum (s := {0, 1}) (fun k hk => ?_)]
    · norm_num [sum_insert, p828_l06]
    · simp [threeFourTail k hk]
  · change Real.sqrt (∑' k, (ThreeFourSequence k - 0) ^ 2) = 5
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0 : ℝ) < 5)).mpr
    rw [tsum_eq_sum (s := {0, 1}) (fun k hk => ?_)]
    · norm_num [sum_insert, p828_l06]
    · simp [threeFourTail k hk]
  · apply (p827_l29_lub (IncludeAbsoluteInBounded ThreeFourSequence)
      (IncludeAbsoluteInBounded 0)).unique
    change IsLUB (Set.range fun k => |ThreeFourSequence k - 0|) 4
    constructor
    · rintro _ ⟨k, rfl⟩
      dsimp only
      rw [p828_l06]
      split_ifs <;> norm_num
    · intro M hM
      have h : |ThreeFourSequence 1 - 0| ≤ M := hM ⟨1, rfl⟩
      norm_num [p828_l06] at h
      exact h

abbrev ThreeFourSequenceDistances := p828_l09

theorem p828_l04 :
    AbsoluteSequenceDistance ≠ SquareDistanceOnAbsoluteSequences ∧
    SquareDistanceOnAbsoluteSequences ≠ SupDistanceOnAbsoluteSequences ∧
    AbsoluteSequenceDistance ≠ SupDistanceOnAbsoluteSequences := by
  obtain ⟨h₁, h₂, hinf⟩ := p828_l09
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [h, h₂] at h₁
    norm_num at h₁
  · intro h
    rw [h, hinf] at h₂
    norm_num at h₂
  · intro h
    rw [h, hinf] at h₁
    norm_num at h₁

abbrev ThreeDifferentMetricsOnAbsoluteSequences := p828_l04

theorem p828_l10 (x y : RealAbsoluteSequences) :
    AbsoluteSequenceDistance x y ≥ SquareDistanceOnAbsoluteSequences x y ∧
    SquareDistanceOnAbsoluteSequences x y ≥ SupDistanceOnAbsoluteSequences x y := by
  constructor
  · have hs : Summable (fun k => (x k - y k) ^ 2) :=
      (p826_l20 (IncludeAbsoluteInSquare x) (IncludeAbsoluteInSquare y)).2
    refine le_of_tendsto_of_tendsto' hs.hasSum.tendsto_sum_nat.sqrt
      (p827_l19_value x y).1.hasSum.tendsto_sum_nat ?_
    intro n
    have hnonneg : 0 ≤ ∑ k ∈ range n, |x k - y k| :=
      sum_nonneg fun _ _ => abs_nonneg _
    apply (Real.sqrt_le_left hnonneg).mpr
    simpa only [sq_abs] using
      sum_sq_le_sq_sum_of_nonneg (s := range n) (f := fun k => |x k - y k|)
        (fun _ _ => abs_nonneg _)
  · refine (p827_l29_lub (IncludeAbsoluteInBounded x) (IncludeAbsoluteInBounded y)).2 ?_
    rintro _ ⟨k, rfl⟩
    change |x k - y k| ≤ SquareSequenceDistance (IncludeAbsoluteInSquare x)
      (IncludeAbsoluteInSquare y)
    rw [p826_l04, dist_eq_norm, ← Real.norm_eq_abs]
    exact lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (IncludeAbsoluteInSquare x - IncludeAbsoluteInSquare y) k

abbrev SequenceDistancesInDecreasingOrder := p828_l10

/-- The question is about the identity on coordinates, not arbitrary embeddings. -/
theorem note_293 :
    ¬ Isometry IncludeAbsoluteInSquare ∧ ¬ Isometry IncludeSquareInBounded ∧
    ¬ Isometry IncludeAbsoluteInBounded := by
  obtain ⟨h₁, h₂, hinf⟩ := p828_l09
  have d₁ := (p827_l19_value ThreeFourSequence 0).2.symm.trans h₁
  have d₂ := (p826_l04 (IncludeAbsoluteInSquare ThreeFourSequence)
    (IncludeAbsoluteInSquare 0)).symm.trans h₂
  have dinf := (p827_l29_value (IncludeAbsoluteInBounded ThreeFourSequence)
    (IncludeAbsoluteInBounded 0)).symm.trans hinf
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have he := h.dist_eq ThreeFourSequence 0
    rw [d₂, d₁] at he
    norm_num at he
  · intro h
    have he := h.dist_eq (IncludeAbsoluteInSquare ThreeFourSequence) (IncludeAbsoluteInSquare 0)
    have he' : (4 : ℝ) = 5 := dinf.symm.trans (he.trans d₂)
    norm_num at he'
  · intro h
    have he := h.dist_eq ThreeFourSequence 0
    rw [dinf, d₁] at he
    norm_num at he

abbrev SequenceInclusionsDoNotPreserveDistances := note_293

theorem exercise_13_3_6 :
    ({x : ℕ → ℝ | Memℓp x 1} ⊂ {x : ℕ → ℝ | Memℓp x 2} ∧
     {x : ℕ → ℝ | Memℓp x 2} ⊂ {x : ℕ → ℝ | Memℓp x ∞}) ∧
    (¬ Isometry IncludeAbsoluteInSquare ∧ ¬ Isometry IncludeSquareInBounded ∧
     ¬ Isometry IncludeAbsoluteInBounded) :=
  ⟨p827_l35, note_293⟩

abbrev SequenceSubsetsButNotMetricSubspaces := exercise_13_3_6

end Bruckner.ElementaryRealAnalysis.Chapter13
