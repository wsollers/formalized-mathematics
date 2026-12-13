import Bruckner.ElementaryRealAnalysis.Chapter03.Criteria
import Bruckner.ElementaryRealAnalysis.Chapter09.FunctionLimits
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.Set.Prod
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.Linarith

/-! §9.3. Finite sets, vertical bands and the two Cauchy criteria.
The first summand has index zero, so `Icc m n` is the difference
between prefixes of lengths `n + 1` and `m`, including when `n = m`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Filter Set
open scoped Topology

theorem exercise_9_3_3 {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {D : Set ℝ}
    (hD : D.Finite) (h : PointwiseLimitOn F f D) : UniformLimitOn F f D := by
  refine (definition_9_9_iff F f D).mpr fun ε hε => eventually_atTop.mp ?_
  apply (eventually_all_finite hD).mpr
  intro x hx
  simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (h x hx) ε hε)

abbrev PointwiseOnFiniteSetIsUniform := @exercise_9_3_3

theorem p572_l14 {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : PointwiseLimitOn F f (Icc 0 1)) {D : Set ℝ} (hD : D.Finite)
    (hs : D ⊆ Icc 0 1) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ D, |F n x - f x| < ε :=
  (definition_9_9_iff F f D).mp (exercise_9_3_3 hD (fun x hx => h x (hs hx)))

abbrev OneThresholdOnFiniteSamplesOfUnitInterval := @p572_l14

private theorem inVerticalSegment (u v ε : ℝ) :
    |u - v| < ε ↔ u ∈ Ioo (v - ε) (v + ε) := by
  rw [abs_lt, mem_Ioo]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem p572_l19 {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {D : Set ℝ}
    (hD : D.Finite) (h : PointwiseLimitOn F f D) {ε : ℝ} (hε : 0 < ε) :
    (∀ x ∈ D, (f x + ε) - (f x - ε) = 2 * ε) ∧
      ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ D, F n x ∈ Ioo (f x - ε) (f x + ε) := by
  obtain ⟨N, hN⟩ := (definition_9_9_iff F f D).mp (exercise_9_3_3 hD h) ε hε
  exact ⟨fun x _ => by linarith, N, fun n hn x hx =>
    (inVerticalSegment ..).mp (hN n hn x hx)⟩

abbrev EventuallyMeetEverySampleSegmentOfLengthTwiceEpsilon := @p572_l19

theorem figure_9_5 {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (a b c : ℝ)
    (h : PointwiseLimitOn F f {a, b, c}) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ ({a, b, c} : Set ℝ),
      F n x ∈ Ioo (f x - ε) (f x + ε) :=
  (p572_l19 (((finite_singleton c).insert b).insert a) h hε).2

abbrev UniformApproximationAtThreeAbscissas := @figure_9_5

theorem p572_l22 (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (D : Set ℝ) :
    UniformLimitOn F f D ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      D.graphOn (F n) ⊆ {z : ℝ × ℝ | z.2 ∈ Ioo (f z.1 - ε) (f z.1 + ε)} := by
  rw [definition_9_9_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, ?_⟩
    intro n hn z hz
    obtain ⟨hx, he⟩ := mem_graphOn.mp hz
    change z.2 ∈ Ioo (f z.1 - ε) (f z.1 + ε)
    rw [← he]
    exact (inVerticalSegment ..).mp (hN n hn _ hx)
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn x hx => (inVerticalSegment ..).mpr
      (hN n hn (show (x, F n x) ∈ D.graphOn (F n) from mem_graphOn.mpr ⟨hx, rfl⟩))⟩

abbrev UniformLimitIffGraphsEventuallyLieInEveryBand := p572_l22

theorem figure_9_6 (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) :
    UniformLimitOn F f (Icc 0 1) ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      (Icc (0 : ℝ) 1).graphOn (F n) ⊆
        {z : ℝ × ℝ | z.2 ∈ Ioo (f z.1 - ε) (f z.1 + ε)} :=
  p572_l22 F f (Icc 0 1)

abbrev WholeUnitIntervalGraphBand := figure_9_6

abbrev p573_l08 := Chapter03.p155_l20

abbrev RealCauchyCriterionRecalledForFunctions := p573_l08

/-- Note 244 for Exercise 9.3.15. Values of `limUnder` off `D` are immaterial. -/
theorem note_244 {F : ℕ → ℝ → ℝ} {D : Set ℝ} (h : UniformlyCauchyOn F D) :
    (∀ x ∈ D, CauchySeq (fun n => F n x)) ∧
      PointwiseLimitOn F (fun x => limUnder atTop (fun n => F n x)) D := by
  have hc (x : ℝ) (hx : x ∈ D) : CauchySeq (fun n => F n x) :=
    UniformCauchySeqOn.cauchySeq h hx
  exact ⟨hc, fun x hx => tendsto_nhds_limUnder ((p573_l08 _).mpr (hc x hx))⟩

abbrev UniformlyCauchyGivesPointwiseRealLimitCandidate := @note_244

theorem theorem_9_12 (F : ℕ → ℝ → ℝ) (D : Set ℝ) :
    (∃ f, UniformLimitOn F f D) ↔ UniformlyCauchyOn F D := by
  constructor
  · rintro ⟨f, hf⟩
    exact TendstoUniformlyOn.uniformCauchySeqOn hf
  · intro h
    exact ⟨_, UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto h (note_244 h).2⟩

abbrev UniformCauchyCriterionForRealFunctions := theorem_9_12

theorem exercise_9_3_15 (F : ℕ → ℝ → ℝ) (D : Set ℝ) :
    (∃ f, UniformLimitOn F f D) ↔ UniformlyCauchyOn F D :=
  theorem_9_12 F D

abbrev ProveUniformCauchyCriterion := exercise_9_3_15

private theorem inclusiveBlock (F : ℕ → ℝ → ℝ) (x : ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ j ∈ Finset.Icc m n, F j x =
      FunctionPartialSum F (n + 1) x - FunctionPartialSum F m x := by
  rw [← Finset.Ico_add_one_right_eq_Icc]
  exact Finset.sum_Ico_eq_sub (fun j => F j x) (hmn.trans (Nat.le_succ n))

theorem theorem_9_14 (F : ℕ → ℝ → ℝ) (D : Set ℝ) :
    (∃ f, UniformSeriesOn F f D) ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N,
      ∀ n ≥ m, ∀ x ∈ D, |∑ j ∈ Finset.Icc m n, F j x| < ε := by
  change (∃ f, UniformLimitOn (FunctionPartialSum F) f D) ↔ _
  rw [theorem_9_12, definition_9_11_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    rw [inclusiveBlock F x hn]
    exact hN (n + 1) ((hm.trans hn).trans (Nat.le_succ n)) m hm x hx
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    have bound (m n : ℕ) (hm : N ≤ m) (hmn : m < n) (x : ℝ) (hx : x ∈ D) :
        |FunctionPartialSum F n x - FunctionPartialSum F m x| < ε := by
      cases n with
      | zero => exact (Nat.not_lt_zero m hmn).elim
      | succ k =>
        have hmk := Nat.le_of_lt_succ hmn
        rw [← inclusiveBlock F x hmk]
        exact hN m hm k hmk x hx
    refine ⟨N, fun m hm n hn x hx => ?_⟩
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · rw [abs_sub_comm]
      exact bound m n hm hlt x hx
    · simpa only [sub_self, abs_zero] using hε
    · exact bound n m hn hgt x hx

abbrev UniformSeriesCriterionByInclusiveTails := theorem_9_14

end Bruckner.ElementaryRealAnalysis.Chapter09
