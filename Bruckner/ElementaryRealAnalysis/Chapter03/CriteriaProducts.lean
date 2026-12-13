import Bruckner.ElementaryRealAnalysis.Chapter03.Criteria
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt

/-! Exercises 3.5.1–4. Products here are termwise, not Cauchy products. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset
open scoped Topology

namespace Criteria

theorem product {a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b) :
    Summable (fun k => a k * b k) := by
  have h := ha.abs.mul_of_nonneg hb.abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  have hd : Function.Injective (fun k : ℕ => (k, k)) := fun _ _ h => (Prod.ext_iff.mp h).1
  apply Summable.of_abs
  simpa only [Function.comp_def, abs_mul] using h.comp_injective hd

theorem harmonicSquares :
    Summable (fun k : ℕ => (1 / ((k : ℝ) + 1)) ^ 2) := by
  have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr
    (show 1 < (2 : ℕ) by decide))
  simpa only [Nat.cast_add, Nat.cast_one, div_pow, one_pow] using h

end Criteria

theorem exercise_3_5_1 {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (h : ∃ x, OrderedSum a x) :
    ∃ y, OrderedSum (fun k => a k ^ 2) y := by
  have hs := (Criteria.nonneg (fun k => (ha k).le)).mp h
  apply (Criteria.nonneg (fun k => sq_nonneg (a k))).mpr
  simpa only [sq] using Criteria.product hs hs

abbrev PositiveSeriesHasConvergentSquares := @exercise_3_5_1

theorem exercise_3_5_1_converse :
    ∃ a : ℕ → ℝ, (∀ k, 0 < a k) ∧ (∃ y, OrderedSum (fun k => a k ^ 2) y) ∧
      ¬ ∃ x, OrderedSum a x := by
  exact ⟨fun k => 1 / ((k : ℝ) + 1), fun k => by positivity,
    ⟨_, Criteria.harmonicSquares.hasSum.tendsto_sum_nat⟩, exercise_3_5_7⟩

abbrev ConvergentSquaresDoNotForceConvergence := exercise_3_5_1_converse

theorem exercise_3_5_2 {a : ℕ → ℝ} (ha : ∀ k, 0 < a k) (h : ∃ x, OrderedSum a x) :
    ∃ y, OrderedSum (fun k => √(a k * a (k + 1))) y := by
  have hs := (Criteria.nonneg (fun k => (ha k).le)).mp h
  have ht := hs.add ((summable_nat_add_iff 1).mpr hs)
  apply (Criteria.nonneg (fun k => Real.sqrt_nonneg (a k * a (k + 1)))).mpr
  refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) (fun k => ?_) ht
  apply (Real.sqrt_le_left (add_nonneg (ha k).le (ha (k + 1)).le)).mpr
  nlinarith [mul_pos (ha k) (ha (k + 1)), sq_nonneg (a k), sq_nonneg (a (k + 1))]

abbrev AdjacentGeometricMeansConverge := @exercise_3_5_2

theorem exercise_3_5_2_converse :
    ∃ a : ℕ → ℝ, (∀ k, 0 < a k) ∧ (∃ y, OrderedSum (fun k => √(a k * a (k + 1))) y) ∧
      ¬ ∃ x, OrderedSum a x := by
  let a := fun k : ℕ => if k % 2 = 0 then (1 : ℝ) else ((1 / 2 : ℝ) ^ k) ^ 2
  refine ⟨a, ?_, ?_, ?_⟩
  · intro k
    dsimp [a]
    split <;> positivity
  · have hs : Summable (fun k => √(a k * a (k + 1))) := by
      refine Summable.of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) ?_ summable_geometric_two
      intro k
      by_cases hk : k % 2 = 0
      · simp only [a, if_pos hk, if_neg (show (k + 1) % 2 ≠ 0 by omega), one_mul,
          Real.sqrt_sq (show 0 ≤ (1 / 2 : ℝ) ^ (k + 1) by positivity)]
        rw [pow_succ]
        exact mul_le_of_le_one_right (by positivity) (by norm_num)
      · simp only [a, if_neg hk, if_pos (show (k + 1) % 2 = 0 by omega), mul_one,
          Real.sqrt_sq (show 0 ≤ (1 / 2 : ℝ) ^ k by positivity), le_refl]
    exact ⟨_, hs.hasSum.tendsto_sum_nat⟩
  · rintro ⟨x, hx⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((p149_l27 hx).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
    have hbad : a (2 * N) < 1 := hN _ (by omega)
    simp [a] at hbad

abbrev IsolatedSpikesDefeatAdjacentMeansConverse := exercise_3_5_2_converse

theorem exercise_3_5_3 {a b : ℕ → ℝ} (ha : AbsolutelyConvergent a)
    (hb : AbsolutelyConvergent b) : AbsolutelyConvergent (fun k => a k * b k) := by
  exact (definition_3_15_iff _).mpr (Criteria.product ((definition_3_15_iff a).mp ha)
    ((definition_3_15_iff b).mp hb))

abbrev AbsoluteConvergenceOfTermwiseProducts := @exercise_3_5_3

theorem exercise_3_5_3_converse :
    ∃ a b : ℕ → ℝ, AbsolutelyConvergent (fun k => a k * b k) ∧
      (¬ AbsolutelyConvergent a) ∧ ¬ AbsolutelyConvergent b := by
  let a := fun k : ℕ => 1 / ((k : ℝ) + 1)
  have hd : ¬ AbsolutelyConvergent a := fun h => exercise_3_5_7 (theorem_3_14 h)
  refine ⟨a, a, (definition_3_15_iff _).mpr ?_, hd, hd⟩
  simpa only [a, sq] using Criteria.harmonicSquares

abbrev AbsoluteProductDoesNotControlFactors := exercise_3_5_3_converse

theorem exercise_3_5_4 :
    ∃ a b : ℕ → ℝ, NonabsolutelyConvergent a ∧ NonabsolutelyConvergent b ∧
      ¬ ∃ x, OrderedSum (fun k => a k * b k) x := by
  let u := fun k : ℕ => √(1 / ((k : ℝ) + 1))
  have hu : ∀ k, 0 < u k := by intro k; dsimp [u]; positivity
  have hs (k : ℕ) : u k ^ 2 = 1 / ((k : ℝ) + 1) := Real.sq_sqrt (by positivity)
  have hd : ¬ ∃ x, OrderedSum u x := by
    intro h
    apply exercise_3_5_7
    simpa only [hs] using exercise_3_5_1 hu h
  have hm : Antitone u := by
    intro i j hij
    exact Real.sqrt_le_sqrt
      (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast (show i + 1 ≤ j + 1 by omega)))
  have hz : Tendsto u atTop (𝓝 0) := by
    simpa only [u, Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt
  have ha := Criteria.alternating (fun k => (hu k).le) hm hz hd
  refine ⟨_, _, ha, ha, ?_⟩
  have heq (k : ℕ) : (-1 : ℝ) ^ k * u k * ((-1 : ℝ) ^ k * u k) = 1 / ((k : ℝ) + 1) := by
    rw [← sq, mul_pow, ← pow_mul, mul_comm k 2, pow_mul, neg_sq, one_pow, one_pow, one_mul, hs]
  simpa only [heq] using exercise_3_5_7

abbrev ConditionalFactorsCanHaveDivergentProduct := exercise_3_5_4

end Bruckner.ElementaryRealAnalysis.Chapter03
