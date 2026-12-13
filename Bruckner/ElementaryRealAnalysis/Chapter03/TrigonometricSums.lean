import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exercises 3.2.11–12. Telescope before dividing, then treat singular angles separately. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Finset Filter Real
open scoped Topology

theorem note_39 (θ : ℝ) (n : ℕ) :
    (∑ k ∈ range n, sin (((k : ℝ) + 1) * θ)) * (2 * sin (θ / 2)) =
      cos (θ / 2) - cos ((2 * (n : ℝ) + 1) * θ / 2) := by
  let f := fun k : ℕ => cos ((2 * (k : ℝ) + 1) * θ / 2)
  rw [sum_mul]
  calc
    _ = ∑ k ∈ range n, (f k - f (k + 1)) := by
      refine sum_congr rfl fun k _ => ?_
      dsimp only [f]
      rw [Nat.cast_succ, ← mul_assoc, mul_comm _ (2 : ℝ), two_mul_sin_mul_sin]
      congr 2 <;> ring
    _ = _ := by rw [sum_range_sub']; simp [f]

abbrev SineSumTelescopingIdentity := note_39

theorem exercise_3_2_11 (θ : ℝ) (n : ℕ) (h : sin (θ / 2) ≠ 0) :
    (∑ k ∈ range n, sin (((k : ℝ) + 1) * θ)) =
      (cos (θ / 2) - cos ((2 * (n : ℝ) + 1) * θ / 2)) / (2 * sin (θ / 2)) := by
  exact (eq_div_iff (mul_ne_zero two_ne_zero h)).mpr (note_39 θ n)

abbrev SumOfSines := exercise_3_2_11

private theorem sineMultiplesZero (θ : ℝ) (h : sin θ = 0) (n : ℕ) :
    sin (n * θ) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, sin_add, ih, h]; ring

theorem exercise_3_2_11_limit (θ : ℝ) (n : ℕ) (h : sin (θ / 2) = 0) :
    (∑ k ∈ range n, sin (((k : ℝ) + 1) * θ)) = 0 ∧
    Tendsto (fun t : ℝ => (cos (t / 2) - cos ((2 * (n : ℝ) + 1) * t / 2)) / (2 * sin (t / 2)))
      (𝓝[{t : ℝ | sin (t / 2) ≠ 0}] θ) (𝓝 0) := by
  have hz : sin θ = 0 := by
    calc
      _ = sin (2 * (θ / 2)) := by rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
      _ = 0 := by rw [sin_two_mul, h, mul_zero, zero_mul]
  have hs : (∑ k ∈ range n, sin (((k : ℝ) + 1) * θ)) = 0 := by
    apply sum_eq_zero
    intro k _
    simpa only [Nat.cast_succ] using sineMultiplesZero θ hz (k + 1)
  refine ⟨hs, ?_⟩
  have hc : Continuous (fun t : ℝ => ∑ k ∈ range n, sin (((k : ℝ) + 1) * t)) :=
    continuous_finsetSum _ fun _ _ => continuous_sin.comp (continuous_const.mul continuous_id)
  have ht := hc.continuousWithinAt (x := θ) (s := {t : ℝ | sin (t / 2) ≠ 0})
  have hlim : Tendsto (fun t : ℝ => ∑ k ∈ range n, sin (((k : ℝ) + 1) * t))
      (𝓝[{t : ℝ | sin (t / 2) ≠ 0}] θ) (𝓝 0) := by
    simpa only [hs] using ht.tendsto
  exact hlim.congr' (eventually_mem_nhdsWithin.mono fun t ht' => exercise_3_2_11 t n ht')

abbrev RemovableSineSumSingularity := exercise_3_2_11_limit

theorem exercise_3_2_12_counterexample :
    sin (0 : ℝ) = 0 ∧
    (∑ k ∈ range 1, cos ((2 * (k : ℝ) + 1) * 0)) ≠ sin (2 * 1 * 0) / (2 * sin 0) := by
  norm_num

abbrev ZeroAngleOddCosineObstruction := exercise_3_2_12_counterexample

theorem exercise_3_2_12_corrected (θ : ℝ) (n : ℕ) (h : sin θ ≠ 0) :
    (∑ k ∈ range n, cos ((2 * (k : ℝ) + 1) * θ)) = sin (2 * (n : ℝ) * θ) / (2 * sin θ) := by
  apply (eq_div_iff (mul_ne_zero two_ne_zero h)).mpr
  let f := fun k : ℕ => sin (2 * (k : ℝ) * θ)
  rw [sum_mul]
  calc
    _ = ∑ k ∈ range n, (f (k + 1) - f k) := by
      refine sum_congr rfl fun k _ => ?_
      dsimp only [f]
      rw [Nat.cast_succ, sin_sub_sin,
        show (2 * ((k : ℝ) + 1) * θ - 2 * (k : ℝ) * θ) / 2 = θ by ring,
        show (2 * ((k : ℝ) + 1) * θ + 2 * (k : ℝ) * θ) / 2 = (2 * (k : ℝ) + 1) * θ by ring,
        mul_comm]
    _ = _ := by rw [sum_range_sub]; simp [f]

abbrev OddCosineSum := exercise_3_2_12_corrected

theorem exercise_3_2_12_singular (θ : ℝ) (n : ℕ) (h : sin θ = 0) :
    (∑ k ∈ range n, cos ((2 * (k : ℝ) + 1) * θ)) = n * cos θ := by
  have hc (k : ℕ) : cos ((2 * (k : ℝ) + 1) * θ) = cos θ := by
    rw [add_mul, one_mul, mul_assoc, cos_add, cos_two_mul_eq_one_sub,
      sineMultiplesZero θ h k, h]
    ring
  simp [hc]

abbrev SingularOddCosineSum := exercise_3_2_12_singular

end Bruckner.ElementaryRealAnalysis.Chapter03
