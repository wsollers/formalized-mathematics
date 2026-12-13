import Bruckner.ElementaryRealAnalysis.Chapter10.RadiusExercises
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! §10.2, Exercise 14. Normalize each of the `α` new factorial factors
by `n + 1`; the remaining real power decides the three cases. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter
open scoped Topology ENNReal

private def normalizedBlock (m j n : ℕ) : ℝ :=
  ((m * n).factorial : ℝ) * ((n : ℝ) + 1) ^ j / ((m * n + j).factorial : ℝ)

private theorem blockLimit (m : ℕ) (hm : 0 < m) (j : ℕ) :
    Tendsto (normalizedBlock m j) atTop (𝓝 (((m : ℝ) ^ j)⁻¹)) := by
  induction j with
  | zero =>
    rw [pow_zero, inv_one]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    have hf : 0 < ((m * n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    simp [normalizedBlock, hf.ne']
  | succ j ih =>
    have ht : Tendsto (fun n : ℕ => ((m * n + j + 1 : ℕ) : ℝ) / ((n : ℝ) + 1))
        atTop (𝓝 (m : ℝ)) := by
      have h := ((tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul (m : ℝ)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((j : ℝ) + 1))
      rw [mul_one, mul_zero, add_zero] at h
      refine h.congr' (Eventually.of_forall fun n => ?_)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      ring
    rw [pow_succ, mul_inv]
    refine (ih.mul (ht.inv₀ (Nat.cast_ne_zero.mpr hm.ne'))).congr'
      (Eventually.of_forall fun n => ?_)
    unfold normalizedBlock
    rw [← Nat.add_assoc (m * n) j 1, Nat.factorial_succ (m * n + j), Nat.cast_mul,
      pow_succ, inv_div]
    simp only [div_eq_mul_inv, mul_inv]
    ring

private theorem factorialReverseRatio (m : ℕ) (β : ℝ) :
    let a := fun n : ℕ => ((m * n).factorial : ℝ) / (n.factorial : ℝ) ^ β
    (fun n => |a n / a (n + 1)|) =
      fun n => normalizedBlock m m n * ((n : ℝ) + 1) ^ (β - (m : ℝ)) := by
  intro a
  have hf (n : ℕ) : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hp (n : ℕ) : 0 < a n := div_pos (hf _) (Real.rpow_pos_of_pos (hf _) β)
  funext n
  have hn : 0 < (n : ℝ) + 1 := by positivity
  rw [abs_of_pos (div_pos (hp n) (hp (n + 1)))]
  unfold a normalizedBlock
  rw [Nat.mul_succ, Nat.factorial_succ n, Nat.cast_mul, Nat.cast_succ,
    Real.mul_rpow hn.le (hf n).le, Real.rpow_sub hn, Real.rpow_natCast]
  field_simp [(Real.rpow_pos_of_pos (hf n) β).ne', (Real.rpow_pos_of_pos hn β).ne',
    (hf (m * n + m)).ne', hn.ne'] <;> ring

theorem exercise_10_2_14 (α : ℕ) (β : ℝ) (hα : 0 < α) (_hβ : 0 < β) :
    SeriesRadius (fun n => ((α * n).factorial : ℝ) / (n.factorial : ℝ) ^ β) =
      if β < (α : ℝ) then 0 else if (α : ℝ) < β then ⊤
      else ENNReal.ofReal (((α : ℝ) ^ α)⁻¹) := by
  let a := fun n : ℕ => ((α * n).factorial : ℝ) / (n.factorial : ℝ) ^ β
  have hf (n : ℕ) : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ha : ∀ᶠ n in atTop, a n ≠ 0 := Eventually.of_forall fun n =>
    (div_pos (hf (α * n)) (Real.rpow_pos_of_pos (hf n) β)).ne'
  have he : (fun n => |a n / a (n + 1)|) =
      fun n => normalizedBlock α α n * ((n : ℝ) + 1) ^ (β - (α : ℝ)) :=
    factorialReverseRatio α β
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_succ] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hb := blockLimit α hα α
  rcases lt_trichotomy β (α : ℝ) with h | h | h
  · rw [if_pos h]
    refine ((exercise_10_2_2 a ha).1 0 ?_).trans ENNReal.ofReal_zero
    rw [he, ← neg_sub (α : ℝ) β]
    simpa only [Function.comp_def, mul_zero] using
      hb.mul ((tendsto_rpow_neg_atTop (sub_pos.mpr h)).comp ht)
  · rw [if_neg h.not_lt, if_neg h.symm.not_lt]
    apply (exercise_10_2_2 a ha).1
    rw [he, h, sub_self]
    simpa only [Real.rpow_zero, mul_one] using hb
  · rw [if_neg h.not_gt, if_pos h]
    apply (exercise_10_2_2 a ha).2
    rw [he]
    have hp : 0 < ((α : ℝ) ^ α)⁻¹ := inv_pos.mpr (pow_pos (Nat.cast_pos.mpr hα) _)
    exact hb.pos_mul_atTop hp ((tendsto_rpow_atTop (sub_pos.mpr h)).comp ht)

abbrev FactorialPowerQuotientRadiusTrichotomy := exercise_10_2_14

end Bruckner.ElementaryRealAnalysis.Chapter10
