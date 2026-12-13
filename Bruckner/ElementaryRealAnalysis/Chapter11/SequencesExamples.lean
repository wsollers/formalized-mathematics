import Bruckner.ElementaryRealAnalysis.Chapter11.Sequences
import Bruckner.ElementaryRealAnalysis.Chapter02.ConvergenceExercises
import Bruckner.ElementaryRealAnalysis.Chapter02.LimitAlgebra
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FinCases

/-! Exercises 11.4.7–8, PDF 683. The printed `k` is `j + 1`, including
in the factorial and powers. The indices `2*j + 1` select positions 2, 4, … . -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Filter Topology
open scoped Real

def p683_l13 (j : ℕ) : Rn 3 :=
  let k := (j : ℝ) + 1
  !₂[Real.cos (π / k), Real.sin (π / k), k / (1 + k)]

abbrev ShrinkingAnglesSequence := p683_l13

def p683_l18 (j : ℕ) : Rn 3 :=
  let k := (j : ℝ) + 1
  !₂[Real.cos (π * k), Real.sin (π * k), k / (k + 1)]

abbrev AlternatingAnglesSequence := p683_l18

def p683_l21 (j : ℕ) : Rn 3 :=
  let k := (j : ℝ) + 1
  !₂[Real.exp (-k), 1 / (Nat.factorial (j + 1) : ℝ), k]

abbrev ExponentialFactorialAndCountingSequence := p683_l21

def p683_l23 (j : ℕ) : Rn 3 :=
  let k := (j : ℝ) + 1
  !₂[Real.log k / k, k ^ 2 / (k ^ 2 + 1), (-1 : ℝ) ^ (j + 1)]

abbrev LogarithmQuotientAndAlternatingSignSequence := p683_l23

def p683_l27 (j : ℕ) : Rn 2 :=
  let k := (j : ℝ) + 1
  !₂[Real.sin k / k, k * Real.sin (1 / k)]

abbrev TwoSineScalesSequence := p683_l27

def p683_l30 (j : ℕ) : Rn 2 :=
  let k := (j : ℝ) + 1
  !₂[Real.sqrt (k + 1) - Real.sqrt k, 7]

abbrev RootDifferencesAtHeightSeven := p683_l30

private theorem limitPair {a b : ℕ → ℝ} {x y : ℝ}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y)) :
    Tendsto (fun j => (!₂[a j, b j] : Rn 2)) atTop (𝓝 !₂[x, y]) := by
  apply theorem_11_15.mpr
  intro i
  fin_cases i
  · exact ha
  · exact hb

private theorem limitTriple {a b c : ℕ → ℝ} {x y z : ℝ}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y))
    (hc : Tendsto c atTop (𝓝 z)) :
    Tendsto (fun j => (!₂[a j, b j, c j] : Rn 3)) atTop (𝓝 !₂[x, y, z]) := by
  apply theorem_11_15.mpr
  intro i
  fin_cases i
  · exact ha
  · exact hb
  · exact hc

private theorem countingAtTop :
    Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

private theorem countingRatio :
    Tendsto (fun j : ℕ => ((j : ℝ) + 1) / ((j : ℝ) + 1 + 1)) atTop (𝓝 1) := by
  simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
    (tendsto_natCast_div_add_atTop (1 : ℝ)).comp (tendsto_add_atTop_nat 1)

private theorem countingCosine (j : ℕ) :
    Real.cos (π * ((j : ℝ) + 1)) = (-1 : ℝ) ^ (j + 1) := by
  rw [mul_comm]
  simpa only [Nat.cast_add, Nat.cast_one] using Real.cos_nat_mul_pi (j + 1)

theorem exercise_11_4_7_a : Tendsto p683_l13 atTop (𝓝 !₂[1, 0, 1]) := by
  have hp := countingAtTop.const_div_atTop π
  have hc := (Real.continuous_cos.tendsto 0).comp hp
  have hs := (Real.continuous_sin.tendsto 0).comp hp
  rw [Real.cos_zero] at hc
  rw [Real.sin_zero] at hs
  have hr : Tendsto (fun j : ℕ => ((j : ℝ) + 1) / (1 + ((j : ℝ) + 1))) atTop (𝓝 1) :=
    countingRatio.congr fun j => by rw [add_comm 1 ((j : ℝ) + 1)]
  exact limitTriple hc hs hr

abbrev ShrinkingAnglesConverge := exercise_11_4_7_a

theorem exercise_11_4_7_b : ¬ ∃ x : Rn 3, Tendsto p683_l18 atTop (𝓝 x) := by
  rintro ⟨x, h⟩
  have hc : Tendsto (fun j : ℕ => Real.cos (π * ((j : ℝ) + 1))) atTop (𝓝 (x 0)) :=
    theorem_11_15.mp h 0
  exact Chapter02.exercise_2_4_10 ⟨x 0, hc.congr countingCosine⟩

abbrev AlternatingAnglesDoNotConverge := exercise_11_4_7_b

theorem exercise_11_4_8_c :
    ¬ ∃ x : Rn 3, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (p683_l21 ∘ φ) atTop (𝓝 x) := by
  rintro ⟨x, φ, hφ, h⟩
  exact not_tendsto_nhds_of_tendsto_atTop (countingAtTop.comp hφ.tendsto_atTop) (x 2)
    (theorem_11_15.mp h 2)

abbrev CountingCoordinateRulesOutEveryConvergentSubsequence := exercise_11_4_8_c

theorem exercise_11_4_7_c : ¬ ∃ x : Rn 3, Tendsto p683_l21 atTop (𝓝 x) := by
  rintro ⟨x, h⟩
  exact exercise_11_4_8_c ⟨x, id, strictMono_id, h⟩

abbrev CountingCoordinateRulesOutConvergence := exercise_11_4_7_c

theorem exercise_11_4_7_d : ¬ ∃ x : Rn 3, Tendsto p683_l23 atTop (𝓝 x) := by
  rintro ⟨x, h⟩
  exact Chapter02.exercise_2_4_10 ⟨x 2, theorem_11_15.mp h 2⟩

abbrev AlternatingLastCoordinateRulesOutConvergence := exercise_11_4_7_d

theorem exercise_11_4_7_e : Tendsto p683_l27 atTop (𝓝 !₂[0, 1]) := by
  have hr := countingAtTop.const_div_atTop 1
  have ha : Tendsto (fun j : ℕ => Real.sin ((j : ℝ) + 1) / ((j : ℝ) + 1))
      atTop (𝓝 0) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [Real.dist_eq, sub_zero]
    refine squeeze_zero (fun _ => abs_nonneg _) (fun j => ?_) hr
    rw [abs_div, abs_of_pos (show 0 < (j : ℝ) + 1 by positivity)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  have hb : Tendsto (fun j : ℕ => ((j : ℝ) + 1) * Real.sin (1 / ((j : ℝ) + 1)))
      atTop (𝓝 1) := by
    have hs := (Real.continuous_sinc.tendsto 0).comp hr
    rw [Real.sinc_zero] at hs
    apply hs.congr
    intro j
    change Real.sinc (1 / ((j : ℝ) + 1)) = ((j : ℝ) + 1) * Real.sin (1 / ((j : ℝ) + 1))
    have hn : 1 / ((j : ℝ) + 1) ≠ 0 := by positivity
    rw [Real.sinc_of_ne_zero hn, div_div_eq_mul_div, div_one, mul_comm]
  exact limitPair ha hb

abbrev TwoSineScalesConverge := exercise_11_4_7_e

theorem exercise_11_4_7_f : Tendsto p683_l30 atTop (𝓝 !₂[0, 7]) :=
  limitPair Chapter02.exercise_2_7_8 (tendsto_const_nhds (x := (7 : ℝ)))

abbrev ConsecutiveRootsConvergeAtHeightSeven := exercise_11_4_7_f

private def evenIndex (j : ℕ) : ℕ := 2 * j + 1

private theorem evenStrict : StrictMono evenIndex := by
  intro i j h
  unfold evenIndex
  omega

private theorem evenSign (j : ℕ) : (-1 : ℝ) ^ (evenIndex j + 1) = 1 := by
  unfold evenIndex
  rw [pow_succ, pow_succ, pow_mul]
  norm_num

theorem exercise_11_4_8_a :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (p683_l13 ∘ φ) atTop (𝓝 !₂[1, 0, 1]) :=
  ⟨evenIndex, evenStrict, exercise_11_4_7_a.comp evenStrict.tendsto_atTop⟩

abbrev ShrinkingAnglesHaveAConvergentSubsequence := exercise_11_4_8_a

theorem exercise_11_4_8_b :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (p683_l18 ∘ φ) atTop (𝓝 !₂[1, 0, 1]) := by
  have hc : Tendsto (fun j => Real.cos (π * ((evenIndex j : ℝ) + 1))) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun j => ((countingCosine (evenIndex j)).trans (evenSign j)).symm
  have hs : Tendsto (fun j => Real.sin (π * ((evenIndex j : ℝ) + 1))) atTop (𝓝 0) := by
    apply (tendsto_const_nhds (x := (0 : ℝ))).congr
    intro j
    rw [mul_comm]
    simpa only [Nat.cast_add, Nat.cast_one] using (Real.sin_nat_mul_pi (evenIndex j + 1)).symm
  exact ⟨evenIndex, evenStrict, limitTriple hc hs (countingRatio.comp evenStrict.tendsto_atTop)⟩

abbrev EvenPositionsOfAlternatingAnglesConverge := exercise_11_4_8_b

theorem exercise_11_4_8_d :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (p683_l23 ∘ φ) atTop (𝓝 !₂[0, 1, 1]) := by
  have hl := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp countingAtTop
  have hs : Tendsto (fun j : ℕ => (j + 1) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp (tendsto_add_atTop_nat 1)
  have hr : Tendsto (fun j : ℕ => ((j : ℝ) + 1) ^ 2 / (((j : ℝ) + 1) ^ 2 + 1))
      atTop (𝓝 1) := by
    simpa only [Function.comp_def, Nat.cast_pow, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_div_add_atTop (1 : ℝ)).comp hs
  have he : Tendsto (fun j => (-1 : ℝ) ^ (evenIndex j + 1)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr fun j => (evenSign j).symm
  exact ⟨evenIndex, evenStrict, limitTriple (hl.comp evenStrict.tendsto_atTop)
    (hr.comp evenStrict.tendsto_atTop) he⟩

abbrev EvenPositionsOfLogarithmicTriplesConverge := exercise_11_4_8_d

theorem exercise_11_4_8_e :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (p683_l27 ∘ φ) atTop (𝓝 !₂[0, 1]) :=
  ⟨evenIndex, evenStrict, exercise_11_4_7_e.comp evenStrict.tendsto_atTop⟩

abbrev SineScalesHaveAConvergentSubsequence := exercise_11_4_8_e

theorem exercise_11_4_8_f :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (p683_l30 ∘ φ) atTop (𝓝 !₂[0, 7]) :=
  ⟨evenIndex, evenStrict, exercise_11_4_7_f.comp evenStrict.tendsto_atTop⟩

abbrev RootDifferencesHaveAConvergentSubsequence := exercise_11_4_8_f

end Bruckner.ElementaryRealAnalysis.Chapter11
