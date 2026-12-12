import Abbott.UnderstandingAnalysis.Chapter02.SeriesAlgebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem exercise_2_7_2_a : ConvergentSeries (fun n : ℕ+ => 1/((2:ℝ)^(n:ℕ)+(n:ℝ))) := by
  apply theorem_2_7_4_i _ (fun n : ℕ+ => 1/(2:ℝ)^(n:ℕ)) (fun n => by positivity)
  · intro n
    exact one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right (by positivity))
  · exact SummableConvergentSeries _ ReciprocalPowersTwoSummable
abbrev ExponentialPlusLinearDenominatorSeriesConverges := exercise_2_7_2_a

theorem exercise_2_7_2_b : AbsolutelyConvergentSeries (fun n : ℕ+ => Real.sin (n:ℝ)/(n:ℝ)^2) := by
  apply theorem_2_7_4_i _ (fun n : ℕ+ => 1/(n:ℝ)^2) (fun n => abs_nonneg _)
  · intro n
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ)<(n:ℝ)^2)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  · obtain ⟨L,_,hL⟩ := example_2_4_4
    exact ⟨L,hL⟩
abbrev SineOverSquaresSeriesConvergesAbsolutely := exercise_2_7_2_b

theorem exercise_2_7_2_c : ¬ ConvergentSeries
    (AlternatingTerm (fun n : ℕ+ => ((n:ℝ)+1)/(2*(n:ℝ)))) := by
  intro h
  obtain ⟨N,hN⟩ := (definition_2_2_3 _ 0).1 (theorem_2_7_3 _ h) (1/4) (by norm_num)
  have hh := hN N le_rfl
  rw [sub_zero,AlternatingTermAbs,abs_of_pos (by positivity)] at hh
  have hp : (0:ℝ)<2*(N:ℝ) := by positivity
  have hl : (1/2:ℝ)≤((N:ℝ)+1)/(2*(N:ℝ)) := (le_div_iff₀ hp).2 (by linarith)
  linarith
abbrev AlternatingTermsWithNonzeroAmplitudeDivergeAsASeries := exercise_2_7_2_c

noncomputable def TwoPlusOneNegative (n : ℕ+) : ℝ :=
  if (n:ℕ)%3=0 then -1/(n:ℝ) else 1/(n:ℝ)

theorem ThreeTermBlockFormula (n : ℕ+) : ConsecutiveBlockSum TwoPlusOneNegative (fun k => 3*k) n =
    1/(3*(n.natPred:ℝ)+1)+1/(3*(n.natPred:ℝ)+2)-1/(3*(n.natPred:ℝ)+3) := by
  unfold ConsecutiveBlockSum
  rw [Finset.sum_Ico_eq_sum_range]
  have he : 3*(n.natPred+1)-3*n.natPred=3 := by omega
  rw [he]
  norm_num [Finset.sum_range_succ,TwoPlusOneNegative,Nat.succPNat_coe,Nat.add_mod,Nat.mul_mod]
  ring

theorem exercise_2_7_2_d : ¬ ConvergentSeries TwoPlusOneNegative := by
  rintro ⟨L,hL⟩
  have hs : StrictMono (fun k : ℕ => 3*k) := fun i j h => by dsimp; omega
  have hb : ConvergentSeries (ConsecutiveBlockSum TwoPlusOneNegative (fun k => 3*k)) :=
    ⟨L,exercise_2_5_3_a _ _ hs rfl L hL⟩
  apply ScaledHarmonicDivergent (1/3) (by norm_num)
  apply theorem_2_7_4_i _ _ (fun n => by positivity) _ hb
  intro n
  rw [ThreeTermBlockFormula]
  have hn : (n:ℝ)=(n.natPred:ℝ)+1 := by exact_mod_cast n.natPred_add_one.symm
  have h1 : 1/(3*(n.natPred:ℝ)+3)≤1/(3*(n.natPred:ℝ)+1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : 1/(3*(n.natPred:ℝ)+3)≤1/(3*(n.natPred:ℝ)+2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have he : (1/3)/(n:ℝ)=1/(3*(n.natPred:ℝ)+3) := by
    rw [hn]
    have hneq : (n.natPred:ℝ)+1≠0 := by positivity
    have hneq' : 3*(n.natPred:ℝ)+3≠0 := by positivity
    field_simp
  rw [he]
  linarith
abbrev TwoPositiveOneNegativeHarmonicPatternDiverges := exercise_2_7_2_d

noncomputable def OddHarmonicEvenSquares (n : ℕ+) : ℝ :=
  if (n:ℕ)%2=0 then -1/(n:ℝ)^2 else 1/(n:ℝ)

theorem MixedPairBlockFormula (n : ℕ+) : ConsecutiveBlockSum OddHarmonicEvenSquares (fun k => 2*k) n =
    1/(2*(n.natPred:ℝ)+1)-1/(2*(n.natPred:ℝ)+2)^2 := by
  unfold ConsecutiveBlockSum
  rw [Finset.sum_Ico_eq_sum_range]
  have he : 2*(n.natPred+1)-2*n.natPred=2 := by omega
  rw [he]
  norm_num [Finset.sum_range_succ,OddHarmonicEvenSquares,Nat.succPNat_coe,Nat.add_mod,Nat.mul_mod]
  ring

theorem exercise_2_7_2_e : ¬ ConvergentSeries OddHarmonicEvenSquares := by
  rintro ⟨L,hL⟩
  have hs : StrictMono (fun k : ℕ => 2*k) := fun i j h => by dsimp; omega
  have hb : ConvergentSeries (ConsecutiveBlockSum OddHarmonicEvenSquares (fun k => 2*k)) :=
    ⟨L,exercise_2_5_3_a _ _ hs rfl L hL⟩
  apply ScaledHarmonicDivergent (1/4) (by norm_num)
  apply theorem_2_7_4_i _ _ (fun n => by positivity) _ hb
  intro n
  rw [MixedPairBlockFormula]
  have hn : (n:ℝ)=(n.natPred:ℝ)+1 := by exact_mod_cast n.natPred_add_one.symm
  have h1 : 1/(2*(n.natPred:ℝ)+2)≤1/(2*(n.natPred:ℝ)+1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h2 : (1/4)/(n:ℝ)≤1/(2*(n.natPred:ℝ)+2)-1/(2*(n.natPred:ℝ)+2)^2 := by
    rw [hn]
    have hp : (0:ℝ)<(n.natPred:ℝ)+1 := by positivity
    have he : 2*(n.natPred:ℝ)+2=2*((n.natPred:ℝ)+1) := by ring
    rw [he]
    field_simp
    nlinarith [show (0:ℝ)≤(n.natPred:ℝ) by positivity]
  linarith
abbrev OddHarmonicWithEvenReciprocalSquaresDiverges := exercise_2_7_2_e

end Abbott.UnderstandingAnalysis.Chapter02
