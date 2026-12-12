import Abbott.UnderstandingAnalysis.Chapter02.CauchySequences
import Abbott.UnderstandingAnalysis.Chapter02.FirstSeries

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

def definition_P082L027 (a : ℕ+ → ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ+, ∀ n ≥ N, |a (n+1)-a n| < ε
abbrev PseudoCauchy := definition_P082L027

theorem PseudoCauchyIffIncrementsNull (a : ℕ+ → ℝ) :
    PseudoCauchy a ↔ Tendsto (fun n => a (n+1)-a n) atTop (𝓝 0) := by
  simp only [definition_P082L027,definition_2_2_3,sub_zero]

theorem HarmonicPartialSumIncrement (n : ℕ+) :
    PositivePartialSum (fun n : ℕ+ => 1/(n:ℝ)) (n+1)-
    PositivePartialSum (fun n : ℕ+ => 1/(n:ℝ)) n = 1/((n:ℝ)+1) := by
  simp [PositivePartialSum,Finset.sum_range_succ,Nat.succPNat_coe]

theorem exercise_2_6_5_i :
    PseudoCauchy (PositivePartialSum (fun n : ℕ+ => 1/(n:ℝ))) ∧
    ¬ BoundedSequence (PositivePartialSum (fun n : ℕ+ => 1/(n:ℝ))) := by
  constructor
  · intro ε hε
    obtain ⟨N,hN⟩ := (definition_2_2_3 _ 0).1 PositiveReciprocalTendstoZero ε hε
    refine ⟨N,fun n hn => ?_⟩
    rw [HarmonicPartialSumIncrement,abs_of_pos (by positivity)]
    have hh := hN n hn
    rw [sub_zero,abs_of_pos (by positivity)] at hh
    exact lt_of_le_of_lt
      (one_div_le_one_div_of_le (by positivity) (by linarith : (n:ℝ)≤(n:ℝ)+1)) hh
  · intro hb
    obtain ⟨M,_,hM⟩ := (definition_2_3_1 _).1 hb
    obtain ⟨N,hN⟩ := (tendsto_atTop.1 theorem_P070L182) (M+1) |>.exists
    have hu := (abs_le.mp (hM N)).2
    linarith
abbrev PseudoCauchySequenceCanBeUnbounded := exercise_2_6_5_i

theorem exercise_2_6_5_ii (a b : ℕ+ → ℝ) (ha : PseudoCauchy a) (hb : PseudoCauchy b) :
    PseudoCauchy (fun n => a n+b n) := by
  intro ε hε
  obtain ⟨A,hA⟩ := ha (ε/2) (by positivity)
  obtain ⟨B,hB⟩ := hb (ε/2) (by positivity)
  refine ⟨max A B,fun n hn => ?_⟩
  calc
    |a (n+1)+b (n+1)-(a n+b n)| = |(a (n+1)-a n)+(b (n+1)-b n)| := by congr 1; ring
    _ ≤ |a (n+1)-a n|+|b (n+1)-b n| := abs_add_le _ _
    _ < ε := by linarith [hA n ((le_max_left _ _).trans hn),hB n ((le_max_right _ _).trans hn)]
abbrev SumOfPseudoCauchySequencesIsPseudoCauchy := exercise_2_6_5_ii

end Abbott.UnderstandingAnalysis.Chapter02
