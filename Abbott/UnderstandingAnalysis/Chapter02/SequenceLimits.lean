import Abbott.UnderstandingAnalysis.Chapter02.OpeningSeries
import Mathlib.Data.PNat.Interval

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

abbrev definition_2_2_1 := ℕ+ → ℝ
abbrev RealSequence := definition_2_2_1

theorem definition_2_2_3 (a : ℕ+ → ℝ) (L : ℝ) :
    Tendsto a atTop (𝓝 L) ↔ ∀ ε > 0, ∃ N : ℕ+, ∀ n ≥ N, |a n-L| < ε := by
  simpa only [Real.dist_eq] using (Metric.tendsto_atTop : Tendsto a atTop (𝓝 L) ↔ _)
abbrev SequenceConvergenceEpsilonDefinition := definition_2_2_3

theorem definition_2_2_4 (a ε : ℝ) : Metric.ball a ε = {x | |x-a| < ε} := by
  ext x; simp [Metric.mem_ball,Real.dist_eq]
abbrev EpsilonNeighborhoodIsMetricBall := definition_2_2_4

theorem theorem_P055L021 (a ε : ℝ) : Metric.ball a ε = Set.Ioo (a-ε) (a+ε) := by
  ext x
  simp only [Metric.mem_ball,Real.dist_eq,abs_lt,Set.mem_Ioo]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
abbrev RealEpsilonNeighborhoodIsOpenInterval := theorem_P055L021

theorem definition_2_2_3B (a : ℕ+ → ℝ) (L : ℝ) : Tendsto a atTop (𝓝 L) ↔
    ∀ ε > 0, {n : ℕ+ | a n ∉ Metric.ball L ε}.Finite := by
  rw [definition_2_2_3]
  constructor
  · intro h ε hε
    obtain ⟨N,hN⟩ := h ε hε
    apply (Set.finite_Iio N).subset
    intro n hn
    by_contra hnN
    exact hn (by simpa [Metric.mem_ball,Real.dist_eq] using hN n (le_of_not_gt hnN))
  · intro h ε hε
    obtain ⟨N,hN⟩ := (h ε hε).bddAbove
    refine ⟨N+1,?_⟩
    intro n hn
    by_contra he
    have hm : a n ∉ Metric.ball L ε := by simpa [Metric.mem_ball,Real.dist_eq] using he
    have hle := hN hm
    have hn' : (N:ℕ)+1 ≤ (n:ℕ) := hn
    have hle' : (n:ℕ) ≤ (N:ℕ) := hle
    omega
abbrev ConvergenceMeansFinitelyManyTermsOutsideEachNeighborhood := definition_2_2_3B

theorem PositiveReciprocalTendstoZero : Tendsto (fun n : ℕ+ => (1:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  rw [definition_2_2_3]
  intro ε hε
  obtain ⟨N,hN⟩ := Chapter01.PositiveReciprocalSmall ε hε
  refine ⟨N,?_⟩
  intro n hn
  have hn' : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  simpa [abs_of_pos (show (0:ℝ)<1/(n:ℝ) by positivity)] using
    (one_div_le_one_div_of_le (by positivity) hn').trans_lt hN

theorem theorem_P056L052 (n : ℕ+) (ε : ℝ) (hε : 0<ε) :
    1/Real.sqrt (n:ℝ) < ε ↔ 1/ε^2 < (n:ℝ) := by
  have hn : (0:ℝ)<n := by positivity
  have hs : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hn
  have he : (ε*Real.sqrt (n:ℝ))^2 = ε^2*(n:ℝ) := by rw [mul_pow,Real.sq_sqrt hn.le]
  rw [div_lt_iff₀ hs,div_lt_iff₀ (sq_pos_of_pos hε)]
  have hp : 0<ε*Real.sqrt (n:ℝ) := mul_pos hε hs
  constructor <;> intro h <;> nlinarith [sq_nonneg (ε*Real.sqrt (n:ℝ)-1)]
abbrev ReciprocalSquareRootErrorThreshold := theorem_P056L052

theorem example_2_2_5 : Tendsto (fun n : ℕ+ => 1/Real.sqrt (n:ℝ)) atTop (𝓝 0) := by
  rw [definition_2_2_3]
  intro ε hε
  obtain ⟨N,hN⟩ := Chapter01.theorem_1_4_2_i (1/ε^2)
  refine ⟨N,?_⟩
  intro n hn
  have hn' : (N:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hs := (theorem_P056L052 n ε hε).2 (hN.trans_le hn')
  simpa only [sub_zero,abs_of_pos (show (0:ℝ)<1/Real.sqrt (n:ℝ) by positivity)] using hs
abbrev ReciprocalSquareRootsConvergeToZero := example_2_2_5

theorem theorem_P056L022 :
    1/Real.sqrt (100:ℝ) = 1/10 ∧
    ∀ n : ℕ+, 101 ≤ n → |1/Real.sqrt (n:ℝ)| < 1/10 := by
  have hs : Real.sqrt (100:ℝ) = 10 := by
    convert Real.sqrt_sq_eq_abs (10:ℝ) using 1 <;> norm_num
  refine ⟨by rw [hs],?_⟩
  intro n hn
  rw [abs_of_pos (by positivity),theorem_P056L052 n _ (by norm_num)]
  norm_num
  have h : (101:ℕ) ≤ (n:ℕ) := hn
  omega
abbrev ReciprocalSquareRootOneTenthThreshold := theorem_P056L022

theorem theorem_P056L031 : ∀ n : ℕ+, 2501 ≤ n → |1/Real.sqrt (n:ℝ)| < 1/50 := by
  intro n hn
  rw [abs_of_pos (by positivity),theorem_P056L052 n _ (by norm_num)]
  norm_num
  have h : (2501:ℕ) ≤ (n:ℕ) := hn
  omega
abbrev ReciprocalSquareRootOneFiftiethThreshold := theorem_P056L031

theorem theorem_P058L006 (n : ℕ+) : |((n:ℝ)+1)/(n:ℝ)-1| = 1/(n:ℝ) := by
  have hn : (n:ℝ) ≠ 0 := by positivity
  rw [add_div,div_self hn]
  simp [abs_of_pos (show (0:ℝ)<1/(n:ℝ) by positivity)]
abbrev SuccessorRatioErrorIsReciprocal := theorem_P058L006

theorem example_2_2_6 : Tendsto (fun n : ℕ+ => ((n:ℝ)+1)/(n:ℝ)) atTop (𝓝 1) := by
  rw [definition_2_2_3]
  intro ε hε
  obtain ⟨N,hN⟩ := definition_2_2_3 _ 0 |>.mp PositiveReciprocalTendstoZero ε hε
  refine ⟨N,fun n hn => ?_⟩
  rw [theorem_P058L006]
  simpa [abs_of_pos (show (0:ℝ)<1/(n:ℝ) by positivity)] using hN n hn
abbrev SuccessorRatiosConvergeToOne := example_2_2_6

theorem theorem_2_2_7 (a : ℕ+ → ℝ) (L M : ℝ)
    (hL : Tendsto a atTop (𝓝 L)) (hM : Tendsto a atTop (𝓝 M)) : L=M :=
  tendsto_nhds_unique hL hM
abbrev SequenceLimitUnique := theorem_2_2_7

def definition_2_2_9 (a : ℕ+ → ℝ) : Prop := ¬ ∃ L, Tendsto a atTop (𝓝 L)
abbrev Divergent := definition_2_2_9

theorem theorem_P058L054 (a : ℕ+ → ℝ) (L : ℝ) :
    ¬ Tendsto a atTop (𝓝 L) ↔ ∃ ε>0, ∀ N : ℕ+, ∃ n≥N, ε ≤ |a n-L| := by
  rw [definition_2_2_3]
  push Not
  rfl
abbrev NegationOfSequenceConvergence := theorem_P058L054

end Abbott.UnderstandingAnalysis.Chapter02
