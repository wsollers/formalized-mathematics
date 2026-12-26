import Wilansky.TopologyForAnalysis.Chapter07.Products
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Set Function Filter Topology

def problem_7_4_109_def (a : ℕ → ℝ) (keep : ℕ → Bool) (n : ℕ) :=
  if keep n then a n else 0
abbrev Subseries := problem_7_4_109_def

def subseriesSum (a : ℕ → ℝ) (keep : ℕ → Bool) := ∑' n, Subseries a keep n

theorem problem_7_4_109_continuous {a : ℕ → ℝ} (absolute : Summable fun n => |a n|) :
    Continuous (subseriesSum a) := by
  refine continuous_tsum (f := fun n keep => Subseries a keep n) ?_ absolute ?_
  · intro n
    exact (show Continuous (fun flag : Bool => if flag then a n else 0) from
      continuous_of_discreteTopology).comp (continuous_apply n)
  · intro n keep
    simp only [Subseries, problem_7_4_109_def, Real.norm_eq_abs]
    split <;> simp
abbrev ContinuousChoiceOfSubseriesSum := @problem_7_4_109_continuous

theorem problem_7_4_109 {a : ℕ → ℝ} (absolute : Summable fun n => |a n|) :
    IsClosed (range (subseriesSum a)) :=
  (isCompact_range (problem_7_4_109_continuous absolute)).isClosed
abbrev ClosedSetOfSubseriesSums := @problem_7_4_109

theorem problem_7_4_110 :
    range (subseriesSum (fun n => 2 / (3 : ℝ)^(n+1))) = cantorSet := by
  have digits (keep : ℕ → Bool) :
      subseriesSum (fun n => 2 / (3 : ℝ)^(n+1)) keep =
        Real.ofDigits (fun n => cond (keep n) (2 : Fin 3) 0) := by
    apply tsum_congr
    intro n
    cases selected : keep n <;>
      norm_num [Subseries, problem_7_4_109_def, Real.ofDigitsTerm, selected, div_eq_mul_inv]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨keep,rfl⟩
    rw [digits]
    exact ofDigits_bool_to_fin_three_mem_cantorSet keep
  · intro x member
    let code := cantorSetEquivNatToBool ⟨x,member⟩
    exact ⟨code, (digits code).trans
      (congrArg Subtype.val (cantorSetEquivNatToBool.symm_apply_apply ⟨x,member⟩))⟩
abbrev TernarySubseriesExactlyCantorSet := problem_7_4_110

private def truncateMask (keep : ℕ → Bool) (n i : ℕ) := if i < n then keep i else false

private theorem selectedSummable {a : ℕ → ℝ} (absolute : Summable fun n => |a n|)
    (keep : ℕ → Bool) : Summable (Subseries a keep) :=
  .of_norm_bounded absolute fun n => by
    simp only [Subseries, problem_7_4_109_def, Real.norm_eq_abs]
    split <;> simp

private def atom (n : ℕ) (i : ℕ) := decide (i = n)

theorem problem_7_4_202 (S : Set ℝ) :
    (∃ a : ℕ → ℝ, (Summable fun n => |a n|) ∧ range (subseriesSum a) = S) ↔
      ∃ value : (ℕ → Bool) → ℝ, Continuous value ∧ range value = S ∧
        value (fun _ => false) = 0 ∧ ∀ (keep : ℕ → Bool) n, keep n = false →
          value (update keep n true) = value keep + value (atom n) := by
  constructor
  · rintro ⟨a, absolute, rfl⟩
    refine ⟨subseriesSum a, problem_7_4_109_continuous absolute, rfl, by
      simp [subseriesSum, Subseries, problem_7_4_109_def], ?_⟩
    intro keep n missing
    unfold subseriesSum
    rw [← (selectedSummable absolute keep).tsum_add (selectedSummable absolute (atom n))]
    apply tsum_congr
    intro i
    by_cases same : i = n
    · subst i; simp [Subseries, problem_7_4_109_def, missing, atom]
    · simp [Subseries, problem_7_4_109_def, update_of_ne same, atom, same]
  rintro ⟨value, regular, rfl, zero, add⟩
  let a := fun n => value (atom n)
  have evaluate (keep : ℕ → Bool) (n : ℕ) :
      ∑ k ∈ Finset.range n, Subseries a keep k = value (truncateMask keep n) := by
    induction n with
    | zero =>
      have empty : truncateMask keep 0 = fun _ => false := by
        funext i
        simp [truncateMask]
      rw [Finset.sum_range_zero, empty, zero]
    | succ n previous =>
      rw [Finset.sum_range_succ, previous]
      cases atIndex : keep n with
      | false =>
        have same : truncateMask keep (n+1) = truncateMask keep n := by
          funext i
          by_cases equal : i = n
          · simp [truncateMask, equal, atIndex]
          simp [truncateMask, show i < n+1 ↔ i < n by omega]
        simp [same, Subseries, problem_7_4_109_def, atIndex]
      | true =>
        have step : truncateMask keep (n+1) = update (truncateMask keep n) n true := by
          funext i
          by_cases equal : i = n
          · simp [truncateMask, equal, atIndex]
          simp [truncateMask, update_of_ne equal, show i < n+1 ↔ i < n by omega]
        rw [step, add (truncateMask keep n) n (by simp [truncateMask])]
        simp [a, Subseries, problem_7_4_109_def, atIndex]
  obtain ⟨upper, above⟩ := (isCompact_range regular).bddAbove
  obtain ⟨lower, below⟩ := (isCompact_range regular).bddBelow
  let positive := fun n => decide (0 ≤ a n)
  let negative := fun n => decide (a n < 0)
  have absolute : Summable fun n => |a n| := by
    apply summable_of_sum_range_le (c := upper - lower) (fun n => abs_nonneg _)
    intro n
    have splitTerm (k : ℕ) :
        |a k| = Subseries a positive k - Subseries a negative k := by
      rcases le_or_gt 0 (a k) with nonneg | neg
      · simp [Subseries, problem_7_4_109_def, positive, negative, nonneg,
          not_lt.2 nonneg, abs_of_nonneg nonneg]
      · simp [Subseries, problem_7_4_109_def, positive, negative, neg,
          not_le.2 neg, abs_of_neg neg]
    simp_rw [splitTerm]
    rw [Finset.sum_sub_distrib, evaluate, evaluate]
    exact sub_le_sub (above (mem_range_self _)) (below (mem_range_self _))
  refine ⟨a, absolute, congrArg range ?_⟩
  funext keep
  have converges : Tendsto (truncateMask keep) atTop (𝓝 keep) := by
    apply tendsto_pi_nhds.2
    intro i
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop i] with n later
    simp [truncateMask, later]
  have partialSums := (selectedSummable absolute keep).hasSum.tendsto_sum_nat
  simp_rw [evaluate] at partialSums
  exact tendsto_nhds_unique partialSums ((regular.tendsto keep).comp converges)
abbrev SubseriesSetsViaAdditiveBinaryCubeMaps := problem_7_4_202

end Wilansky.TopologyForAnalysis.Chapter07
