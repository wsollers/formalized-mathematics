import Bruckner.ElementaryRealAnalysis.Chapter02.UpperLower
import Mathlib.Order.Filter.AtTopBot.ModEq
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.NormNum

/-! # §2.13 · Sums and products (PDF 115–116) -/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Topology Set ExtremeLimits
noncomputable section

theorem p115_l05 (a b : ℕ → ℝ) (A B : ℝ)
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) :
    Tendsto (fun n => a n + b n) atTop (𝓝 (A + B)) := by
  exact ha.add hb

abbrev SumOfConvergingSequences := p115_l05

theorem exercise_2_13_9 (a b : ℕ → ℝ)
    (ha : BddAbove (range a)) (hb : BddAbove (range b)) :
    seqUpper (fun n => a n + b n) ≤ seqUpper a + seqUpper b := by
  exact EReal.limsup_add_le (u := fun n => (a n : EReal)) (v := fun n => (b n : EReal))
    (f := atTop) (.inr fun h => (p111_l09 b).mp h hb) (.inl fun h => (p111_l09 a).mp h ha)

abbrev UpperLimitSubadditivity := exercise_2_13_9

theorem exercise_2_13_10 (a b : ℕ → ℝ) :
    seqLower a + seqLower b ≤ seqLower (fun n => a n + b n) := by
  exact EReal.le_liminf_add (u := fun n => (a n : EReal)) (v := fun n => (b n : EReal))
    (f := atTop)

abbrev LowerLimitSuperadditivity := exercise_2_13_10

theorem exercise_2_13_11 (a b : ℕ → ℝ) (ha : BddAbove (range a)) (hb : BddAbove (range b))
    (hpa : ∀ n, 0 < a n) (hpb : ∀ n, 0 < b n) :
    seqUpper (fun n => a n * b n) ≤ seqUpper a * seqUpper b := by
  exact EReal.limsup_mul_le (u := fun n => (a n : EReal)) (v := fun n => (b n : EReal))
    (f := atTop) (Eventually.of_forall fun n => EReal.coe_nonneg.mpr (hpa n).le).frequently
    (Eventually.of_forall fun n => EReal.coe_nonneg.mpr (hpb n).le)
    (.inr fun h => (p111_l09 b).mp h hb) (.inl fun h => (p111_l09 a).mp h ha)

abbrev UpperLimitProductBound := exercise_2_13_11

theorem ExtremeLimits.attained {x : ℕ → ℝ} {a b : ℝ}
    (h : ∀ n, a ≤ x n ∧ x n ≤ b) (ha : ∃ᶠ n in atTop, x n = a)
    (hb : ∃ᶠ n in atTop, x n = b) :
    seqUpper x = b ∧ seqLower x = a := by
  exact ⟨le_antisymm (upper_le (Eventually.of_forall fun n => (h n).2))
      (le_upper (hb.mono fun _ hn => hn.ge)),
    le_antisymm (lower_le (ha.mono fun _ hn => hn.le))
      (le_lower (Eventually.of_forall fun n => (h n).1))⟩

private def alternatorA (n : ℕ) : ℝ := if Even n then 1 else 2
private def alternatorB (n : ℕ) : ℝ := if Even n then 2 else 1

private theorem alternator_bounds (n : ℕ) :
    (1 ≤ alternatorA n ∧ alternatorA n ≤ 2) ∧
    (1 ≤ alternatorB n ∧ alternatorB n ≤ 2) := by
  by_cases h : Even n <;> norm_num [alternatorA, alternatorB, h]

private theorem alternator_limits :
    (seqUpper alternatorA = ((2 : ℝ) : EReal) ∧ seqLower alternatorA = ((1 : ℝ) : EReal)) ∧
    (seqUpper alternatorB = ((2 : ℝ) : EReal) ∧ seqLower alternatorB = ((1 : ℝ) : EReal)) := by
  exact ⟨attained (fun n => (alternator_bounds n).1)
      (Nat.frequently_even.mono fun n hn => if_pos hn)
      (Nat.frequently_odd.mono fun n hn => if_neg (Nat.not_even_iff_odd.mpr hn)),
    attained (fun n => (alternator_bounds n).2)
      (Nat.frequently_odd.mono fun n hn => if_neg (Nat.not_even_iff_odd.mpr hn))
      (Nat.frequently_even.mono fun n hn => if_pos hn)⟩

private theorem alternator_sum :
    seqUpper (fun n => alternatorA n + alternatorB n) = ((3 : ℝ) : EReal) ∧
    seqLower (fun n => alternatorA n + alternatorB n) = ((3 : ℝ) : EReal) := by
  apply (theorem_2_48 _ _).mp
  apply tendsto_const_nhds.congr'
  exact Eventually.of_forall fun n => by
    by_cases h : Even n <;> norm_num [alternatorA, alternatorB, h]

theorem exercise_2_13_9_strict :
    ∃ a b : ℕ → ℝ, (∀ n, a n ∈ Icc (1 : ℝ) 2 ∧ b n ∈ Icc (1 : ℝ) 2) ∧
      seqUpper (fun n => a n + b n) < seqUpper a + seqUpper b := by
  refine ⟨alternatorA, alternatorB, alternator_bounds, ?_⟩
  rw [alternator_sum.1, alternator_limits.1.1, alternator_limits.2.1, ← EReal.coe_add,
    EReal.coe_lt_coe_iff]
  norm_num

abbrev StrictUpperLimitSumExample := exercise_2_13_9_strict

theorem exercise_2_13_10_strict :
    ∃ a b : ℕ → ℝ, (∀ n, a n ∈ Icc (1 : ℝ) 2 ∧ b n ∈ Icc (1 : ℝ) 2) ∧
      seqLower a + seqLower b < seqLower (fun n => a n + b n) := by
  refine ⟨alternatorA, alternatorB, alternator_bounds, ?_⟩
  rw [alternator_sum.2, alternator_limits.1.2, alternator_limits.2.2, ← EReal.coe_add,
    EReal.coe_lt_coe_iff]
  norm_num

abbrev StrictLowerLimitSumExample := exercise_2_13_10_strict

theorem exercise_2_13_11_strict :
    ∃ a b : ℕ → ℝ, (∀ n, a n ∈ Icc (1 : ℝ) 2 ∧ b n ∈ Icc (1 : ℝ) 2) ∧
      seqUpper (fun n => a n * b n) < seqUpper a * seqUpper b := by
  refine ⟨alternatorA, alternatorB, alternator_bounds, ?_⟩
  have ht : Tendsto (fun n => alternatorA n * alternatorB n) atTop (𝓝 2) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => by
      by_cases h : Even n <;> norm_num [alternatorA, alternatorB, h]
  rw [((theorem_2_48 _ _).mp ht).1, alternator_limits.1.1, alternator_limits.2.1,
    ← EReal.coe_mul, EReal.coe_lt_coe_iff]
  norm_num

abbrev StrictUpperLimitProductExample := exercise_2_13_11_strict

end
end Bruckner.ElementaryRealAnalysis.Chapter02
