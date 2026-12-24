import Zorich.MathematicalAnalysis2.Chapter10.NormComparison
import Zorich.MathematicalAnalysis2.Chapter10.SequenceNorms
import Zorich.MathematicalAnalysis2.Chapter10.FunctionNorms

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology
open Zorich.MathematicalAnalysis2.Chapter09

variable {K : Type} [RCLike K] {p q : ℝ}

-- PDF 65:13–14. Example 2 uses ℓ for all sequences. Both proposed
-- quantities can fail to be finite there.
theorem exercise_10_1_1_d_obstruction (K : Type) [RCLike K] :
    ∃ x : ℕ → K, ¬ p061_l15 1 x ∧ ¬ BddAbove (range fun i => ‖x i‖) := by
  let x := fun i : ℕ => ((i : ℝ) : K)
  have unbounded : ¬ BddAbove (range fun i => ‖x i‖) := by
    rintro ⟨M,upper⟩
    obtain ⟨i,large⟩ := exists_nat_gt M
    have bound : ‖x i‖ ≤ M := upper (mem_range_self i)
    rw [show x i = ((i : ℝ) : K) from rfl, RCLike.norm_ofReal,
      abs_of_nonneg (Nat.cast_nonneg _)] at bound
    exact large.not_ge bound
  refine ⟨x,fun member => unbounded ?_,unbounded⟩
  exact ⟨formula_10_10 1 x,by rintro _ ⟨i,rfl⟩; exact sequenceCoordinateBound le_rfl member i⟩

abbrev AbsoluteSequences (K : Type) [RCLike K] :=
  ↥(powerSequences K (show (1 : ℝ) ≤ 1 from le_rfl))

def maximumSequenceNorm (x : AbsoluteSequences K) := sSup (range fun i => ‖x.val i‖)

private theorem maximumAttained (x : AbsoluteSequences K) :
    IsGreatest (range fun i => ‖x.val i‖) (maximumSequenceNorm x) := by
  obtain ⟨M,largest,_⟩ := (p061_l30 (x := x.val) le_rfl x.property).1
  unfold maximumSequenceNorm
  rw [largest.csSup_eq]
  exact largest

private theorem maximumSequenceAxioms (K : Type) [RCLike K] :
    definition_10_1_1 K (maximumSequenceNorm (K := K)) := by
  have lower (x : AbsoluteSequences K) (i : ℕ) :
      ‖x.val i‖ ≤ maximumSequenceNorm x := (maximumAttained x).2 (mem_range_self i)
  refine ⟨fun x => ?_, fun c x => ?_, fun x y => ?_⟩
  · constructor
    · intro zero
      apply Subtype.ext
      funext i
      exact norm_eq_zero.mp (le_antisymm ((lower x i).trans_eq zero) (norm_nonneg _))
    rintro rfl
    obtain ⟨i,e⟩ := (maximumAttained (0 : AbsoluteSequences K)).1
    exact e.symm.trans (norm_zero (E := K))
  · obtain ⟨i,hi⟩ := (maximumAttained (c • x)).1
    obtain ⟨j,hj⟩ := (maximumAttained x).1
    have atIndex (k : ℕ) : ‖(c • x : AbsoluteSequences K).val k‖ = ‖c‖ * ‖x.val k‖ :=
      norm_mul _ _
    apply le_antisymm
    · rw [← hi]
      exact (atIndex i).trans_le (mul_le_mul_of_nonneg_left (lower x i) (norm_nonneg _))
    rw [← hj, ← atIndex]
    exact lower _ j
  obtain ⟨i,hi⟩ := (maximumAttained (x+y)).1
  rw [← hi]
  exact (norm_add_le (x.val i) (y.val i)).trans (add_le_add (lower x i) (lower y i))

-- Restrict to the common domain ℓ¹. A block of n ones has sum norm
-- n and maximum norm at most one, contradicting any fixed lower ratio.
theorem exercise_10_1_1_d_corrected (K : Type) [RCLike K] :
    definition_10_1_1 K (fun x : AbsoluteSequences K => formula_10_10 1 x.val) ∧
    definition_10_1_1 K (maximumSequenceNorm (K := K)) ∧
    ¬ ∃ M > 0, ∃ L > 0, ∀ x : AbsoluteSequences K,
      M * formula_10_10 1 x.val ≤ maximumSequenceNorm x ∧
      maximumSequenceNorm x ≤ L * formula_10_10 1 x.val := by
  refine ⟨example_10_1_7 K le_rfl, maximumSequenceAxioms K, ?_⟩
  rintro ⟨M,positive,L,_,compare⟩
  obtain ⟨n,large⟩ := exists_nat_gt (1/M)
  let block := fun i : ℕ => if i < n then (1 : K) else 0
  have tail (i : ℕ) (late : i ∉ Finset.range n) : ‖block i‖^(1 : ℝ) = 0 := by
    simp only [Finset.mem_range] at late
    simp [block,late]
  let x : AbsoluteSequences K := ⟨block,summable_of_ne_finset_zero tail⟩
  have total : formula_10_10 1 x.val = n := by
    change (∑' i, ‖block i‖^(1 : ℝ))^(1/(1:ℝ)) = _
    rw [tsum_eq_sum tail]
    simp only [Real.rpow_one, div_one]
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))
      (fun i hi => by simp [block,Finset.mem_range.mp hi])]
    simp
  obtain ⟨i,hi⟩ := (maximumAttained x).1
  have bound : maximumSequenceNorm x ≤ 1 := by
    rw [← hi]
    change ‖block i‖ ≤ 1
    unfold block
    split <;> simp
  have impossible := (compare x).1.trans bound
  rw [total] at impossible
  exact (div_lt_iff₀' positive).mp large |>.not_ge impossible

-- PDF 65:15–19. The earlier examples supplied the proofs of
-- the monotonicity, limit and completeness assertions.
theorem exercise_10_1_2_a {n : ℕ} (hp : 1 ≤ p) (order : p ≤ q) (x : Fin n → ℝ) :
    formula_10_4 q x ≤ formula_10_4 p x := formula_10_5 hp order x

theorem exercise_10_1_2_b {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    Tendsto (fun r : ℝ => formula_10_4 r x) atTop (𝓝 (formula_10_7 x)) := formula_10_6 hn x

theorem exercise_10_1_2_c {a b : ℝ} (ab : a < b) (f : ScalarCurve K a b) :
    Tendsto (fun r => formula_10_12 r f) atTop (𝓝 (formula_10_11 f)) := p061_l49 ab f

theorem exercise_10_1_3_a (K : Type) [RCLike K] (hp : 1 ≤ p) :
    definition_10_1_4 (example_10_1_7 K hp) := p061_l31 K hp

abbrev UnboundedSequenceObstruction := @exercise_10_1_1_d_obstruction
abbrev InequivalentSequenceNorms := @exercise_10_1_1_d_corrected
abbrev CoordinateNormMonotonicity := @exercise_10_1_2_a
abbrev CoordinateNormLimit := @exercise_10_1_2_b
abbrev IntegralNormLimit := @exercise_10_1_2_c
abbrev SequenceSpaceCompleteness := @exercise_10_1_3_a

end
end Zorich.MathematicalAnalysis2.Chapter10
