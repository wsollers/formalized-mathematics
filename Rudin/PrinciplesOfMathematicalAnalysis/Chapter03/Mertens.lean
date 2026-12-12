import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.ConditionalProduct
import Mathlib.Analysis.Normed.Group.Tannery
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology

theorem theorem_3_50_partial_sum (a b : ℕ → ℂ) (n : ℕ) :
    ∑ i ∈ Finset.range n, definition_3_48 a b i =
      ∑ k ∈ Finset.range n, a k*(∑ j ∈ Finset.range (n-k), b j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,Finset.sum_range_succ]
    have he : (∑ k ∈ Finset.range n, a k*(∑ j ∈ Finset.range (n+1-k), b j)) =
        (∑ k ∈ Finset.range n, a k*(∑ j ∈ Finset.range (n-k), b j)) +
        ∑ k ∈ Finset.range n, a k*b (n-k) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [show n+1-k=(n-k)+1 by omega,Finset.sum_range_succ,mul_add]
    rw [he]
    simp only [definition_3_48,Finset.sum_range_succ,Nat.add_sub_cancel_left,
      Nat.sub_self]
    ring
abbrev CauchyProductTriangularPartialSumIdentity := @theorem_3_50_partial_sum


theorem theorem_3_50 (a b : ℕ → ℂ) (A B : ℂ)
    (ha : definition_3_21 a A) (hb : definition_3_21 b B) (hab : absolute_convergence a) :
    definition_3_21 (definition_3_48 a b) (A*B) := by
  have han : Summable (fun n => ‖a n‖) :=
    (helper_nonnegative_series_iff _ (fun n => norm_nonneg _)).mp hab
  have has := han.of_norm
  have hAs : (∑' n, a n)=A := tendsto_nhds_unique has.hasSum.tendsto_sum_nat
    ((helper_series_limit_iff _ _).mp ha)
  have hb' := (helper_series_limit_iff _ _).mp hb
  have hbounded := (Chapter02.helper_bounded_iff _).mp (theorem_3_2c _ ⟨B,hb⟩)
  obtain ⟨M,hM⟩ := hbounded.exists_norm_le
  have ht : Tendsto (fun n => ∑' k, a k*(∑ j ∈ Finset.range (n-k), b j)) atTop
      (𝓝 (∑' k, a k*B)) := by
    apply tendsto_tsum_of_dominated_convergence (han.mul_right M)
    · intro k
      exact (hb'.comp (tendsto_sub_atTop_nat k)).const_mul (a k)
    · exact Eventually.of_forall (fun n k => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hM _ ⟨n-k,rfl⟩) (norm_nonneg _))
  have he (n : ℕ) : (∑' k, a k*(∑ j ∈ Finset.range (n-k), b j)) =
      ∑ i ∈ Finset.range n, definition_3_48 a b i := by
    rw [theorem_3_50_partial_sum]
    apply tsum_eq_sum
    intro k hk
    have hn : n ≤ k := by simpa only [Finset.mem_range,not_lt] using hk
    simp [Nat.sub_eq_zero_of_le hn]
  rw [has.tsum_mul_right,hAs] at ht
  apply (helper_series_limit_iff _ _).mpr
  simpa only [he] using ht
abbrev MertensTheoremOneAbsolutelyConvergentFactor := @theorem_3_50

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03

