import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.RiemannEnumeration
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology

theorem theorem_3_55 {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (a : ℕ → E) (s : E) (ha : absolute_convergence a) (hs : definition_3_21 a s)
    (e : Equiv.Perm ℕ) :
    absolute_convergence (definition_3_52 a e) ∧ definition_3_21 (definition_3_52 a e) s := by
  have hn : Summable (fun n => ‖a n‖) :=
    (helper_nonnegative_series_iff _ (fun n => norm_nonneg _)).mp ha
  have hsum := hn.of_norm.hasSum
  have heq : (∑' n,a n)=s := tendsto_nhds_unique hsum.tendsto_sum_nat
    ((helper_series_limit_iff _ _).mp hs)
  rw [heq] at hsum
  constructor
  · apply (helper_nonnegative_series_iff _ (fun n => norm_nonneg _)).mpr
    exact e.summable_iff.mpr hn
  · apply (helper_series_limit_iff _ _).mpr
    exact (e.hasSum_iff.mpr hsum).tendsto_sum_nat
abbrev AbsolutelyConvergentRearrangementsHaveSameSum := @theorem_3_55

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
