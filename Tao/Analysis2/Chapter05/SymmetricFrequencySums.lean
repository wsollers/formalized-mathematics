import Tao.Analysis2.Chapter05.Characters
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Passing between sums over the integers and limits over symmetric
frequency bands in §5.5. For nonnegative terms every finite sum is
bounded by the eventual sums over bands containing those frequencies. -/

namespace Tao.Analysis2.Chapter05

open Filter Topology

theorem frequencyBandsExhaust : Tendsto frequencyBand atTop atTop := by
  apply tendsto_atTop.mpr
  intro frequencies
  induction frequencies using Finset.induction_on with
  | empty => exact .of_forall fun _ => Finset.empty_subset _
  | @insert n frequencies _ eventuallyIncluded =>
    filter_upwards [eventuallyIncluded, eventually_ge_atTop n.natAbs] with N subset large
    exact Finset.insert_subset (inFrequencyBand.mpr (by omega)) subset

theorem symmetricHasSum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {a : ℤ → E} {L : E} (sum : HasSum a L) :
    Tendsto (fun N => ∑ n ∈ frequencyBand N, a n) atTop (𝓝 L) :=
  sum.comp frequencyBandsExhaust

theorem symmetricNonnegative {a : ℤ → ℝ} {L : ℝ} (nonnegative : ∀ n, 0 ≤ a n)
    (limit : Tendsto (fun N => ∑ n ∈ frequencyBand N, a n) atTop (𝓝 L)) : HasSum a L := by
  have summable : Summable a := by
    apply summable_of_sum_le (c := L) nonnegative
    intro frequencies
    apply ge_of_tendsto limit
    filter_upwards [tendsto_atTop.mp frequencyBandsExhaust frequencies] with N subset
    exact Finset.sum_le_sum_of_subset_of_nonneg subset fun i _ _ => nonnegative i
  exact (tendsto_nhds_unique (symmetricHasSum summable.hasSum) limit) ▸ summable.hasSum

end Tao.Analysis2.Chapter05
