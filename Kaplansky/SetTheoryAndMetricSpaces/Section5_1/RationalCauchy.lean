import Mathlib.Topology.Instances.Rat
import Mathlib.Topology.Sequences
import Mathlib.NumberTheory.Real.Irrational

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_1
open Set Filter
open scoped Topology

theorem rationalCauchyNoLimit : ∃ s : ℕ → ℚ, CauchySeq s ∧
    Tendsto (fun n => (s n : ℝ)) atTop (nhds (Real.sqrt 2)) ∧
    ¬ ∃ q, Tendsto s atTop (nhds q) := by
  obtain ⟨t, ht, hlim⟩ := mem_closure_iff_seq_limit.mp (Rat.denseRange_cast (Real.sqrt 2))
  choose s hs using ht
  have he : t = fun n => (s n : ℝ) := funext fun n => (hs n).symm
  subst t
  have hc : CauchySeq s := Metric.cauchySeq_iff.mpr fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
    exact ⟨N, fun m hm n hn => by simpa only [Rat.dist_cast] using hN m hm n hn⟩
  refine ⟨s, hc, hlim, ?_⟩
  rintro ⟨q, hq⟩
  exact irrational_sqrt_two.ne_rat q (tendsto_nhds_unique hlim (Rat.continuous_coe_real.tendsto q |>.comp hq))
abbrev RationalCauchyNoLimit := rationalCauchyNoLimit

end Kaplansky.SetTheoryAndMetricSpaces.Section5_1
