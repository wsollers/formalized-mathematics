import Mathlib.Topology.Instances.Nat
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_1
open Set Filter
open scoped Topology

theorem reciprocalSpaceDiscrete :
    DiscreteTopology (range (fun n : ℕ => (1 : ℝ) / (n + 1))) := by
  let S := range (fun n : ℕ => (1 : ℝ) / (n + 1))
  let index : S → ℕ := fun x => x.property.choose
  have hi (x : S) : 1 / ((index x : ℝ) + 1) = x.val := x.property.choose_spec
  have hn (x : S) : x.val ≠ 0 := by rw [← hi x]; positivity
  have he (x : S) : (index x : ℝ) = x.val⁻¹ - 1 := by
    rw [← hi x, one_div, inv_inv]; ring
  have hc : Continuous index := Nat.isUniformEmbedding_coe_real.isEmbedding.continuous_iff.mpr (by
    change Continuous (fun x : S => (index x : ℝ))
    simp_rw [he]
    exact (continuous_subtype_val.inv₀ hn).sub continuous_const)
  have hj : Function.Injective index := by
    intro x y h
    apply Subtype.ext
    rw [← hi x, ← hi y, h]
  exact DiscreteTopology.of_continuous_injective hc hj
abbrev ReciprocalSpaceDiscrete := reciprocalSpaceDiscrete

theorem alternatingReciprocalMapContinuousNotUniform :
    ∃ f : range (fun n : ℕ => (1 : ℝ) / (n + 1)) → ℝ,
      (∀ n : ℕ, f ⟨1 / ((n : ℝ) + 1), ⟨n, rfl⟩⟩ = if n % 2 = 0 then 1 else 0) ∧
      Continuous f ∧ ¬ UniformContinuous f := by
  let S := range (fun n : ℕ => (1 : ℝ) / (n + 1))
  let s : ℕ → S := fun n => ⟨1 / ((n : ℝ) + 1), ⟨n, rfl⟩⟩
  have hs : Function.Injective s := by
    intro m n h
    have hh := congrArg (fun x : S => x.val⁻¹) h
    simp only [s, one_div, inv_inv] at hh
    exact Nat.cast_injective (add_right_cancel hh : (m : ℝ) = n)
  let index : S → ℕ := fun x => x.property.choose
  have hi (n : ℕ) : index (s n) = n := hs (Subtype.ext (s n).property.choose_spec)
  let f : S → ℝ := fun x => if index x % 2 = 0 then 1 else 0
  have he (n : ℕ) : f (s n) = if n % 2 = 0 then 1 else 0 := by simp only [f, hi]
  letI : DiscreteTopology S := reciprocalSpaceDiscrete
  refine ⟨f, he, continuous_of_discreteTopology, ?_⟩
  intro hf
  have hc : CauchySeq s := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).cauchySeq ε hε
    exact ⟨N, hN⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hf.comp_cauchySeq hc) 1 zero_lt_one
  have h := hN (2 * N) (by omega) (2 * N + 1) (by omega)
  simp only [Function.comp_apply, he] at h
  norm_num [Real.dist_eq] at h
abbrev AlternatingReciprocalMapContinuousNotUniform := alternatingReciprocalMapContinuousNotUniform

end Kaplansky.SetTheoryAndMetricSpaces.Section5_1
