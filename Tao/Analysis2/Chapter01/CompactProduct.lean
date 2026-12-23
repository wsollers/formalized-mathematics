import Mathlib.Topology.Sequences
import Mathlib.Topology.Order

/-! PDF 35, lines 32–35. The metric hypothesis in the comparison with
sequential compactness matters. Tao defers examples in general topology. -/

namespace Tao.Analysis2.Chapter01

open Filter Topology
open scoped Classical

/-- A product of two-point discrete spaces, one for each subset of ℕ.
Each proposed subsequence has a coordinate that alternates forever. -/
theorem p035_l34 : CompactSpace (Set ℕ → Bool) ∧ ¬ SeqCompactSpace (Set ℕ → Bool) := by
  refine ⟨inferInstance, fun hc => ?_⟩
  let u : ℕ → Set ℕ → Bool := fun n S => decide (n ∈ S)
  obtain ⟨x, φ, hφ, hx⟩ := SeqCompactSpace.tendsto_subseq u
  let S := Set.range fun n => φ (2 * n)
  have ht := tendsto_pi_nhds.mp hx S
  have he : ∀ᶠ n in atTop, u (φ n) S = x S := ht ((isOpen_discrete {x S}).mem_nhds rfl)
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  have h₁ : φ (2 * N) ∈ S := ⟨N, rfl⟩
  have h₂ : φ (2 * N + 1) ∉ S := by
    rintro ⟨m, he⟩
    have h : 2 * m = 2 * N + 1 := hφ.injective he
    omega
  have h := (hN (2 * N) (by omega)).trans (hN (2 * N + 1) (by omega)).symm
  simp [u, h₁, h₂] at h

abbrev CompactProductNotSequentiallyCompact := p035_l34

end Tao.Analysis2.Chapter01
