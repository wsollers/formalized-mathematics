import Mathlib.SetTheory.Ordinal.Topology
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences
import Mathlib.Order.WellQuasiOrder
import Mathlib.Topology.Order

namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix3
open Set Filter Topology

theorem compactnessPropertiesDistinct :
    (CompactSpace (Set ℕ → Bool) ∧ ¬ IsSeqCompact (univ : Set (Set ℕ → Bool))) ∧
    (IsSeqCompact (univ : Set Ordinal.{0}) ∧ ¬ CompactSpace Ordinal.{0}) := by
  classical
  constructor
  · refine ⟨inferInstance,?_⟩
    intro hc
    let u : ℕ → Set ℕ → Bool := fun n S => decide (n ∈ S)
    obtain ⟨x,_,φ,hφ,hlim⟩ := hc (fun n => mem_univ (u n))
    let S : Set ℕ := Set.range (fun n => φ (2*n))
    have ht : Tendsto (fun n => u (φ n) S) atTop (𝓝 (x S)) :=
      (continuous_apply S).continuousAt.tendsto.comp hlim
    have hev : ∀ᶠ n in atTop, u (φ n) S = x S := ht (isOpen_discrete {x S} |>.mem_nhds rfl)
    obtain ⟨N,hN⟩ := eventually_atTop.mp hev
    have heven : u (φ (2*N)) S = true := by
      simp only [u, decide_eq_true_eq]
      exact mem_range_self N
    have hodd : u (φ (2*N+1)) S = false := by
      simp only [u, decide_eq_false_iff_not]
      rintro ⟨k,hk⟩
      have := hφ.injective hk
      omega
    have h1 := hN (2*N) (by omega)
    have h2 := hN (2*N+1) (by omega)
    rw [heven] at h1
    rw [hodd] at h2
    exact Bool.noConfusion (h1.trans h2.symm)
  · constructor
    · intro u _
      obtain ⟨φ,hφ⟩ := wellQuasiOrdered_le.exists_monotone_subseq u
      refine ⟨⨆ n, u (φ n),mem_univ _,φ,φ.strictMono,?_⟩
      exact tendsto_atTop_ciSup hφ Ordinal.bddAbove_of_small
    · intro hc
      letI := hc
      have hb : BddAbove (univ : Set Ordinal.{0}) := isCompact_univ.bddAbove
      obtain ⟨o,ho⟩ := hb
      exact (not_le_of_gt (Order.lt_succ o)) (ho (mem_univ (Order.succ o)))
abbrev CompactnessPropertiesDistinct := compactnessPropertiesDistinct
end Kaplansky.SetTheoryAndMetricSpaces.Appendix3


