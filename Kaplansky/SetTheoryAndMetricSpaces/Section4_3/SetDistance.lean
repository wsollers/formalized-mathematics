import Kaplansky.SetTheoryAndMetricSpaces.Section4_3.ClosedSets
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_3
open Set Filter
open scoped Topology
universe u

theorem exercise_10 {α : Type u} [MetricSpace α] (A B : Set α) (x : α) :
    ((A ∩ B).Nonempty → setDistance A B = 0) ∧
    (setDistance A {x} = 0 ↔ x ∈ closure A) ∧
    (∃ C D : Set (ℝ × ℝ), IsClosed C ∧ IsClosed D ∧ Disjoint C D ∧ setDistance C D = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, ha, hb⟩
    apply le_antisymm _ bot_le
    exact (iInf_le_of_le a (iInf_le_of_le ha le_rfl)).trans_eq (Metric.infEDist_zero_of_mem hb)
  · have he : setDistance A {x} = Metric.infEDist x A := by
      simp only [setDistance, Metric.infEDist_singleton]
      simp only [Metric.infEDist, edist_comm]
    rw [he, Metric.mem_closure_iff_infEDist_zero]
  · let C : Set (ℝ × ℝ) := {p | p.1 * p.2 = 1}
    let D : Set (ℝ × ℝ) := {p | p.2 = 0}
    refine ⟨C, D, isClosed_eq (continuous_fst.mul continuous_snd) continuous_const,
      isClosed_eq continuous_snd continuous_const, ?_, ?_⟩
    · apply disjoint_left.mpr
      intro p hp hq
      have hp' : p.1 * p.2 = 1 := hp
      have hq' : p.2 = 0 := hq
      simp [hq'] at hp'
    · apply le_antisymm _ bot_le
      have hb (n : ℕ) : setDistance C D ≤ ENNReal.ofReal (1 / ((n : ℝ)+1)) := by
        have hn : (n : ℝ)+1 ≠ 0 := by positivity
        have ha : ((n : ℝ)+1, 1/((n : ℝ)+1)) ∈ C := by
          change ((n : ℝ)+1) * (1/((n : ℝ)+1)) = 1
          exact mul_one_div_cancel hn
        have hb : ((n : ℝ)+1, (0 : ℝ)) ∈ D := rfl
        calc
          setDistance C D ≤ Metric.infEDist ((n : ℝ)+1, 1/((n : ℝ)+1)) D :=
            iInf_le_of_le _ (iInf_le_of_le ha le_rfl)
          _ ≤ edist (((n : ℝ)+1, 1/((n : ℝ)+1)) : ℝ × ℝ) ((n : ℝ)+1, 0) :=
            Metric.infEDist_le_edist_of_mem hb
          _ = ENNReal.ofReal (1 / ((n : ℝ)+1)) := by
            rw [edist_dist, Prod.dist_eq]
            simp [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)+1)]
      have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ)+1))) atTop (nhds 0) := by
        simpa using ENNReal.tendsto_ofReal reciprocalSequence
      exact ge_of_tendsto ht (Eventually.of_forall hb)
abbrev DistanceBetweenSets := @exercise_10

end Kaplansky.SetTheoryAndMetricSpaces.Section4_3
