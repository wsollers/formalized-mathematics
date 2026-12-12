import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.ExercisesNewton
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.ExercisesBaire
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology Set
open scoped ENNReal
set_option autoImplicit false

theorem exercise_3_20 {X : Type*} [MetricSpace X] (u : ℕ → X) (p : X)
    (hu : definition_3_8 u) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hsub : definition_3_1 (u ∘ φ) p) : definition_3_1 u p := by
  exact (helper_limit_iff _ _).mpr (tendsto_nhds_of_cauchySeq_of_subseq
    ((helper_cauchy_iff _).mp hu) hφ.tendsto_atTop ((helper_limit_iff _ _).mp hsub))
abbrev CauchySequenceWithConvergentSubsequenceConverges := @exercise_3_20

theorem exercise_3_21 {X : Type*} [MetricSpace X] [CompleteSpace X] (E : ℕ → Set X)
    (hclosed : ∀ n,IsClosed (E n)) (hne : ∀ n,(E n).Nonempty) (hn : Antitone E)
    (hd : Tendsto (fun n => definition_3_9 (E n)) atTop (𝓝 0)) :
    ∃ p,(⋂ n,E n)={p} := by
  classical
  choose u hu using hne
  have hc : CauchySeq u := by
    apply EMetric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hδε⟩ := exists_between hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp hd) δ hδ)
    refine ⟨N,fun m hm n hn' => lt_of_le_of_lt ?_ hδε⟩
    have hdist := Metric.edist_le_ediam_of_mem (hn hm (hu m)) (hn hn' (hu n))
    exact hdist.trans (by simpa only [helper_diameter_eq] using hN N le_rfl)
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hc
  have hmem : p ∈ ⋂ n,E n := by
    apply mem_iInter.mpr
    intro n
    apply (hclosed n).mem_of_tendsto hp
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hn hm (hu m)
  refine ⟨p,Subset.antisymm ?_ (singleton_subset_iff.mpr hmem)⟩
  intro q hq
  apply mem_singleton_iff.mpr
  apply edist_eq_zero.mp
  apply le_antisymm _ bot_le
  apply ge_of_tendsto' hd
  intro n
  rw [helper_diameter_eq]
  exact Metric.edist_le_ediam_of_mem (mem_iInter.mp hq n) (mem_iInter.mp hmem n)
abbrev NestedClosedSetsWithVanishingDiametersHaveSingletonIntersection := @exercise_3_21

theorem exercise_3_22 {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (G : ℕ → Set X) (ho : ∀ n,Chapter02.definition_2_18f (G n))
    (hd : ∀ n,Chapter02.definition_2_18j (G n)) :
    Chapter02.definition_2_18j (⋂ n,G n) ∧ (⋂ n,G n).Nonempty := by
  have h := dense_iInter_of_isOpen_nat (fun n => (Chapter02.helper_open_iff _).mp (ho n))
    (fun n => (Chapter02.helper_dense_iff _).mp (hd n))
  exact ⟨(Chapter02.helper_dense_iff _).mpr h,h.nonempty⟩
abbrev BaireTheoremForNonemptyCompleteMetricSpaces := @exercise_3_22

theorem exercise_3_23_triangle {X : Type*} [MetricSpace X] (u v : ℕ → X) (m n : ℕ) :
    dist (u n) (v n) ≤ dist (u n) (u m)+dist (u m) (v m)+dist (v m) (v n) :=
  (dist_triangle (u n) (u m) (v n)).trans (by linarith [dist_triangle (u m) (v m) (v n)])
abbrev ThreeTermBoundForDistancesBetweenTwoSequences := @exercise_3_23_triangle

theorem exercise_3_23_difference {X : Type*} [MetricSpace X] (u v : ℕ → X) (m n : ℕ) :
    |dist (u n) (v n)-dist (u m) (v m)| ≤ dist (u n) (u m)+dist (v n) (v m) := by
  have h1 := exercise_3_23_triangle u v m n
  have h2 := exercise_3_23_triangle u v n m
  rw [dist_comm (v m) (v n)] at h1
  rw [dist_comm (u m) (u n)] at h2
  exact abs_le.mpr ⟨by linarith,by linarith⟩
abbrev DifferenceOfPairedDistancesIsControlledByCauchyDifferences := @exercise_3_23_difference

theorem exercise_3_23 {X : Type*} [MetricSpace X] (u v : ℕ → X)
    (hu : definition_3_8 u) (hv : definition_3_8 v) : converges (fun n => dist (u n) (v n)) := by
  have hc : CauchySeq (fun n => dist (u n) (v n)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := hu (ε/2) (by linarith)
    obtain ⟨M,hM⟩ := hv (ε/2) (by linarith)
    refine ⟨max N M,fun m hm n hn => ?_⟩
    have h1 := hN m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn)
    have h2 := hM m ((le_max_right _ _).trans hm) n ((le_max_right _ _).trans hn)
    have h3 := exercise_3_23_difference u v n m
    rw [Real.dist_eq]
    linarith
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨p,(helper_limit_iff _ _).mpr hp⟩
abbrev DistancesBetweenCauchySequencesConverge := @exercise_3_23
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
