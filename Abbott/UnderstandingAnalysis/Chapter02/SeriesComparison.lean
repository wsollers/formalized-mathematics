import Abbott.UnderstandingAnalysis.Chapter02.SeriesCriteria
import Abbott.UnderstandingAnalysis.Chapter02.FirstSeries

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem theorem_P084L045 : Tendsto (fun n : ℕ+ => 1/(n:ℝ)) atTop (𝓝 0) ∧
    ¬ ConvergentSeries (fun n : ℕ+ => 1/(n:ℝ)) :=
  ⟨PositiveReciprocalTendstoZero,example_2_4_5⟩
abbrev NullTermsDoNotEnsureSeriesConvergence := theorem_P084L045

theorem theorem_P085L010 (a b : ℕ+ → ℝ) (N : ℕ+) (he : ∀ n ≥ N,a n=b n) :
    ConvergentSeries a ↔ ConvergentSeries b := by
  have hforward (u v : ℕ+ → ℝ) (heq : ∀ n ≥ N,u n=v n) (hu : ConvergentSeries u) :
      ConvergentSeries v := by
    rw [theorem_2_7_2] at hu ⊢
    intro ε hε
    obtain ⟨K,hK⟩ := hu ε hε
    refine ⟨max N K,fun m hm n hn => ?_⟩
    have hs : (∑ k ∈ Finset.Ico (m:ℕ) (n:ℕ),v k.succPNat)=
        ∑ k ∈ Finset.Ico (m:ℕ) (n:ℕ),u k.succPNat := by
      apply Finset.sum_congr rfl
      intro k hk
      apply (heq _ _).symm
      have hmN : (N:ℕ)≤m := (le_max_left N K).trans hm
      have hk' := (Finset.mem_Ico.1 hk).1
      change (N:ℕ)≤k+1
      omega
    rw [hs]
    exact hK m ((le_max_right _ _).trans hm) n hn
  exact ⟨hforward a b he,hforward b a (fun n hn => (he n hn).symm)⟩
abbrev FiniteInitialChangesPreserveSeriesConvergence := theorem_P085L010

theorem theorem_P085L014 (a b : ℕ+ → ℝ) (N : ℕ+)
    (ha : ∀ n ≥ N,0 ≤ a n) (hab : ∀ n ≥ N,a n ≤ b n)
    (hb : ConvergentSeries b) : ConvergentSeries a := by
  classical
  let u : ℕ+ → ℝ := fun n => if N ≤ n then a n else 0
  let v : ℕ+ → ℝ := fun n => if N ≤ n then b n else 0
  have hv : ConvergentSeries v := (theorem_P085L010 b v N (fun n hn => by simp [v,hn])).1 hb
  have hu : ConvergentSeries u := theorem_2_7_4_i u v
    (fun n => by dsimp [u]; split <;> rename_i h; exact ha n h; exact le_rfl)
    (fun n => by dsimp [u,v]; split <;> rename_i h; exact hab n h; exact le_rfl) hv
  exact (theorem_P085L010 u a N (fun n hn => by simp [u,hn])).1 hu
abbrev EventualComparisonTest := theorem_P085L014

theorem theorem_P087L006 (a : ℕ+ → ℝ) (h : ConvergentSeries a) (N : ℕ+)
    (ha : ∀ n ≥ N,0 ≤ a n) : AbsolutelyConvergentSeries a :=
  (theorem_P085L010 a (fun n => |a n|) N (fun n hn => (abs_of_nonneg (ha n hn)).symm)).1 h
abbrev EventuallyNonnegativeConvergentSeriesConvergesAbsolutely := theorem_P087L006

theorem exercise_2_7_3_a (a b : ℕ+ → ℝ) (ha : ∀ n,0 ≤ a n) (hab : ∀ n,a n ≤ b n)
    (hb : ConvergentSeries b) : ConvergentSeries a := theorem_2_7_4_i a b ha hab hb
abbrev ComparisonTestViaCauchyCriterion := exercise_2_7_3_a

theorem exercise_2_7_3_b (a b : ℕ+ → ℝ) (ha : ∀ n,0 ≤ a n) (hab : ∀ n,a n ≤ b n)
    (hb : ConvergentSeries b) : ConvergentSeries a := by
  obtain ⟨L,hL⟩ := hb
  obtain ⟨M,hM,hbound⟩ := (definition_2_3_1 _).1 (theorem_2_3_2 _ L hL)
  apply theorem_2_4_2 _ (Or.inl (PositivePartialSumMonotone a ha))
  apply (definition_2_3_1 _).2
  refine ⟨M,hM,fun n => ?_⟩
  have hnon : 0 ≤ PositivePartialSum a n := Finset.sum_nonneg (fun k _ => ha _)
  rw [abs_of_nonneg hnon]
  exact (Finset.sum_le_sum (fun k _ => hab _)).trans (le_abs_self _ |>.trans (hbound n))
abbrev ComparisonTestViaMonotoneConvergence := exercise_2_7_3_b

end Abbott.UnderstandingAnalysis.Chapter02
