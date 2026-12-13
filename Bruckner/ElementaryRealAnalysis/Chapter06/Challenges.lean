import Bruckner.ElementaryRealAnalysis.Chapter06.Category
import Bruckner.ElementaryRealAnalysis.Chapter06.ContinuitySets
import Bruckner.ElementaryRealAnalysis.Chapter06.UniformBoundsExercises

/-! §6.9. In the first question it is the discontinuity set, not
the continuity set, that must be meagre. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Filter
open scoped Topology

theorem exercise_6_9_1_counterexample :
    Dense {x : ℝ | ContinuousAt (fun _ : ℝ => (0 : ℝ)) x} ∧
      ¬ IsMeagre {x : ℝ | ContinuousAt (fun _ : ℝ => (0 : ℝ)) x} := by
  have he : {x : ℝ | ContinuousAt (fun _ : ℝ => (0 : ℝ)) x} = univ :=
    eq_univ_of_forall fun _ => continuousAt_const
  rw [he]
  exact ⟨dense_univ, not_isMeagre_of_isOpen isOpen_univ univ_nonempty⟩

abbrev ConstantMapHasNonmeagreContinuitySet := exercise_6_9_1_counterexample

theorem exercise_6_9_1_corrected (f : ℝ → ℝ) :
    IsMeagre {x | ¬ ContinuousAt f x} ↔ Dense {x | ContinuousAt f x} := by
  have hg : IsGδ {x | ContinuousAt f x} := by
    simpa only [mem_univ, true_and, continuousWithinAt_univ] using
      (theorem_6_28_forward f isClosed_univ).1
  have hr := p381_l19 {x | ContinuousAt f x}
  exact ⟨fun h => theorem_6_11 (hr.mpr h), fun hd => hr.mp (theorem_6_17 hg hd)⟩

abbrev MeagreDiscontinuitiesIffDenseContinuity := exercise_6_9_1_corrected

private theorem eventualMultiple {c d : ℝ} (hc : 0 < c) (hcd : c < d)
    {N : ℕ} (hN : 0 < N) :
    ∀ᶠ x : ℝ in atTop, ∃ n : ℕ, N ≤ n ∧ ∃ t ∈ Icc c d, (n : ℝ) * t = x := by
  obtain ⟨m, hm⟩ := exists_nat_gt (c / (d - c))
  filter_upwards [eventually_ge_atTop (((max N m : ℕ) : ℝ) * c)] with x hx
  let n := ⌊x / c⌋₊
  have hn : max N m ≤ n :=
    (Nat.le_floor_iff (div_nonneg (le_trans (by positivity) hx) hc.le)).mpr
      ((le_div_iff₀ hc).mpr hx)
  have hNn : N ≤ n := (le_max_left N m).trans hn
  have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N m).trans hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hN.trans_le hNn
  have hgap := (div_lt_iff₀ (sub_pos.mpr hcd)).mp (hm.trans_le hmn)
  have hlo : (n : ℝ) * c ≤ x :=
    (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg (le_trans (by positivity) hx) hc.le))
  have hhi : x < ((n : ℝ) + 1) * c := (div_lt_iff₀ hc).mp (Nat.lt_floor_add_one _)
  refine ⟨n, hNn, x / n, ⟨(le_div_iff₀ hn').mpr ?_, (div_le_iff₀ hn').mpr ?_⟩, ?_⟩
  · rwa [mul_comm]
  · linarith
  · exact mul_div_cancel₀ x hn'.ne'

theorem exercise_6_9_2 {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ t : ℝ, 0 < t → Tendsto (fun n : ℕ => f (((n : ℝ) + 1) * t)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let F (n : ℕ) (t : ℝ) := f ((n : ℝ) * t)
  have hc (n : ℕ) (_ : 0 < n) : ContinuousOn (F n) (Icc 1 2) :=
    (hf.comp (continuous_const.mul continuous_id)).continuousOn
  have hl (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) :
      Tendsto (fun n : ℕ => F (n + 1) t) atTop (𝓝 0) := by
    simpa only [F, Nat.cast_add, Nat.cast_one] using h t (zero_lt_one.trans_le ht.1)
  obtain ⟨c, d, hcd, hi, N, hN, hu⟩ :=
    exercise_6_9_3 (F := F) (a := 1) (b := 2) (by norm_num) hc hl ε hε
  have hc' := zero_lt_one.trans_le (hi (left_mem_Icc.mpr hcd.le)).1
  filter_upwards [eventualMultiple hc' hcd hN] with x hx
  obtain ⟨n, hn, t, ht, rfl⟩ := hx
  rw [Real.dist_eq, sub_zero]
  exact hu n hn t ht

abbrev VanishingOnAllArithmeticRaysImpliesVanishingAtInfinity := @exercise_6_9_2

end Bruckner.ElementaryRealAnalysis.Chapter06
