import Bruckner.ElementaryRealAnalysis.Chapter09.UniformExercises
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformCauchy
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Sequences

/-! §9.3. Compact intervals, dense subsets and diagonal evaluation. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter
open scoped Topology

variable {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}

abbrev exercise_9_3_22_definition (F : ℕ → ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ M : ℝ, ∀ n, ∀ x ∈ Icc a b, |F n x| ≤ M

abbrev UniformlyBoundedOnClosedInterval := exercise_9_3_22_definition

theorem exercise_9_3_22_a (hc : ∀ n, ContinuousOn (F n) (Icc a b))
    (hu : UniformLimitOn F f (Icc a b)) : UniformlyBoundedOnClosedInterval F a b := by
  obtain ⟨N, hN⟩ := (definition_9_11_iff F _).mp hu.uniformCauchySeqOn 1 one_pos
  have hb (n : ℕ) : ∃ M : ℝ, ∀ x ∈ Icc a b, |F n x| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hc n).abs
    exact ⟨M, fun x hx => hM ⟨x, hx, rfl⟩⟩
  choose M hM using hb
  let B := ∑ n ∈ Finset.range (N + 1), |M n|
  have hB (n : ℕ) (hn : n ≤ N) (x : ℝ) (hx : x ∈ Icc a b) : |F n x| ≤ B :=
    (hM n x hx).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))))
  refine ⟨1 + B, fun n x hx => ?_⟩
  rcases le_total n N with hn | hn
  · exact (hB n hn x hx).trans (le_add_of_nonneg_left zero_le_one)
  calc
    |F n x| = |F n x - F N x + F N x| := by rw [sub_add_cancel]
    _ ≤ |F n x - F N x| + |F N x| := abs_add_le _ _
    _ ≤ 1 + B := add_le_add (hN n hn N le_rfl x hx).le (hB N le_rfl x hx)

abbrev ContinuousUniformlyConvergentFamilyIsBounded := @exercise_9_3_22_a

private theorem movingPeak :
    ∃ (F : ℕ → ℝ → ℝ) (u : ℕ → ℝ),
      (∀ n, Continuous (F n)) ∧ PointwiseLimitOn F (fun _ => 0) (Icc 0 1) ∧
      (∀ n, u n ∈ Icc 0 1) ∧ Tendsto u atTop (𝓝 0) ∧
      Tendsto (fun n => F n (u n)) atTop atTop := by
  let t := fun n : ℕ => (n : ℝ) + 1
  have ht : Tendsto t atTop atTop := tendsto_atTop_mono
    (fun _ => le_add_of_nonneg_right zero_le_one) (tendsto_natCast_atTop_atTop (R := ℝ))
  have hp (n : ℕ) : 0 < t n := by unfold t; positivity
  let F : ℕ → ℝ → ℝ := fun n x => t n * max 0 (1 - |t n * x - 1|)
  refine ⟨F, fun n => 1 / t n, fun n => ?_, fun x hx => ?_, fun n => ?_,
    tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  · exact continuous_const.mul
      (continuous_const.max (continuous_const.sub ((continuous_const.mul continuous_id).sub
        continuous_const).abs))
  · apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
    rcases hx.1.eq_or_lt with h | h
    · subst x
      simp [F]
    filter_upwards [(ht.atTop_mul_const h).eventually (eventually_ge_atTop 2)] with n hn
    have hz : 1 - |t n * x - 1| ≤ 0 := by linarith [le_abs_self (t n * x - 1)]
    simp [F, max_eq_left hz]
  · exact ⟨(one_div_pos.mpr (hp n)).le,
      (div_le_iff₀ (hp n)).mpr (by simp [t])⟩
  · refine ht.congr fun n => ?_
    change t n = t n * max 0 (1 - |t n * (1 / t n) - 1|)
    rw [mul_one_div, div_self (hp n).ne']
    simp

theorem exercise_9_3_22_b :
    ∃ F : ℕ → ℝ → ℝ, (∀ n, ContinuousOn (F n) (Icc 0 1)) ∧
      PointwiseLimitOn F (fun _ => 0) (Icc 0 1) ∧ ¬ UniformlyBoundedOnClosedInterval F 0 1 := by
  obtain ⟨F, u, hc, hf, hu, _, ht⟩ := movingPeak
  refine ⟨F, fun n => (hc n).continuousOn, hf, ?_⟩
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := (ht.eventually (eventually_gt_atTop M)).exists
  exact hn.not_ge ((le_abs_self _).trans (hM n _ (hu n)))

abbrev ContinuousPointwiseConvergenceAllowsUnboundedPeaks := exercise_9_3_22_b

private theorem extendErrorBound {D E : Set ℝ} {u v : ℝ → ℝ} {r : ℝ}
    (hDE : D ⊆ E) (hED : E ⊆ closure D) (hu : ContinuousOn u E) (hv : ContinuousOn v E)
    (h : ∀ x ∈ D, |u x - v x| < r) (x : ℝ) (hx : x ∈ E) : |u x - v x| ≤ r :=
  ContinuousWithinAt.closure_le (hED hx) (((hu.sub hv).abs x hx).mono hDE)
    continuousWithinAt_const fun y hy => (h y hy).le

theorem uniformLimitExistsOnClosure {D E : Set ℝ}
    (hDE : D ⊆ E) (hED : E ⊆ closure D) (hc : ∀ n, ContinuousOn (F n) E)
    (hu : ∃ f, UniformLimitOn F f D) : ∃ g, UniformLimitOn F g E := by
  have h := (definition_9_11_iff F D).mp ((theorem_9_12 F D).mp hu)
  refine (theorem_9_12 F E).mpr ((definition_9_11_iff F E).mpr fun ε hε => ?_)
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
  exact ⟨N, fun m hm n hn x hx =>
    (extendErrorBound hDE hED (hc m) (hc n) (hN m hm n hn) x hx).trans_lt
      (half_lt_self hε)⟩

abbrev UniformLimitExistsOnClosure := @uniformLimitExistsOnClosure

theorem exercise_9_3_24_a (hc : ∀ n, ContinuousOn (F n) (Icc 0 1))
    (hu : ∃ f, UniformLimitOn F f (Icc 0 1 ∩ range ((↑) : ℚ → ℝ))) :
    ∃ g, UniformLimitOn F g (Icc 0 1) := by
  have hn : (Icc (0 : ℝ) 1).Nontrivial :=
    ⟨0, left_mem_Icc.mpr zero_le_one, 1, right_mem_Icc.mpr zero_le_one, zero_ne_one⟩
  refine uniformLimitExistsOnClosure inter_subset_left ?_ hc hu
  rw [closure_ordConnected_inter_rat ordConnected_Icc hn]
  exact subset_closure

abbrev ContinuousUniformConvergenceExtendsFromRationals := @exercise_9_3_24_a

theorem exercise_9_3_24_b :
    ∃ F : ℕ → ℝ → ℝ, UniformLimitOn F (fun _ => 0) (Icc 0 1 ∩ range ((↑) : ℚ → ℝ)) ∧
      ¬ ∃ f, UniformLimitOn F f (Icc 0 1) := by
  obtain ⟨z, hz, hz₀, hz₁⟩ := exists_irrational_btwn (zero_lt_one : (0 : ℝ) < 1)
  let F := fun (n : ℕ) (x : ℝ) => if x = z then (n : ℝ) else 0
  refine ⟨F, (definition_9_9_iff F _ _).mpr fun ε hε => ⟨0, fun n _ x hx => ?_⟩, ?_⟩
  · have he : x ≠ z := fun h => hz (h ▸ hx.2)
    simpa [F, he] using hε
  · rintro ⟨f, hf⟩
    have ht := hf.tendsto_at (show z ∈ Icc (0 : ℝ) 1 from ⟨hz₀.le, hz₁.le⟩)
    apply not_tendsto_nhds_of_tendsto_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) (f z)
    simpa [F] using ht

abbrev IrrationalSpikeDefeatsDenseExtension := exercise_9_3_24_b

theorem exercise_9_3_29 (hab : a < b) (hc : ∀ n, ContinuousOn (F n) (Icc a b))
    (hf : ContinuousOn f (Icc a b)) (hu : UniformLimitOn F f (Ioo a b)) :
    UniformLimitOn F f (Icc a b) := by
  refine (definition_9_9_iff F f _).mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := (definition_9_9_iff F f _).mp hu (ε / 2) (half_pos hε)
  exact ⟨N, fun n hn x hx =>
    (extendErrorBound Ioo_subset_Icc_self (closure_Ioo hab.ne).ge (hc n) hf (hN n hn) x hx).trans_lt
      (half_lt_self hε)⟩

abbrev UniformConvergenceIncludesContinuousEndpoints := @exercise_9_3_29

theorem exercise_9_3_29_singleton :
    (∀ n : ℕ, ContinuousOn (fun _ : ℝ => (n : ℝ)) (Icc 0 0)) ∧
    ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 0) ∧
    UniformLimitOn (fun n _ => n) (fun _ => 0) (Ioo 0 0) ∧
    ¬ UniformLimitOn (fun n _ => n) (fun _ => 0) (Icc 0 0) := by
  refine ⟨fun _ => continuousOn_const, continuousOn_const, ?_, fun h => ?_⟩
  · rw [Ioo_self]
    exact tendstoUniformlyOn_empty
  · exact not_tendsto_nhds_of_tendsto_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) 0
      (h.tendsto_at (show (0 : ℝ) ∈ Icc 0 0 from ⟨le_rfl, le_rfl⟩))

abbrev EmptyInteriorCannotControlSingletonEndpoint := exercise_9_3_29_singleton

theorem exercise_9_3_30_a (h : UniformLimitOn F (fun _ => 0) (Icc a b))
    (u : ℕ → ℝ) (hu : ∀ n, u n ∈ Icc a b) :
    Tendsto (fun n => F n (u n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := (definition_9_9_iff F _ _).mp h ε hε
  exact eventually_atTop.mpr ⟨N, fun n hn => by
    rw [Real.dist_eq]
    exact hN n hn _ (hu n)⟩

abbrev UniformZeroLimitAlongArbitraryPoints := @exercise_9_3_30_a

theorem exercise_9_3_30_b :
    ∃ (F : ℕ → ℝ → ℝ) (u : ℕ → ℝ), PointwiseLimitOn F (fun _ => 0) (Icc 0 1) ∧
      (∀ n, u n ∈ Icc 0 1) ∧ Tendsto u atTop (𝓝 0) ∧
      ¬ Tendsto (fun n => F n (u n)) atTop (𝓝 0) := by
  obtain ⟨F, u, _, hf, hu, hlim, ht⟩ := movingPeak
  exact ⟨F, u, hf, hu, hlim, not_tendsto_nhds_of_tendsto_atTop ht 0⟩

abbrev PointwiseLimitFailsAlongConvergentPoints := exercise_9_3_30_b

theorem exercise_9_3_31
    (h : ∀ u : ℕ → ℝ, (∀ n, u n ∈ Icc a b) → (∃ z, Tendsto u atTop (𝓝 z)) →
      Tendsto (fun n => F n (u n)) atTop (𝓝 0)) :
    UniformLimitOn F (fun _ => 0) (Icc a b) := by
  classical
  by_contra hf
  obtain ⟨ε, hε, x, φ, hφ, hx, hbad⟩ := (exercise_9_3_13 _ _ _).mp hf
  obtain ⟨z, hz, ψ, hψ, ht⟩ := isCompact_Icc.tendsto_subseq hx
  let σ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  -- Fill the indices outside the chosen subsequence with its limit.
  let u := fun n => if e : ∃ k, σ k = n then x (ψ e.choose) else z
  have hu (k : ℕ) : u (σ k) = x (ψ k) := by
    have e : ∃ j, σ j = σ k := ⟨k, rfl⟩
    simp only [u, dif_pos e, hσ.injective e.choose_spec]
  have hm (n : ℕ) : u n ∈ Icc a b := by
    by_cases e : ∃ k, σ k = n
    · obtain ⟨k, rfl⟩ := e
      rw [hu]
      exact hx _
    · simp only [u, dif_neg e]
      exact hz
  have hl : Tendsto u atTop (𝓝 z) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    obtain ⟨K, hK⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht δ hδ)
    refine eventually_atTop.mpr ⟨σ K, fun n hn => ?_⟩
    by_cases e : ∃ k, σ k = n
    · obtain ⟨k, rfl⟩ := e
      rw [hu]
      exact hK k (hσ.le_iff_le.mp hn)
    · simp only [u, dif_neg e, dist_self]
      exact hδ
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (h u hm ⟨z, hl⟩) ε hε)
  have hn := hN (σ N) (hσ.id_le N)
  rw [Real.dist_eq, hu] at hn
  exact (hbad (ψ N)).not_gt hn

abbrev CompactDiagonalCriterionForUniformZeroLimit := @exercise_9_3_31

end Bruckner.ElementaryRealAnalysis.Chapter09
