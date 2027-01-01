import Wilansky.TopologyForAnalysis.Chapter09.Transfers
import Wilansky.TopologyForAnalysis.Chapter07.Equicontinuity
import Mathlib.Topology.MetricSpace.Contracting

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Filter Topology Chapter02

theorem problem_9_1_110 {terms : ℕ → ℝ} (small : CauchySeq terms) :
    Tendsto terms atTop (𝓝 (⨆ n : ℕ, sInf (terms '' Ioi n))) := by
  obtain ⟨bound, _, diameter⟩ := cauchySeq_bdd small
  let floor (n : ℕ) := sInf (terms '' Ioi n)
  have inhabited (n : ℕ) : (terms '' Ioi n).Nonempty :=
    ⟨_, ⟨n+1, Nat.lt_succ_self _, rfl⟩⟩
  have bounded (n : ℕ) : BddBelow (terms '' Ioi n) := by
    refine ⟨terms 0 - bound, ?_⟩
    rintro _ ⟨k, _, rfl⟩
    have close := diameter 0 k
    rw [Real.dist_eq, abs_lt] at close
    linarith
  have below (n k : ℕ) (later : n < k) : floor n ≤ terms k :=
    csInf_le (bounded n) (mem_image_of_mem _ later)
  have upper : BddAbove (range floor) := by
    refine ⟨terms 0 + bound, ?_⟩
    rintro _ ⟨n, rfl⟩
    have close := diameter (n+1) 0
    rw [Real.dist_eq, abs_lt] at close
    exact (below n (n+1) (Nat.lt_succ_self _)).trans (by linarith)
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  obtain ⟨start, close⟩ := Metric.cauchySeq_iff.mp small _ (half_pos positive)
  filter_upwards [eventually_ge_atTop start] with n later
  have lower : terms n - ε/2 ≤ floor start := by
    apply le_csInf (inhabited start)
    rintro _ ⟨k, beyond, rfl⟩
    have estimate := close n later k (le_of_lt beyond)
    rw [Real.dist_eq, abs_lt] at estimate
    linarith
  have high : (⨆ k, floor k) ≤ terms n + ε/2 := by
    apply ciSup_le
    intro k
    have estimate := close (max k start + 1) (by omega) n later
    rw [Real.dist_eq, abs_lt] at estimate
    exact (below k (max k start + 1) (by omega)).trans (by linarith)
  change dist (terms n) (⨆ k, floor k) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [le_ciSup upper start]
abbrev RealLimitByStrictTailInfima := @problem_9_1_110

theorem problem_9_1_111 {terms : ℕ → ℝ} (small : CauchySeq terms) :
    ∃ x, Tendsto terms atTop (𝓝 x) := by
  obtain ⟨radius, bound⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (problem_9_1_9 small)
  rw [Real.closedBall_eq_Icc] at bound
  obtain ⟨point, _, select, increasing, limit⟩ := isCompact_Icc.tendsto_subseq
    (fun n => bound (mem_range_self n))
  exact ⟨point, problem_9_1_3 small increasing limit⟩
abbrev RealLimitByCompactIntervalSubsequence := @problem_9_1_111

theorem problem_9_1_112_counterexample :
    letI zeroMetric := asSpace (example_2_2_2 Bool)
    letI := zeroMetric.toUniformSpace
    letI := zeroMetric.toUniformSpace.toTopologicalSpace
    CompleteSpace Bool ∧ Continuous (!· : Bool → Bool) ∧
      (∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ x y : Bool, dist (!x) (!y) ≤ t * dist x y) ∧
      ¬ ∃ x : Bool, (!x) = x := by
  letI zeroMetric := asSpace (example_2_2_2 Bool)
  letI := zeroMetric.toUniformSpace
  letI := zeroMetric.toUniformSpace.toTopologicalSpace
  refine ⟨problem_9_1_10, continuous_iff_continuousAt.mpr
    (fun x => @problem_9_1_8_filter Bool zeroMetric (fun _ _ => rfl)
      (Filter.map (!· : Bool → Bool) (𝓝 x)) (!x)),
    ⟨1/2, by norm_num, by norm_num, fun x y => ?_⟩, ?_⟩
  · change (0 : ℝ) ≤ 1/2 * 0; norm_num
  · rintro ⟨x, fixed⟩; cases x <;> contradiction
abbrev ContractionWithoutFixedPointAtZeroDistance := problem_9_1_112_counterexample

theorem problem_9_1_112_iteration {X : Type*} [PseudoMetricSpace X] {f : X → X}
    {t : ℝ} (positive : 0 < t) (small : t < 1)
    (contracts : ∀ x y, dist (f x) (f y) ≤ t * dist x y) (start : X) :
    CauchySeq (fun n => f^[n] start) := by
  apply cauchySeq_of_le_geometric t (dist start (f start)) small
  intro n
  induction n with
  | zero => simp
  | succ n previous =>
    simp only [Function.iterate_succ_apply'] at previous ⊢
    exact (contracts _ _).trans ((mul_le_mul_of_nonneg_left previous positive.le).trans_eq
      (by rw [pow_succ]; ring))
abbrev ContractiveOrbitCauchy := @problem_9_1_112_iteration

theorem problem_9_1_112_semimetric {X : Type*} [PseudoMetricSpace X] [CompleteSpace X]
    [Nonempty X] {f : X → X} (regular : Continuous f) {t : ℝ} (positive : 0 < t) (small : t < 1)
    (contracts : ∀ x y, dist (f x) (f y) ≤ t * dist x y) : ∃ x, dist (f x) x = 0 := by
  obtain ⟨start⟩ := ‹Nonempty X›
  obtain ⟨x, limit⟩ := cauchySeq_tendsto_of_complete
    (problem_9_1_112_iteration positive small contracts start)
  refine ⟨x, (tendsto_nhds_unique_inseparable ((regular.tendsto x).comp limit) ?_).dist_eq_zero⟩
  simpa [Function.comp_def, Function.iterate_succ_apply'] using
    (limit.comp (tendsto_add_atTop_nat 1))
abbrev ContractiveFixedPointUpToZeroDistance := @problem_9_1_112_semimetric

-- `[MetricSpace M]` in place of a semimetric space because of Errata Wilansky-053.
theorem problem_9_1_112_corrected {M : Type*} [MetricSpace M] [CompleteSpace M] [Nonempty M]
    {f : M → M} (regular : Continuous f) {t : ℝ} (positive : 0 < t) (small : t < 1)
    (contracts : ∀ x y, dist (f x) (f y) ≤ t * dist x y) : ∃ x, f x = x := by
  obtain ⟨x, zero⟩ := problem_9_1_112_semimetric regular positive small contracts
  exact ⟨x, dist_eq_zero.mp zero⟩
abbrev ContractiveFixedPointInInhabitedMetric := @problem_9_1_112_corrected

theorem problem_9_1_113 : ∃ U : Ultrafilter ℝ, (U : Filter ℝ) ≤ atTop ∧
    ¬ Cauchy (U : Filter ℝ) := by
  let U := Ultrafilter.of (atTop : Filter ℝ)
  have extendsTail : (U : Filter ℝ) ≤ atTop := Ultrafilter.of_le _
  refine ⟨U, extendsTail, fun small => ?_⟩
  obtain ⟨x, limit⟩ := CompleteSpace.complete small
  obtain ⟨y, above, below⟩ := Filter.nonempty_of_mem (inter_mem (extendsTail (Ici_mem_atTop (x+1)))
    (limit (gt_mem_nhds (lt_add_one x))))
  change x + 1 ≤ y at above
  change y < x + 1 at below
  exact (not_lt_of_ge above) below
abbrev UltrafilterEscapingUpwardNotCauchy := problem_9_1_113

theorem problem_9_1_207 {X Y D : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Preorder D] [Nonempty D] [IsDirectedOrder D] {family : D → X → Y}
    (equi : Equicontinuous family) :
    IsClosed {x | p188_l27 (fun i => family i x)} := by
  apply closure_subset_iff_isClosed.mp
  intro x adherent ε positive
  have third : 0 < ε / 3 := by positivity
  obtain ⟨y, near, small⟩ := mem_closure_iff_nhds.mp adherent _
    (Metric.equicontinuousAt_iff_right.mp (equi x) _ third)
  obtain ⟨start, bound⟩ := small _ third
  refine ⟨start, fun i first j second => ?_⟩
  linarith [bound i first j second, near i, near j,
    dist_triangle (family i x) (family i y) (family j x),
    dist_triangle (family i y) (family j y) (family j x),
    dist_comm (family i y) (family i x), dist_comm (family j y) (family j x)]
abbrev EquicontinuousCauchyLocusClosed := @problem_9_1_207

end Wilansky.TopologyForAnalysis.Chapter09
