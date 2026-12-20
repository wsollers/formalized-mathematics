import Wilansky.TopologyForAnalysis.Chapter07.Equicontinuity
import Wilansky.TopologyForAnalysis.Chapter04.BoundedFunctions
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Set Filter Topology Chapter04
variable {X : Type*} [TopologicalSpace X] {maps : ℕ → X → ℝ} {limit : X → ℝ}

theorem problem_7_2_106 (regular : ∀ n, Continuous (maps n)) (continuousLimit : Continuous limit)
    (decreasing : ∀ x, Antitone fun n => maps n x)
    (converges : ∀ x, Tendsto (fun n => maps n x) atTop (𝓝 (limit x))) :
    Equicontinuous maps := by
  intro x
  apply Metric.equicontinuousAt_iff_right.2
  intro ε positive
  have third : 0 < ε/3 := by positivity
  obtain ⟨cut, close⟩ := (Metric.tendsto_nhds.1 (converges x) _ third).exists
  have initial : ∀ᶠ y in 𝓝 x, ∀ n : Fin (cut+1), dist (maps n x) (maps n y) < ε/3 :=
    eventually_all.2 fun n => by
      simpa only [dist_comm] using Metric.tendsto_nhds.1 ((regular n).tendsto x) _ third
  filter_upwards [initial, Metric.tendsto_nhds.1 (continuousLimit.tendsto x) _ third]
    with y first nearby n
  by_cases early : n ≤ cut
  · exact (first ⟨n, Nat.lt_succ_of_le early⟩).trans (by linarith)
  have last : dist (maps cut x) (maps cut y) < ε/3 := first ⟨cut, by omega⟩
  rw [Real.dist_eq, abs_lt] at close nearby last ⊢
  have after : cut ≤ n := by omega
  constructor <;> linarith [(decreasing x).le_of_tendsto (converges x) n,
    (decreasing y).le_of_tendsto (converges y) n, decreasing x after, decreasing y after]
abbrev DecreasingContinuousLimitEquicontinuity := @problem_7_2_106

def excessSum (maps : ℕ → X → ℝ) (threshold : ℝ) (x : X) :=
  ∑' n, max (|maps n x| - threshold) 0

theorem problem_7_2_107_hint (equi : Equicontinuous maps)
    (vanishes : ∀ x, Tendsto (fun n => maps n x) atTop (𝓝 0))
    {ε : ℝ} (positive : 0 < ε) (x : X) :
    ∃ cut, ∀ᶠ y in 𝓝 x, ∀ n ≥ cut, max (|maps n y| - ε) 0 = 0 := by
  obtain ⟨cut, small⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.1 (vanishes x) _ (half_pos positive))
  refine ⟨cut, ?_⟩
  filter_upwards [Metric.equicontinuousAt_iff_right.1 (equi x) _ (half_pos positive)]
    with y close n late
  have tail := small n late
  have estimate := close n
  rw [Real.dist_eq, sub_zero, abs_lt] at tail
  rw [Real.dist_eq, abs_lt] at estimate
  exact max_eq_right (sub_nonpos.2 (abs_le.2 (by constructor <;> linarith)))
abbrev ExcessSeriesLocallyTruncates := @problem_7_2_107_hint

theorem problem_7_2_107 (equi : Equicontinuous maps)
    (vanishes : ∀ x, Tendsto (fun n => maps n x) atTop (𝓝 0))
    {ε : ℝ} (positive : 0 < ε) : Continuous (excessSum maps ε) := by
  apply continuous_iff_continuousAt.2
  intro x
  obtain ⟨cut, truncates⟩ := problem_7_2_107_hint equi vanishes positive x
  have regular : Continuous (fun y => ∑ n ∈ Finset.range cut, max (|maps n y| - ε) 0) :=
    continuous_finsetSum _ fun n _ =>
      (((equi.continuous n).abs.sub continuous_const).max continuous_const)
  apply regular.continuousAt.congr
  filter_upwards [truncates] with y zero
  symm
  apply tsum_eq_sum
  intro n outside
  exact zero n (by simpa using outside)
abbrev ContinuousThresholdExcessSeries := @problem_7_2_107

def DiniProperty (X : Type*) [TopologicalSpace X] :=
  ∀ (maps : ℕ → X → ℝ) (limit : X → ℝ), (∀ n, Continuous (maps n)) → Continuous limit →
    (∀ x, Antitone fun n => maps n x) →
    (∀ x, Tendsto (fun n => maps n x) atTop (𝓝 (limit x))) →
    TendstoUniformly maps limit atTop

theorem problem_7_2_108 (bounded : Pseudocompact X) : DiniProperty X := by
  intro maps limit regular continuousLimit decreasing converges
  let residual := fun n x => maps n x - limit x
  have vanishes : ∀ x, Tendsto (fun n => residual n x) atTop (𝓝 0) :=
    fun x => by simpa [residual] using (converges x).sub (tendsto_const_nhds (x := limit x))
  have equi : Equicontinuous residual := problem_7_2_106
    (fun n => (regular n).sub continuousLimit) continuous_const
    (fun x _ _ order => sub_le_sub (decreasing x order) le_rfl) vanishes
  apply Metric.tendstoUniformly_iff.2
  intro ε positive
  obtain ⟨bound, majorizes⟩ :=
    (bounded ⟨excessSum residual (ε/2), problem_7_2_107 equi vanishes (half_pos positive)⟩).1
  obtain ⟨first, enough⟩ := exists_nat_gt (bound / (ε/2))
  filter_upwards [eventually_ge_atTop first] with n late x
  by_contra! far
  rw [dist_comm, Real.dist_eq, abs_of_nonneg
    (sub_nonneg.2 ((decreasing x).le_of_tendsto (converges x) n))] at far
  let term := fun k => max (|residual k x| - ε/2) 0
  obtain ⟨cut, small⟩ := eventually_atTop.1
    (Metric.tendsto_nhds.1 (vanishes x) _ (half_pos positive))
  have truncate : excessSum residual (ε/2) x = ∑ k ∈ Finset.range (cut+n), term k := by
    apply tsum_eq_sum
    intro k outside
    have tail := small k (by simp only [Finset.mem_range] at outside; omega)
    rw [Real.dist_eq, sub_zero] at tail
    exact max_eq_right (sub_nonpos.2 tail.le)
  have upper : excessSum residual (ε/2) x ≤ bound := majorizes ⟨x, rfl⟩
  rw [truncate] at upper
  have lower : (n : ℝ) * (ε/2) ≤ bound := calc
    _ = ∑ _k ∈ Finset.range n, ε/2 := by simp
    _ ≤ ∑ k ∈ Finset.range n, term k := by
      apply Finset.sum_le_sum
      intro k inside
      apply le_max_of_le_left
      have mono := decreasing x (Finset.mem_range.1 inside).le
      dsimp [residual]
      linarith [le_abs_self (maps k x - limit x)]
    _ ≤ ∑ k ∈ Finset.range (cut+n), term k := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (by omega)) (fun _ _ _ => le_max_right _ _)
    _ ≤ bound := upper
  exact ((div_lt_iff₀ (half_pos positive)).1
    (enough.trans_le (Nat.cast_le.2 late))).not_ge lower
abbrev PseudocompactDini := @problem_7_2_108

theorem problem_7_2_109 (uniform : DiniProperty X) : Pseudocompact X := by
  intro f
  let maps := fun (n : ℕ) (x : X) => |f x| / (n+1 : ℝ)
  have limit := uniform maps (fun _ => 0)
    (fun n => f.continuous.abs.div_const _) continuous_const
    (fun x _ _ order => div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
      (add_le_add (Nat.cast_le.2 order) le_rfl))
    (fun x => by simpa [maps, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |f x|)
  obtain ⟨n, small⟩ := (Metric.tendstoUniformly_iff.1 limit 1 one_pos).exists
  have bounds (x : X) : |f x| < (n+1 : ℝ) := by
    have estimate := small x
    rw [dist_comm, Real.dist_eq, sub_zero, abs_of_nonneg
      (show 0 ≤ maps n x by unfold maps; positivity)] at estimate
    simpa using (div_lt_iff₀ (show 0 < (n+1 : ℝ) by positivity)).1 estimate
  constructor
  · exact ⟨(n+1 : ℝ), by rintro _ ⟨x,rfl⟩; exact (abs_lt.1 (bounds x)).2.le⟩
  · exact ⟨-(n+1 : ℝ), by rintro _ ⟨x,rfl⟩; exact (abs_lt.1 (bounds x)).1.le⟩
abbrev DiniImpliesPseudocompact := @problem_7_2_109

end Wilansky.TopologyForAnalysis.Chapter07
