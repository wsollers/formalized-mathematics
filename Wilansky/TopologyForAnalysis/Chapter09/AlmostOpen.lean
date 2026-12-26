import Wilansky.TopologyForAnalysis.Chapter09.Local
import Wilansky.TopologyForAnalysis.Chapter08.OnePoint
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Topology Filter Chapter04
variable {M Y : Type*} [MetricSpace M] [CompleteSpace M] [TopologicalSpace Y] [T2Space Y]

private theorem linkedCenters {f : M → Y} (regular : Continuous f) (one : Function.Injective f)
    (almost : AlmostOpen f) {x y : M} {r : ℝ} (positive : 0 < r)
    (link : f y ∈ closure (f '' Metric.ball x r)) : dist x y ≤ 4 * r := by
  let radius (n : ℕ) := r * (1/2 : ℝ)^n
  have small (n : ℕ) : 0 < radius n := by unfold radius; positivity
  let State (n : ℕ) := {p : M × M // f p.2 ∈ closure (f '' Metric.ball p.1 (radius n))}
  have advance (n : ℕ) (p : State n) : ∃ q : State (n+1),
      dist p.val.1 q.val.1 ≤ radius n ∧ dist p.val.2 q.val.2 ≤ radius n := by
    obtain ⟨_, first, a, nearA, rfl⟩ := mem_closure_iff_nhds.mp p.property _
      (almost p.val.2 _ (Metric.ball_mem_nhds _ (small n)))
    obtain ⟨_, second, b, nearB, rfl⟩ := mem_closure_iff_nhds.mp first _
      (almost a _ (Metric.ball_mem_nhds _ (small (n+1))))
    exact ⟨⟨(a,b), second⟩, (dist_comm ..).trans_le (Metric.mem_ball.mp nearA).le,
      (dist_comm ..).trans_le (Metric.mem_ball.mp nearB).le⟩
  let path : ∀ n, State n := Nat.rec (motive := State) ⟨(x,y), by simpa [radius] using link⟩
    (fun n p => (advance n p).choose)
  let left (n : ℕ) := (path n).val.1
  let right (n : ℕ) := (path n).val.2
  have stepL (n : ℕ) : dist (left n) (left (n+1)) ≤ radius n :=
    (advance n (path n)).choose_spec.1
  have stepR (n : ℕ) : dist (right n) (right (n+1)) ≤ radius n :=
    (advance n (path n)).choose_spec.2
  obtain ⟨a, limitA⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) r (by norm_num) stepL)
  obtain ⟨b, limitB⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1/2) r (by norm_num) stepR)
  have equal : a = b := by
    by_contra different
    obtain ⟨U,V,openU,openV,containsA,containsB,apart⟩ := t2_separation (one.ne different)
    obtain ⟨δ, pos, inside⟩ := Metric.mem_nhds_iff.mp
      ((regular.tendsto a) (openU.mem_nhds containsA))
    have vanishes : Tendsto radius atTop (𝓝 0) := by
      simpa [radius] using (tendsto_const_nhds (x := r)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    obtain ⟨n, centered, short, inV⟩ := ((limitA.eventually
      (Metric.ball_mem_nhds a (half_pos pos))).and
      ((vanishes.eventually (gt_mem_nhds (half_pos pos))).and
        (((regular.tendsto b).comp limitB).eventually (openV.mem_nhds containsB)))).exists
    obtain ⟨_, member, z, near, rfl⟩ := mem_closure_iff.mp (path n).property V openV inV
    apply disjoint_left.mp apart _ member
    apply inside
    change dist z (left n) < radius n at near
    change dist (left n) a < δ/2 at centered
    change radius n < δ / 2 at short
    rw [Metric.mem_ball]
    linarith [dist_triangle z (left n) a]
  subst b
  have first : dist x a ≤ r / (1 - 1/2) :=
    dist_le_of_le_geometric_of_tendsto₀ (1/2) r (by norm_num) stepL limitA
  have second : dist y a ≤ r / (1 - 1/2) :=
    dist_le_of_le_geometric_of_tendsto₀ (1/2) r (by norm_num) stepR limitB
  rw [show r / (1 - 1/2) = 2 * r by ring] at first second
  linarith [dist_triangle_right x y a]

theorem problem_9_1_118 {f : M → Y} (one : Function.Injective f) (regular : Continuous f)
    (almost : AlmostOpen f) : IsEmbedding f := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp regular) ?_⟩, one⟩
  intro U opened
  apply (@isOpen_iff_mem_nhds M (TopologicalSpace.induced f inferInstance) U).mpr
  intro x member
  obtain ⟨r, pos, inside⟩ := Metric.isOpen_iff.mp opened x member
  rw [nhds_induced]
  have smaller : 0 < r / 5 := by positivity
  refine ⟨_, almost x _ (Metric.ball_mem_nhds _ smaller), fun y belongs => inside ?_⟩
  rw [Metric.mem_ball, dist_comm]
  linarith [linkedCenters regular one almost (x := x) (y := y) smaller belongs]
abbrev AlmostOpenCompleteInjectionEmbeds := @problem_9_1_118

theorem problem_9_1_120 :
    IsEmbedding ((↑) : ℝ → OnePoint ℝ) ∧ AlmostOpen ((↑) : ℝ → OnePoint ℝ) ∧
    ¬ Function.Surjective ((↑) : ℝ → OnePoint ℝ) := by
  refine ⟨OnePoint.isOpenEmbedding_coe.isEmbedding, fun x U near =>
    mem_of_superset (OnePoint.isOpenEmbedding_coe.isOpenMap.image_mem_nhds near)
      subset_closure, fun onto => ?_⟩
  exact OnePoint.infty_notMem_range_coe (onto OnePoint.infty)
abbrev AlmostOpenEmbeddingNeedNotBeOnto := problem_9_1_120

end Wilansky.TopologyForAnalysis.Chapter09
