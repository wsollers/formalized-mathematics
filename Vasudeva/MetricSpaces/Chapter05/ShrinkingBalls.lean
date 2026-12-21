import Vasudeva.MetricSpaces.Chapter05.Nets
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter05
open Set Metric Filter Topology Bornology
variable {X ι : Type*} [MetricSpace X]

theorem p182_l28 {α : Type*} [Finite α] (cells : α → Set X) (vertex : α → X)
    (corners : ∀ i, vertex i ∈ cells i) (bounded : ∀ i, IsBounded (cells i))
    {ε : ℝ} (fine : ∀ i, diam (cells i) < ε) :
    (range vertex).Finite ∧ ∀ x ∈ ⋃ i, cells i, ∃ y ∈ range vertex, dist x y < ε := by
  refine ⟨finite_range _, fun x inside => ?_⟩
  obtain ⟨i, member⟩ := mem_iUnion.mp inside
  exact ⟨_, mem_range_self i, (dist_le_diam_of_mem (bounded i) member (corners i)).trans_lt
    (fine i)⟩
abbrev OneVertexPerSmallRectangle := @p182_l28

def resistant (U : ι → Set X) (S : Set X) :=
  ∀ indices : Finset ι, ¬ S ⊆ ⋃ i ∈ indices, U i

private lemma findResistantBall {U : ι → Set X} {S : Set X} (failed : resistant U S)
    (bounded : TotallyBounded S) {δ : ℝ} (positive : 0 < δ) :
    ∃ x ∈ S, resistant U (ball x δ) := by
  classical
  obtain ⟨A, within, finite, covers⟩ := finite_approx_of_totallyBounded bounded δ positive
  by_contra! none
  have each (x : A) : ∃ indices : Finset ι, ball x.val δ ⊆ ⋃ i ∈ indices, U i := by
    by_contra! impossible
    exact none x.val (within x.property) impossible
  choose indices part using each
  letI := finite.fintype
  apply failed (Finset.univ.biUnion indices)
  intro y inside
  obtain ⟨x, selected, near⟩ := mem_iUnion₂.mp (covers inside)
  obtain ⟨i, chosen, contains⟩ := mem_iUnion₂.mp (part ⟨x, selected⟩ near)
  exact mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨⟨x, selected⟩, Finset.mem_univ _, chosen⟩,
    contains⟩

theorem equation_5_2 (bounded : TotallyBounded (univ : Set X)) {U : ι → Set X}
    (failure : FailsFiniteSubcover univ U) {r : ℝ} (positive : 0 < r) :
    ∃ u : ℕ → X, ∀ n, resistant U (ball (u n) (r/2^(n+1))) ∧
      u (n+1) ∈ ball (u n) (r/2^(n+1)) := by
  let stage (n : ℕ) := {x : X // resistant U (ball x (r/2^(n+1)))}
  obtain ⟨a, _, fails⟩ := findResistantBall (U := U) failure.2.2 bounded
    (show 0 < r/2^(0+1 : ℕ) by positivity)
  have step (n : ℕ) (x : stage n) :
      ∃ y : stage (n+1), y.val ∈ ball x.val (r/2^(n+1)) := by
    obtain ⟨y, near, bad⟩ := findResistantBall x.property (bounded.subset (subset_univ _))
      (show 0 < r/2^(n+1+1) by positivity)
    exact ⟨⟨y, bad⟩, near⟩
  choose successor near using step
  let chain : ∀ n, stage n := Nat.rec (motive := stage) ⟨a, fails⟩ successor
  exact ⟨fun n => (chain n).val, fun n => ⟨(chain n).property, near n (chain n)⟩⟩
abbrev RecursiveBallsWithoutFiniteSubcovers := @equation_5_2

theorem p185_l16 [CompleteSpace X] {u : ℕ → X} {r : ℝ}
    (steps : ∀ n, u (n+1) ∈ ball (u n) (r/2^(n+1))) :
    CauchySeq u ∧ ∃ x, Tendsto u atTop (𝓝 x) ∧ ∀ n : ℕ, dist (u n) x ≤ r/2^n := by
  have control (n : ℕ) : dist (u n) (u (n+1)) ≤ r/2/2^n := by
    rw [dist_comm, div_div, mul_comm (2 : ℝ) (2 ^ n), ← pow_succ]
    exact (mem_ball.mp (steps n)).le
  have cauchy := cauchySeq_of_le_geometric_two control
  obtain ⟨x, limit⟩ := cauchySeq_tendsto_of_complete cauchy
  exact ⟨cauchy, x, limit, dist_le_of_le_geometric_two_of_tendsto control limit⟩
abbrev GeometricBallChainConverges := @p185_l16

theorem p185_l24 {u : ℕ → X} {x : X} (limit : Tendsto u atTop (𝓝 x))
    {r : ℕ → ℝ} (shrinking : Tendsto r atTop (𝓝 0)) {U : Set X}
    (opened : IsOpen U) (inside : x ∈ U) :
    ∀ᶠ n in atTop, ball (u n) (r n) ⊆ U := by
  obtain ⟨δ, positive, within⟩ := Metric.isOpen_iff.mp opened x inside
  filter_upwards [limit.eventually (ball_mem_nhds x (half_pos positive)),
    shrinking.eventually (gt_mem_nhds (half_pos positive))] with n near small
  intro y contained
  apply within
  rw [mem_ball] at near contained ⊢
  linarith [dist_triangle y (u n) x]
abbrev ShrinkingBallsEnterLimitNeighborhood := @p185_l24

end Vasudeva.MetricSpaces.Chapter05
