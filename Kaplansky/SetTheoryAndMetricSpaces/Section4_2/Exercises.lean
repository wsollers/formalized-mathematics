import Kaplansky.SetTheoryAndMetricSpaces.Section4_2.OpenSets
import Mathlib.Topology.NatEmbedding
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_2
open Set Filter
open scoped Topology Classical
universe u

theorem exercise_1 {α : Type u} [MetricSpace α] :
    (∀ x : α, IsOpen ({x}ᶜ : Set α)) ∧
    (∀ S : Set α, ∃ T : Set (Set α), (∀ U ∈ T, IsOpen U) ∧ S = ⋂₀ T) := by
  refine ⟨fun x => isClosed_singleton.isOpen_compl, ?_⟩
  intro S
  refine ⟨{U | ∃ x ∉ S, U = {x}ᶜ}, ?_, ?_⟩
  · rintro U ⟨x, _, rfl⟩; exact isClosed_singleton.isOpen_compl
  · ext x
    constructor
    · intro hx
      apply mem_sInter.mpr
      rintro U ⟨y, hy, rfl⟩
      simpa using (show x ≠ y from fun h => hy (h ▸ hx))
    · intro hx
      by_contra hn
      have hh := mem_sInter.mp hx ({x}ᶜ) ⟨x, hn, rfl⟩
      simp at hh
abbrev PointComplementsAndOpenIntersections := @exercise_1

theorem exercise_2 {α : Type u} [MetricSpace α] {x y : α} (h : x ≠ y) :
    ∃ U V : Set α, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V := by
  obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation h
  exact ⟨U,V,hU,hV,hx,hy,hd⟩
abbrev DisjointNeighborhoods := @exercise_2

theorem exercise_3 (α : Type u) [MetricSpace α]
    (h : ∀ T : Set (Set α), (∀ U ∈ T, IsOpen U) → IsOpen (⋂₀ T)) :
    DiscreteTopology α := by
  apply discreteTopology_iff_forall_isOpen.mpr
  intro S
  obtain ⟨T, hT, rfl⟩ := (exercise_1 (α := α)).2 S
  exact h T hT
abbrev ArbitraryOpenIntersectionsForceDiscrete := exercise_3

theorem exercise_4 (α : Type u) [MetricSpace α]
    (h : ∀ a b : α, dist a b = if a = b then 0 else 1) : DiscreteTopology α := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  apply Metric.isOpen_iff.mpr
  intro y hy
  obtain rfl := mem_singleton_iff.mp hy
  refine ⟨1, by norm_num, ?_⟩
  intro z hz
  by_cases he : z = y
  · exact he
  · simp [Metric.mem_ball, h, he] at hz
abbrev DiscreteMetricTopology := exercise_4

theorem exercise_5 (x : ℝ) : ¬ IsOpen ({x} : Set ℝ) := not_isOpen_singleton x
abbrev RealHasNoIsolatedPoints := exercise_5

theorem exercise_6 {α : Type u} [MetricSpace α] {A : Set α}
    (hA : A.Finite) (ho : IsOpen A) {x : α} (hx : x ∈ A) : IsOpen ({x} : Set α) :=
  isOpen_singleton_of_finite_mem_nhds x (ho.mem_nhds hx) hA
abbrev FiniteOpenSetsHaveIsolatedPoints := @exercise_6

theorem exercise_7 {α : Type u} [MetricSpace α] (x : α) (r s : ℝ) :
    IsOpen {y : α | r < dist x y ∧ dist x y < s} :=
  (isOpen_lt continuous_const (continuous_const.dist continuous_id)).inter
    (isOpen_lt (continuous_const.dist continuous_id) continuous_const)
abbrev OpenAnnulus := @exercise_7

theorem exercise_8 {α : Type u} [MetricSpace α] (x : α) :
    ¬ IsOpen ({x} : Set α) ↔ ∀ N : Set α, N ∈ nhds x → N.Infinite := by
  constructor
  · intro h N hN hf
    exact h (isOpen_singleton_of_finite_mem_nhds x hN hf)
  · intro h ho
    exact h {x} (ho.mem_nhds (by simp)) (finite_singleton x)
abbrev NonisolatedIffInfiniteNeighborhoods := @exercise_8

theorem exercise_9 (α : Type u) [MetricSpace α] [Infinite α] :
    ∃ U : Set α, IsOpen U ∧ U.Infinite ∧ Uᶜ.Infinite := by
  obtain ⟨U, hi, ho, hd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint α
  refine ⟨U 0, ho 0, hi 0, (hi 1).mono ?_⟩
  intro x hx
  exact fun hx0 => Set.disjoint_left.mp (hd (show (0:ℕ) ≠ 1 by decide)) hx0 hx
abbrev InfiniteOpenCoinfiniteSet := exercise_9

theorem exercise_10 {α : Type u} [MetricSpace α] [IsUltrametricDist α]
    (x y : α) (r s : ℝ) (h : (Metric.ball x r ∩ Metric.ball y s).Nonempty) :
    Metric.ball x r ⊆ Metric.ball y s ∨ Metric.ball y s ⊆ Metric.ball x r := by
  rcases IsUltrametricDist.ball_subset_trichotomy x y r s with hxy | hyx | hd
  · exact Or.inl hxy
  · exact Or.inr hyx
  · exact (Set.not_disjoint_iff_nonempty_inter.mpr h hd).elim
abbrev UltrametricBallsNested := @exercise_10

end Kaplansky.SetTheoryAndMetricSpaces.Section4_2
