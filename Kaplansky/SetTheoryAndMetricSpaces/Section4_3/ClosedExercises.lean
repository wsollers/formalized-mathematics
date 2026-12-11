import Kaplansky.SetTheoryAndMetricSpaces.Section4_3.ClosedSets
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.NormNum

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_3
open Set Filter
open scoped Topology
universe u

theorem exercise_1 {α : Type u} [MetricSpace α] {s : ℕ → α} {x y : α}
    (hx : Tendsto s atTop (nhds x)) (hy : Tendsto s atTop (nhds y)) : x = y :=
  tendsto_nhds_unique hx hy
abbrev UniqueSequenceLimit := @exercise_1

theorem exercise_2 {α : Type u} [MetricSpace α] (s : ℕ → α) (x : α) :
    Tendsto s atTop (nhds x) ↔ Tendsto (fun n => dist (s n) x) atTop (nhds 0) :=
  tendsto_iff_dist_tendsto_zero
abbrev ConvergenceIffDistanceToZero := @exercise_2

theorem exercise_3 {α : Type u} [MetricSpace α] (A B : Set α) :
    (A ⊆ B → closure A ⊆ closure B) ∧ closure (A ∪ B) = closure A ∪ closure B ∧
    (∃ C D : Set ℝ, closure (C ∩ D) ≠ closure C ∩ closure D) := by
  refine ⟨closure_mono, closure_union, Iio 0, Ioi 0, ?_⟩
  intro h
  have hz : (0 : ℝ) ∈ closure (Iio 0) ∩ closure (Ioi 0) := by simp
  rw [← h] at hz
  have he : Iio (0 : ℝ) ∩ Ioi 0 = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_empty_iff_false, iff_false]
    exact fun hx => (lt_asymm hx.1 hx.2)
  simp [he] at hz
abbrev ClosureOperations := @exercise_3

theorem exercise_4 {α : Type u} [MetricSpace α] {x y : α} (h : x ≠ y) :
    ∃ U : Set α, x ∈ U ∧ IsOpen U ∧ ∃ V : Set α,
      y ∈ V ∧ IsOpen V ∧ Disjoint (closure U) (closure V) :=
  exists_open_nhds_disjoint_closure h
abbrev DisjointClosedNeighborhoods := @exercise_4

theorem exercise_5 {α : Type u} [MetricSpace α] (A : Set α) (x : α) :
    (AccPt x (𝓟 A) ↔ ∃ s : ℕ → α, (∀ n, s n ∈ A ∧ s n ≠ x) ∧
      Tendsto s atTop (nhds x)) ∧
    (AccPt x (𝓟 A) → ∃ s : ℕ → α, (∀ n, s n ∈ A ∧ s n ≠ x) ∧
      Tendsto s atTop (nhds x) ∧ StrictAnti (fun n => dist (s n) x)) := by
  have hc : AccPt x (𝓟 A) ↔ ∃ s : ℕ → α, (∀ n, s n ∈ A ∧ s n ≠ x) ∧
      Tendsto s atTop (nhds x) := by
    rw [limitPointClosureCriterion, mem_closure_iff_seq_limit]
    simp only [Set.mem_sdiff, mem_singleton_iff]
  refine ⟨hc, fun hx => ?_⟩
  obtain ⟨s, hs, hlim⟩ := hc.mp hx
  let D : Set ℝ := (fun y => dist y x) '' (A \ {x})
  have hD : (0 : ℝ) ∈ closure D := by
    apply mem_closure_of_tendsto (tendsto_iff_dist_tendsto_zero.mp hlim)
    exact Eventually.of_forall fun n => ⟨s n, hs n, rfl⟩
  have hglb : IsGLB D 0 := isGLB_of_mem_closure (by rintro _ ⟨y, hy, rfl⟩; exact dist_nonneg) hD
  have hzero : (0 : ℝ) ∉ D := by
    rintro ⟨y, hy, he⟩
    exact hy.2 (dist_eq_zero.mp he)
  obtain ⟨d, hdanti, _, hdlim, hdmem⟩ :=
    hglb.exists_seq_strictAnti_tendsto_of_notMem hzero ⟨dist (s 0) x, s 0, hs 0, rfl⟩
  choose t ht htd using hdmem
  refine ⟨t, ht, tendsto_iff_dist_tendsto_zero.mpr ?_, ?_⟩
  · simpa only [htd] using hdlim
  · simpa only [htd] using hdanti
abbrev LimitPointStrictDistanceSequence := @exercise_5

theorem exercise_6 {α : Type u} [MetricSpace α] (x : α) (r s : ℝ) :
    IsClosed (Metric.closedBall x r) ∧ IsClosed (Metric.sphere x r) ∧
      IsClosed {y | r ≤ dist y x ∧ dist y x ≤ s} :=
  ⟨Metric.isClosed_closedBall, Metric.isClosed_sphere,
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const)⟩
abbrev ClosedBallsSpheresAnnuli := @exercise_6

theorem exercise_7 {α : Type u} [MetricSpace α] (x : α) : IsClosed ({x} : Set α) :=
  isClosed_singleton
abbrev SingletonClosed := @exercise_7

theorem exercise_8 {α : Type u} [MetricSpace α] (A : Set α) :
    Metric.ediam (closure A) = Metric.ediam A := Metric.ediam_closure A
abbrev ClosurePreservesDiameter := @exercise_8

theorem exercise_9 {α : Type u} [MetricSpace α] (A : Set α) :
    (∀ U : Set α, IsOpen U → IsOpen ((Subtype.val : A → α) ⁻¹' U)) ∧
    (∀ F : Set α, IsClosed F → IsClosed ((Subtype.val : A → α) ⁻¹' F)) ∧
    (∀ U : Set A, IsOpen U ↔ ∃ V : Set α, IsOpen V ∧ Subtype.val ⁻¹' V = U) ∧
    (∀ F : Set A, IsClosed F ↔ ∃ G : Set α, IsClosed G ∧ Subtype.val ⁻¹' G = F) :=
  ⟨fun _ h => h.preimage continuous_subtype_val, fun _ h => h.preimage continuous_subtype_val,
    fun _ => isOpen_induced_iff, fun _ => isClosed_induced_iff⟩
abbrev SubspaceOpenClosedSets := @exercise_9

end Kaplansky.SetTheoryAndMetricSpaces.Section4_3
