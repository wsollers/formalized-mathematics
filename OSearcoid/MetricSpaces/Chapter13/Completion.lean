import OSearcoid.MetricSpaces.Chapter13.Spaces

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter13

open Set Metric Filter Chapter02 Chapter04 Chapter06 Chapter07
open scoped Topology
universe u

private def smallNeighborhoods {Z Y : Type*} [MetricSpace Z] [MetricSpace Y]
    {S : Set Z} (chart : S ≃ₜ Y) (n : ℕ) : Set Z :=
  ⋃₀ {U : Set Z | IsOpen U ∧ ∀ a b : S, a.val ∈ U → b.val ∈ U →
    dist (chart a) (chart b) < reciprocal n}

private theorem smallNeighborhoodsCover {Z Y : Type*} [MetricSpace Z] [MetricSpace Y]
    {S : Set Z} (chart : S ≃ₜ Y) (n : ℕ) : S ⊆ smallNeighborhoods chart n := by
  intro x member
  let center : S := ⟨x, member⟩
  let patch := chart ⁻¹' ball (chart center) (reciprocal n / 2)
  have regular : IsOpen patch := isOpen_ball.preimage chart.continuous
  obtain ⟨U, opened, trace⟩ := isOpen_induced_iff.mp regular
  have contains : center ∈ patch := mem_ball_self (half_pos (reciprocalBounds n).1)
  rw [← trace] at contains
  refine mem_sUnion.mpr ⟨U, ⟨opened, ?_⟩, contains⟩
  intro a b left right
  have near (z : S) (inside : z.val ∈ U) : dist (chart z) (chart center) < reciprocal n/2 :=
    mem_ball.mp (show z ∈ patch by rw [← trace]; exact inside)
  linarith [near a left, near b right, dist_triangle_right (chart a) (chart b) (chart center)]

theorem p258_l07_necessary {Z Y : Type*} [MetricSpace Z] [MetricSpace Y] [CompleteSpace Y]
    {S : Set Z} (dense : Dense S) (chart : S ≃ₜ Y) :
    ∃ opens : ℕ → Set Z, (∀ n, IsOpen (opens n) ∧ Dense (opens n)) ∧ S = ⋂ n, opens n := by
  refine ⟨smallNeighborhoods chart, fun n =>
    ⟨isOpen_sUnion fun _ member => member.1, dense.mono (smallNeighborhoodsCover chart n)⟩,
    Subset.antisymm (subset_iInter (smallNeighborhoodsCover chart)) ?_⟩
  intro z member
  obtain ⟨sequence, inside, limit⟩ := mem_closure_iff_seq_limit.mp (dense z)
  let lifted (j : ℕ) : S := ⟨sequence j, inside j⟩
  have cauchy : CauchySeq (fun j => chart (lifted j)) := by
    apply Metric.cauchySeq_iff.mpr
    intro ε positive
    obtain ⟨n, tiny⟩ := (example_6_1_7.eventually (gt_mem_nhds positive)).exists
    obtain ⟨U, ⟨opened, bound⟩, contains⟩ := mem_sUnion.mp (mem_iInter.mp member n)
    obtain ⟨N, eventuallyInside⟩ := eventually_atTop.mp (limit.eventually (opened.mem_nhds contains))
    exact ⟨N, fun i hi j hj => (bound (lifted i) (lifted j)
      (eventuallyInside i hi) (eventuallyInside j hj)).trans tiny⟩
  obtain ⟨y, converges⟩ := cauchySeq_tendsto_of_complete cauchy
  have back : Tendsto sequence atTop (𝓝 (chart.symm y).val) := by
    simpa [Function.comp_def, lifted] using
      ((continuous_subtype_val.comp chart.symm.continuous).tendsto y).comp converges
  exact (tendsto_nhds_unique limit back).symm ▸ (chart.symm y).property
abbrev DenseCompletelyMetrizableCopiesAreCountableIntersectionsOfDenseOpens :=
  @p258_l07_necessary

theorem p258_l07 {X Z : Type u} [space : MetricSpace X] [MetricSpace Z] [CompleteSpace Z]
    {embed : X → Z} (copy : Isometry embed) (dense : DenseRange embed) :
    (∃ Y : Type u, ∃ metric : MetricSpace Y, completeFor metric ∧ @HomeomorphicSpaces X Y space metric) ↔
      ∃ opens : ℕ → Set Z, (∀ n, IsOpen (opens n) ∧ Dense (opens n)) ∧
        range embed = ⋂ n, opens n := by
  let chart := copy.isEmbedding.toHomeomorph
  constructor
  · rintro ⟨Y, metric, complete, ⟨pairing⟩⟩
    letI := metric
    haveI : CompleteSpace Y := complete
    exact p258_l07_necessary dense (chart.symm.trans pairing)
  rintro ⟨opens, regular, cover⟩
  have enhanced := exercise_13_2 (countable_range opens)
    (forall_mem_range.mpr fun n => (regular n).1)
  rw [sInter_range, ← cover] at enhanced
  obtain ⟨metric, same, complete⟩ := enhanced
  obtain ⟨identity⟩ := p257_l04_topological same
  exact ⟨range embed, metric, complete,
    ⟨@Homeomorph.trans _ _ _ _ _ (underlyingTopology metric) chart
      (@Homeomorph.symm _ _ (underlyingTopology metric) _ identity)⟩⟩
abbrev CompleteMetrizabilityIsTheDenseOpenIntersectionConditionInACompletion := @p258_l07

end OSearcoid.MetricSpaces.Chapter13
