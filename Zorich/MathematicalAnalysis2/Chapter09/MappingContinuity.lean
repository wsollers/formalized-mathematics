import Zorich.MathematicalAnalysis2.Chapter09.MappingLimits
import Mathlib.Analysis.Oscillation
import Mathlib.Topology.Homeomorph.Defs

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology
open scoped ENNReal
open Zorich.MathematicalAnalysis1

variable {X Y Z : Type*}

section Topological
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

-- PDF 47:23–35. Retain the point itself in the neighborhood.
theorem definition_9_6_3 (f : X → Y) (a : X) :
    ContinuousAt f a ↔ ∀ V, definition_9_2_5 (f a) V →
      ∃ U, definition_9_2_5 a U ∧ f '' U ⊆ V := by
  rw [ContinuousAt, (nhds_basis_opens a).tendsto_iff (nhds_basis_opens (f a))]
  simp_rw [image_subset_iff]
  simp only [definition_9_2_5, and_comm, subset_def, mem_preimage]

-- PDF 47:45–47. The unbundled set of maps is convenient for preimages.
theorem definition_9_6_4 (f : X → Y) :
    Continuous f ↔ ∀ a, ContinuousAt f a := continuous_iff_continuousAt

def p047_l47 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] : Set (X → Y) :=
  {f | Continuous f}

-- PDF 48:3–30. Every point in an open preimage has an open neighborhood
-- contained in it. In reverse, take the whole preimage as the neighborhood.
theorem theorem_9_6_1 (f : X → Y) :
    (Continuous f ↔ ∀ V, IsOpen V → IsOpen (f ⁻¹' V)) ∧
    (Continuous f ↔ ∀ F, IsClosed F → IsClosed (f ⁻¹' F)) := by
  have openCriterion : Continuous f ↔ ∀ V, IsOpen V → IsOpen (f ⁻¹' V) := by
    rw [definition_9_6_4]
    constructor
    · intro continuous V opened
      apply isOpen_iff_mem_nhds.mpr
      intro a inside
      obtain ⟨U, around, into⟩ := (definition_9_6_3 f a).mp (continuous a) V ⟨opened, inside⟩
      exact mem_nhds_iff.mpr ⟨U, image_subset_iff.mp into, around⟩
    intro preimages a
    apply (definition_9_6_3 f a).mpr
    intro V around
    exact ⟨f ⁻¹' V, ⟨preimages V around.1, around.2⟩, image_preimage_subset f V⟩
  refine ⟨openCriterion, openCriterion.trans ?_⟩
  constructor
  · intro preimages F closed
    exact isOpen_compl_iff.mp (preimages Fᶜ closed.isOpen_compl)
  intro preimages V opened
  exact isClosed_compl_iff.mp (preimages Vᶜ opened.isClosed_compl)

-- PDF 48:31–34. The equivalence supplies the bijection and its inverse.
theorem definition_9_6_5 (e : X ≃ Y) :
    (∃ h : X ≃ₜ Y, h.toEquiv = e) ↔ Continuous e ∧ Continuous e.symm := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h.continuous, h.symm.continuous⟩
  rintro ⟨forward, backward⟩
  exact ⟨⟨e, forward, backward⟩, rfl⟩

def definition_9_6_6 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :=
  Nonempty (X ≃ₜ Y)

-- PDF 48:37–40. Apply Theorem 1 to each direction of the homeomorphism.
theorem p048_l37 (h : X ≃ₜ Y) (G : Set X) : IsOpen G ↔ IsOpen (h '' G) := by
  constructor
  · intro opened
    rw [h.image_eq_preimage_symm]
    exact (theorem_9_6_1 h.symm).1.mp h.symm.continuous G opened
  intro opened
  have pulledBack := (theorem_9_6_1 h).1.mp h.continuous _ opened
  rwa [h.preimage_image] at pulledBack

-- PDF 48:41–44. Identity, inverse and composition, as for isometry in §9.5.
theorem p048_l41 (X : Type*) [TopologicalSpace X] : definition_9_6_6 X X :=
  ⟨Homeomorph.refl X⟩

theorem p048_l42 (h : definition_9_6_6 X Y) : definition_9_6_6 Y X :=
  h.elim fun e => ⟨e.symm⟩

theorem p048_l43 (h : definition_9_6_6 X Y) (k : definition_9_6_6 Y Z) :
    definition_9_6_6 X Z :=
  h.elim fun e => k.elim fun d => ⟨e.trans d⟩

-- PDF 48:48–56. Use the bases of open neighborhoods in Proposition 1.
theorem proposition_9_6_3 {f : X → Y} {g : Y → Z} {a : X} {b : Y}
    (outer : ContinuousAt g b) (inner : ContinuousAt f a) (value : f a = b) :
    ContinuousAt (g ∘ f) a := by
  subst b
  let source := (nhds_basis_opens a).isBasis.filterBasis
  let target := (nhds_basis_opens (f a)).isBasis.filterBasis
  have first : source.filter = 𝓝 a := (nhds_basis_opens a).filter_eq
  have second : target.filter = 𝓝 (f a) := (nhds_basis_opens (f a)).filter_eq
  change Tendsto (g ∘ f) (𝓝 a) (𝓝 (g (f a)))
  rw [← first]
  apply proposition_9_6_1 (C := target) (by rw [second]; exact outer)
  rintro _ ⟨V, ⟨inside, opened⟩, rfl⟩
  obtain ⟨U, around, into⟩ := (definition_9_6_3 f a).mp inner V ⟨opened, inside⟩
  exact ⟨U, ⟨U, ⟨around.2, around.1⟩, rfl⟩, into⟩

end Topological

-- PDF 47:36–44. There is no puncture in the epsilon-delta condition.
theorem p047_l36 [MetricSpace X] [MetricSpace Y] (f : X → Y) (a : X) :
    ContinuousAt f a ↔ ∀ ε > 0, ∃ δ > 0, ∀ x, dist a x < δ → dist (f a) (f x) < ε := by
  simp_rw [dist_comm a, dist_comm (f a)]
  exact Metric.continuousAt_iff

-- PDF 49:3–8. Apply ultimate boundedness to the base of open neighborhoods.
theorem proposition_9_6_4 [TopologicalSpace X] [MetricSpace Y] {f : X → Y} {a : X}
    (continuous : ContinuousAt f a) :
    ∃ U, definition_9_2_5 a U ∧ Bornology.IsBounded (f '' U) := by
  let source := (nhds_basis_opens a).isBasis.filterBasis
  have generated : source.filter = 𝓝 a := (nhds_basis_opens a).filter_eq
  have limit : Tendsto f source.filter (𝓝 (f a)) := by rw [generated]; exact continuous
  obtain ⟨_, ⟨U, ⟨inside, opened⟩, rfl⟩, bounded⟩ := p046_l30 limit
  exact ⟨U, ⟨opened, inside⟩, bounded⟩

section Metric
variable [MetricSpace X] [MetricSpace Y]

-- PDF 49:9–19. As in Volume I, compare the infimum over neighborhoods
-- with the diameters for all sufficiently small positive radii.
theorem p049_l09 (f : X → Y) (a : X) :
    Tendsto (fun r => Chapter03.osc f (Metric.ball a r)) (𝓝[>] 0) (𝓝 (oscillation f a)) := by
  apply tendsto_order.mpr
  constructor
  · intro b below
    filter_upwards [self_mem_nhdsWithin] with r positive
    exact below.trans_le (biInf_le Metric.ediam (mem_map.mpr
      (mem_of_superset (Metric.ball_mem_nhds a positive) (subset_preimage_image f _))))
  intro b above
  simp only [oscillation, iInf_lt_iff] at above
  obtain ⟨S, member, small⟩ := above
  obtain ⟨r, positive, inside⟩ := Metric.mem_nhds_iff.mp (mem_map.mp member)
  filter_upwards [Ioo_mem_nhdsGT positive] with s hs
  exact (Metric.ediam_mono (image_subset_iff.mpr
    ((Metric.ball_subset_ball hs.2.le).trans inside))).trans_lt small

-- PDF 49:20–24. Small oscillation controls each distance from the central value.
theorem proposition_9_6_5 (f : X → Y) (a : X) : ContinuousAt f a ↔ oscillation f a = 0 := by
  constructor
  · intro continuous
    have limit : Tendsto f (𝓝 a).asBasis.filter (𝓝 (f a)) := by
      rw [asBasis_filter]
      exact continuous
    apply bot_unique
    apply le_of_forall_gt
    intro b positive
    obtain ⟨δ, pos, less⟩ := exists_between positive
    obtain ⟨U, member, small⟩ :=
      p047_l18 limit δ.toReal (ENNReal.toReal_pos pos.ne' (ne_top_of_lt less))
    rw [ENNReal.ofReal_toReal (ne_top_of_lt less)] at small
    have near : U ∈ 𝓝 a := member
    exact (biInf_le Metric.ediam (mem_map.mpr
      (mem_of_superset near (subset_preimage_image f U)))).trans_lt (small.trans less)
  intro zero
  apply Metric.continuousAt_iff.mpr
  intro ε positive
  have small := (p049_l09 f a).eventually
    (gt_mem_nhds (zero.trans_lt (ENNReal.ofReal_pos.mpr positive)))
  obtain ⟨r, width, pos⟩ := (small.and self_mem_nhdsWithin).exists
  refine ⟨r, pos, fun x inside => ?_⟩
  have bound := (Metric.edist_le_ediam_of_mem
    (mem_image_of_mem f (Metric.mem_ball.mpr inside))
    (mem_image_of_mem f (Metric.mem_ball_self pos))).trans_lt width
  rw [edist_dist] at bound
  exact (ENNReal.ofReal_lt_ofReal_iff positive).mp bound

end Metric

abbrev ContinuityAtPoint := @definition_9_6_3
abbrev MetricContinuityAtPoint := @p047_l36
abbrev ContinuousAtEveryPoint := @definition_9_6_4
abbrev ContinuousMappings := @p047_l47
abbrev OpenAndClosedPreimageCriteria := @theorem_9_6_1
abbrev ContinuousBijectionWithContinuousInverse := @definition_9_6_5
abbrev HomeomorphicSpaces := @definition_9_6_6
abbrev HomeomorphicOpenSets := @p048_l37
abbrev HomeomorphismReflexive := @p048_l41
abbrev HomeomorphismSymmetric := @p048_l42
abbrev HomeomorphismTransitive := @p048_l43
abbrev ContinuousCompositionAtPoint := @proposition_9_6_3
abbrev BoundedNearContinuityPoint := @proposition_9_6_4
abbrev LimitOfBallOscillations := @p049_l09
abbrev VanishingPointOscillation := @proposition_9_6_5

end
end Zorich.MathematicalAnalysis2.Chapter09
