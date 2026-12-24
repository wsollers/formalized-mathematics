import Zorich.MathematicalAnalysis2.Chapter09.Completeness
import Zorich.MathematicalAnalysis2.Chapter09.Germs
import Zorich.MathematicalAnalysis1.Chapter03.Oscillation

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology
open scoped ENNReal
open Zorich.MathematicalAnalysis1

variable {X Y Z : Type*} {B : FilterBasis X}

-- PDF 45:28–40. A whole base member must map into the prescribed open neighborhood.
theorem definition_9_6_1 [TopologicalSpace Y] (f : X → Y) (B : FilterBasis X) (A : Y) :
    Tendsto f B.filter (𝓝 A) ↔
      ∀ V, definition_9_2_5 A V → ∃ U ∈ B, f '' U ⊆ V := by
  rw [B.hasBasis.tendsto_iff (nhds_basis_opens A)]
  simp_rw [image_subset_iff]
  simp only [definition_9_2_5, and_comm, subset_def, mem_preimage, id_eq]

-- PDF 45:41–52. Delete a from the source neighborhood before taking its image.
theorem p045_l41 [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (a : X) (A : Y) :
    Tendsto f (𝓝[≠] a) (𝓝 A) ↔ ∀ V, definition_9_2_5 A V →
      ∃ U, definition_9_2_5 a U ∧ f '' (U \ {a}) ⊆ V := by
  rw [(nhdsWithin_basis_open a _).tendsto_iff (nhds_basis_opens A)]
  simp_rw [image_subset_iff]
  simp only [definition_9_2_5, and_comm, subset_def, mem_preimage, sdiff_eq]

-- PDF 46:3–9. Positive distance is the metric form of the deletion.
theorem p046_l03 [MetricSpace X] [MetricSpace Y] (f : X → Y) (a : X) (A : Y) :
    Tendsto f (𝓝[≠] a) (𝓝 A) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ x, 0 < dist a x ∧ dist a x < δ → dist A (f x) < ε := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  simp only [mem_compl_iff, mem_singleton_iff, dist_comm a, dist_comm A, dist_pos, and_imp]

-- PDF 46:10–14. Reduce convergence to a numerical limit.
theorem p046_l10 [MetricSpace X] [MetricSpace Y] (f : X → Y) (a : X) (A : Y) :
    Tendsto f (𝓝[≠] a) (𝓝 A) ↔ Tendsto (fun x => dist A (f x)) (𝓝[≠] a) (𝓝 0) := by
  simp_rw [dist_comm A]
  exact tendsto_iff_dist_tendsto_zero

-- PDF 46:20–21. At inseparable points the two neighborhood systems have
-- a common proper refinement. The identity over it has both limits.
theorem p046_l20 (Y : Type*) [TopologicalSpace Y] (failure : ¬ T2Space Y) :
    ∃ B : FilterBasis Y, B.filter.NeBot ∧
      ∃ a b : Y, a ≠ b ∧ Tendsto id B.filter (𝓝 a) ∧ Tendsto id B.filter (𝓝 b) := by
  rw [t2Space_iff_disjoint_nhds, Pairwise] at failure
  push Not at failure
  obtain ⟨a, b, different, overlap⟩ := failure
  refine ⟨(𝓝 a ⊓ 𝓝 b).asBasis, ?_⟩
  rw [asBasis_filter]
  exact ⟨⟨fun empty => overlap (disjoint_iff.mpr empty)⟩, a, b, different,
    tendsto_id'.mpr inf_le_left, tendsto_id'.mpr inf_le_right⟩

-- PDF 46:21–23. Two base members must meet, contradicting separation of their images.
theorem p046_l21 [TopologicalSpace Y] [T2Space Y] [B.filter.NeBot]
    {f : X → Y} {a b : Y} (first : Tendsto f B.filter (𝓝 a))
    (second : Tendsto f B.filter (𝓝 b)) : a = b := by
  by_contra distinct
  obtain ⟨U, V, left, right, separate⟩ :=
    (definition_9_2_6 Y).mp inferInstance a b distinct
  obtain ⟨S, memberS, imageS⟩ := (definition_9_6_1 _ _ _).mp first U left
  obtain ⟨T, memberT, imageT⟩ := (definition_9_6_1 _ _ _).mp second V right
  obtain ⟨x, inS, inT⟩ :=
    Filter.nonempty_of_mem (inter_mem (B.mem_filter_of_mem memberS) (B.mem_filter_of_mem memberT))
  exact Set.disjoint_left.mp separate (imageS (mem_image_of_mem f inS))
    (imageT (mem_image_of_mem f inT))

-- PDF 46:24–29. Global and ultimate boundedness use different image sets.
def p046_l24 [MetricSpace Y] (f : X → Y) := Bornology.IsBounded (range f)

def p046_l27 [MetricSpace Y] (f : X → Y) (B : FilterBasis X) :=
  ∃ U ∈ B, Bornology.IsBounded (f '' U)

-- PDF 46:30–32. A single bounded neighborhood of the limit suffices.
theorem p046_l30 [MetricSpace Y] {f : X → Y} {A : Y}
    (limit : Tendsto f B.filter (𝓝 A)) : p046_l27 f B := by
  obtain ⟨U, member, inside⟩ := (definition_9_6_1 _ _ _).mp limit (Metric.ball A 1)
    ⟨Metric.isOpen_ball, Metric.mem_ball_self one_pos⟩
  exact ⟨U, member, Metric.isBounded_ball.subset inside⟩

-- PDF 46:34–45. As in Volume I, §3.2, Theorem 5, pull back one base member.
theorem proposition_9_6_1 [TopologicalSpace Z] {C : FilterBasis Y}
    {g : Y → Z} {f : X → Y} {A : Z} (limit : Tendsto g C.filter (𝓝 A))
    (refines : ∀ V ∈ C, ∃ U ∈ B, f '' U ⊆ V) : Tendsto (g ∘ f) B.filter (𝓝 A) := by
  apply limit.comp
  rw [B.hasBasis.tendsto_iff C.hasBasis]
  simpa [image_subset_iff, subset_def] using refines

-- PDF 47:3–7. Take the extended supremum so unbounded images are allowed.
theorem definition_9_6_2 [MetricSpace Y] (f : X → Y) (E : Set X) :
    Chapter03.osc f E = ⨆ x ∈ E, ⨆ y ∈ E, ENNReal.ofReal (dist (f x) (f y)) := by
  simp only [Chapter03.osc, Metric.ediam, iSup_image, edist_dist]

-- PDF 47:9–17. Use the metric form of Volume I, §3.2, Theorem 4.
theorem proposition_9_6_2 [MetricSpace Y] [CompleteSpace Y] [B.filter.NeBot] (f : X → Y) :
    (∃ A, Tendsto f B.filter (𝓝 A)) ↔
      ∀ ε : ℝ, 0 < ε → ∃ U ∈ B, Chapter03.osc f U < ENNReal.ofReal ε := by
  rw [Chapter03.p152_l29]
  constructor
  · exact fun small ε positive => small _ (ENNReal.ofReal_pos.mpr positive)
  intro small ε positive
  obtain ⟨δ, pos, less⟩ := exists_between positive
  obtain ⟨U, member, bound⟩ := small δ.toReal (ENNReal.toReal_pos pos.ne' (ne_top_of_lt less))
  rw [ENNReal.ofReal_toReal (ne_top_of_lt less)] at bound
  exact ⟨U, member, bound.trans less⟩

-- PDF 47:18–19. The triangle inequality gives necessity without completeness.
theorem p047_l18 [MetricSpace Y] {f : X → Y} {A : Y} (limit : Tendsto f B.filter (𝓝 A)) :
    ∀ ε : ℝ, 0 < ε → ∃ U ∈ B, Chapter03.osc f U < ENNReal.ofReal ε := by
  intro ε positive
  obtain ⟨U, member, inside⟩ := (definition_9_6_1 _ _ _).mp limit (Metric.ball A (ε/4))
    ⟨Metric.isOpen_ball, Metric.mem_ball_self (by positivity)⟩
  refine ⟨U, member, lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_ofReal_iff positive |>.mpr
    (show ε/2 < ε by linarith))⟩
  apply Metric.ediam_image_le_iff.mpr
  intro x hx y hy
  have left := Metric.mem_ball.mp (inside (mem_image_of_mem f hx))
  have right := Metric.mem_ball.mp (inside (mem_image_of_mem f hy))
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  linarith [dist_triangle_right (f x) (f y) A]

-- PDF 47:19–20. A nonconvergent Cauchy sequence witnesses failure of sufficiency.
theorem p047_l20 (Y : Type*) [MetricSpace Y] (incomplete : ¬ CompleteSpace Y) :
    ∃ (x : ℕ → Y) (B : FilterBasis ℕ), B.filter = atTop ∧
      (∀ ε : ℝ, 0 < ε → ∃ U ∈ B, Chapter03.osc x U < ENNReal.ofReal ε) ∧
      ¬ ∃ A, Tendsto x B.filter (𝓝 A) := by
  rw [definition_9_5_3] at incomplete
  push Not at incomplete
  obtain ⟨x, cauchy, diverges⟩ := incomplete
  let tails := (atTop_basis_Ioi (α := ℕ)).isBasis.filterBasis
  have generated : tails.filter = atTop := atTop_basis_Ioi.filter_eq
  refine ⟨x, tails, generated, ?_, by rw [generated]; exact diverges⟩
  intro ε positive
  obtain ⟨N, close⟩ := (definition_9_5_1 x).mp cauchy (ε/2) (by positivity)
  refine ⟨Ioi N, ⟨N, trivial, rfl⟩,
    lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_ofReal_iff positive |>.mpr (show ε/2 < ε by linarith))⟩
  apply Metric.ediam_image_le_iff.mpr
  intro m hm n hn
  rw [edist_dist]
  exact ENNReal.ofReal_le_ofReal (close m hm n hn).le

abbrev MappingLimitOverBase := @definition_9_6_1
abbrev LimitOverDeletedNeighborhoods := @p045_l41
abbrev MetricDeletedLimit := @p046_l03
abbrev DistanceToLimitTendsToZero := @p046_l10
abbrev TwoLimitsInNonHausdorffSpace := @p046_l20
abbrev UniqueLimitInHausdorffSpace := @p046_l21
abbrev BoundedMapping := @p046_l24
abbrev UltimatelyBoundedMapping := @p046_l27
abbrev LimitImpliesUltimateBoundedness := @p046_l30
abbrev LimitOfCompositeMapping := @proposition_9_6_1
abbrev OscillationOfMapping := @definition_9_6_2
abbrev CauchyCriterionForMappingLimit := @proposition_9_6_2
abbrev SmallOscillationFromLimit := @p047_l18
abbrev FailureOfOscillationCriterionWithoutCompleteness := @p047_l20

end
end Zorich.MathematicalAnalysis2.Chapter09
