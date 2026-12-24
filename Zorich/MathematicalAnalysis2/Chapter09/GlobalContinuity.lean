import Zorich.MathematicalAnalysis2.Chapter09.MappingContinuity
import Zorich.MathematicalAnalysis2.Chapter09.CompactSets
import Zorich.MathematicalAnalysis2.Chapter09.ConnectedSets

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Filter Topology
open scoped ENNReal
open Zorich.MathematicalAnalysis1

variable {X Y : Type*}

-- PDF 49:27–38. Pull back an open cover to the compact domain,
-- then use the same finite list of indices to cover the image.
theorem theorem_9_6_2 [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} {f : X → Y} (compact : IsCompact K) (continuous : ContinuousOn f K) :
    IsCompact (f '' K) := by
  let g := K.restrict f
  have onDomain : Continuous g := continuousOn_iff_continuous_restrict.mp continuous
  rw [image_eq_range]
  apply (definition_9_3_1 _).mpr
  intro ι G opened covers
  have pullback : (univ : Set K) ⊆ ⋃ i, g ⁻¹' G i := by
    intro x _
    obtain ⟨i, inside⟩ := mem_iUnion.mp (covers (mem_range_self x))
    exact mem_iUnion.mpr ⟨i, inside⟩
  obtain ⟨indices, finite⟩ := ((proposition_9_3_1 K).mp compact).elim_finite_subcover
    (fun i => g ⁻¹' G i) (fun i => (theorem_9_6_1 g).1.mp onDomain _ (opened i)) pullback
  refine ⟨indices, ?_⟩
  rintro _ ⟨x, rfl⟩
  obtain ⟨i, member, inside⟩ := mem_iUnion₂.mp (finite (mem_univ x))
  exact mem_iUnion₂.mpr ⟨i, member, inside⟩

-- PDF 49:39–44. A compact set need not contain a point at all.
theorem corollary_9_6_1_obstruction :
    ∃ (K : Set ℝ) (f : ℝ → ℝ), IsCompact K ∧ ContinuousOn f K ∧
      ¬ ∃ x ∈ K, ∀ y ∈ K, f y ≤ f x :=
  ⟨∅, id, isCompact_empty, continuous_id.continuousOn, by simp⟩

theorem corollary_9_6_1_corrected [TopologicalSpace X] {K : Set X} {f : X → ℝ}
    (compact : IsCompact K) (inhabited : K.Nonempty) (continuous : ContinuousOn f K) :
    ∃ u ∈ K, ∃ v ∈ K, ∀ x ∈ K, f u ≤ f x ∧ f x ≤ f v := by
  have imageCompact := theorem_9_6_2 compact continuous
  have closed := lemma_9_3_1 imageCompact
  have bounded := imageCompact.isBounded
  have values := inhabited.image f
  obtain ⟨u, left, least⟩ := closed.csInf_mem values bounded.bddBelow
  obtain ⟨v, right, greatest⟩ := closed.csSup_mem values bounded.bddAbove
  refine ⟨u, left, v, right, fun x hx => ?_⟩
  rw [least, greatest]
  exact ⟨csInf_le bounded.bddBelow (mem_image_of_mem f hx),
    le_csSup bounded.bddAbove (mem_image_of_mem f hx)⟩

-- PDF 49:45–46. The ordered endpoints supply a point.
theorem p049_l45 {a b : ℝ} (ordered : a ≤ b) {f : ℝ → ℝ} (continuous : ContinuousOn f (Icc a b)) :
    ∃ u ∈ Icc a b, ∃ v ∈ Icc a b, ∀ x ∈ Icc a b, f u ≤ f x ∧ f x ≤ f v :=
  corollary_9_6_1_corrected (example_9_3_1 a b) (nonempty_Icc.mpr ordered) continuous

section Uniform
variable [MetricSpace X] [MetricSpace Y]

private theorem closeOfSmallDiameter {E : Set X} {δ : ℝ} (positive : 0 < δ)
    (small : Metric.ediam E < ENNReal.ofReal δ) {x y : X} (hx : x ∈ E) (hy : y ∈ E) :
    dist x y < δ := by
  have close := (Metric.edist_le_ediam_of_mem hx hy).trans_lt small
  rw [edist_dist] at close
  exact (ENNReal.ofReal_lt_ofReal_iff positive).mp close

-- PDF 50:3–10. Leave room for a supremum in the forward direction.
-- Conversely it suffices to test two-point sets.
theorem definition_9_6_7 (f : X → Y) : UniformContinuous f ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ E : Set X,
      Metric.ediam E < ENNReal.ofReal δ → Chapter03.osc f E < ENNReal.ofReal ε := by
  rw [Metric.uniformContinuous_iff]
  constructor
  · intro uniform ε positive
    obtain ⟨δ, pos, close⟩ := uniform (ε/2) (by positivity)
    refine ⟨δ, pos, fun E small => lt_of_le_of_lt ?_
      ((ENNReal.ofReal_lt_ofReal_iff positive).mpr (show ε/2 < ε by linarith))⟩
    apply Metric.ediam_image_le_iff.mpr
    intro x hx y hy
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (close (closeOfSmallDiameter pos small hx hy)).le
  intro uniform ε positive
  obtain ⟨δ, pos, bound⟩ := uniform ε positive
  refine ⟨δ, pos, fun x y close => ?_⟩
  have small : Metric.ediam {x, y} < ENNReal.ofReal δ := by
    rw [Metric.ediam_pair, edist_dist, ENNReal.ofReal_lt_ofReal_iff pos]
    exact close
  exact closeOfSmallDiameter positive (bound {x, y} small)
    (mem_image_of_mem f (by simp)) (mem_image_of_mem f (by simp))

-- PDF 50:11–18. Repeat the proof of Volume I, §4.2.2.
-- Cover by half-size balls so the full balls absorb nearby points.
theorem theorem_9_6_3 {f : X → Y} (compact : IsCompact (univ : Set X))
    (continuous : Continuous f) : UniformContinuous f := by
  apply (definition_9_6_7 f).mpr
  intro ε positive
  have neighborhoods (x : X) :
      ∃ r : ℝ, 0 < r ∧ Chapter03.osc f (Metric.ball x r) < ENNReal.ofReal ε := by
    have zero := (proposition_9_6_5 f x).mp (continuous.continuousAt)
    have small := (p049_l09 f x).eventually
      (gt_mem_nhds (zero.trans_lt (ENNReal.ofReal_pos.mpr positive)))
    obtain ⟨r, width, pos⟩ := (small.and self_mem_nhdsWithin).exists
    exact ⟨r, pos, width⟩
  choose radius pos small using neighborhoods
  let halfBall := fun x => Metric.ball x (radius x / 2)
  have cover : (univ : Set X) ⊆ ⋃ x, halfBall x :=
    fun x _ => mem_iUnion.mpr ⟨x, Metric.mem_ball_self (half_pos (pos x))⟩
  obtain ⟨centers, finite⟩ := (definition_9_3_1 _).mp compact halfBall
    (fun _ => Metric.isOpen_ball) cover
  rcases isEmpty_or_nonempty X with empty | inhabited
  · refine ⟨1, one_pos, fun E _ => ?_⟩
    rw [Subsingleton.elim E ∅]
    simpa [Chapter03.osc] using ENNReal.ofReal_pos.mpr positive
  obtain ⟨a⟩ := inhabited
  obtain ⟨c, member, _⟩ := mem_iUnion₂.mp (finite (mem_univ a))
  obtain ⟨m, _, minimal⟩ := centers.exists_min_image (fun x => radius x / 2) ⟨c, member⟩
  refine ⟨radius m / 2, half_pos (pos m), fun E diameter => ?_⟩
  rcases E.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simpa [Chapter03.osc] using ENNReal.ofReal_pos.mpr positive
  obtain ⟨z, chosen, near⟩ := mem_iUnion₂.mp (finite (mem_univ x))
  have inside : E ⊆ Metric.ball z (radius z) := by
    intro y hy
    have first : dist x z < radius z / 2 := Metric.mem_ball.mp near
    have second := closeOfSmallDiameter (half_pos (pos m)) diameter hy hx
    apply Metric.mem_ball.mpr
    linarith [dist_triangle y x z, minimal z chosen]
  exact (Metric.ediam_mono (image_mono inside)).trans_lt (small z)

end Uniform

theorem p050_l16 {a b : ℝ} {f : ℝ → ℝ} (continuous : ContinuousOn f (Icc a b)) :
    UniformContinuousOn f (Icc a b) :=
  uniformContinuousOn_iff_restrict.mpr
    (theorem_9_6_3 ((proposition_9_3_1 _).mp (example_9_3_1 a b))
      (continuousOn_iff_continuous_restrict.mp continuous))

section Connected
variable [TopologicalSpace X] [TopologicalSpace Y]

-- PDF 50:24–35. Pull back a clopen set under a surjection.
theorem p050_l24 {f : X → Y} (connected : definition_9_4_1 X)
    (continuous : Continuous f) (onto : Function.Surjective f) : definition_9_4_1 Y := by
  intro U clopen
  have both : IsClopen (f ⁻¹' U) :=
    ⟨(theorem_9_6_1 f).2.mp continuous U clopen.isClosed,
      (theorem_9_6_1 f).1.mp continuous U clopen.isOpen⟩
  rcases connected _ both with empty | full
  · left
    apply eq_empty_iff_forall_notMem.mpr
    intro y member
    obtain ⟨x, rfl⟩ := onto y
    have inside : x ∈ f ⁻¹' U := member
    rw [empty] at inside
    exact inside
  right
  apply eq_univ_of_forall
  intro y
  obtain ⟨x, rfl⟩ := onto y
  exact show x ∈ f ⁻¹' U by rw [full]; trivial

-- PDF 50:20–35. Regard a map as a surjection onto its image.
theorem theorem_9_6_4 {f : X → Y} (connected : definition_9_4_1 X)
    (continuous : Continuous f) : definition_9_4_2 (range f) := by
  apply p050_l24 (f := Set.rangeFactorization f) connected
  · exact continuous.subtype_mk _
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

-- PDF 50:36–50. A connected subset of the line contains every intermediate point.
theorem corollary_9_6_2 {f : X → ℝ} (connected : definition_9_4_1 X)
    (continuous : Continuous f) (a b : X) {c : ℝ} (between : c ∈ uIcc (f a) (f b)) :
    ∃ x, f x = c := by
  have interval := (proposition_9_4 _).mp (theorem_9_6_4 connected continuous)
  have ordered (x y : X) (bounds : c ∈ Icc (f x) (f y)) : c ∈ range f := by
    rcases bounds.1.eq_or_lt with rfl | lower
    · exact mem_range_self _
    rcases bounds.2.eq_or_lt with rfl | upper
    · exact mem_range_self _
    exact interval _ (mem_range_self x) _ (mem_range_self y) c lower upper
  rcases le_total (f a) (f b) with forward | reverse
  · rw [uIcc_of_le forward] at between
    exact ordered a b between
  rw [uIcc_of_ge reverse] at between
  exact ordered b a between

end Connected

theorem p050_l51 {a b : ℝ} (ordered : a ≤ b) {f : ℝ → ℝ} (continuous : ContinuousOn f (Icc a b))
    {c : ℝ} (between : c ∈ uIcc (f a) (f b)) : ∃ x ∈ Icc a b, f x = c := by
  have connected : definition_9_4_2 (Icc a b) := p036_l37 (ordConnected_Icc)
  obtain ⟨x, value⟩ := corollary_9_6_2 connected
    (continuousOn_iff_continuous_restrict.mp continuous)
    ⟨a, left_mem_Icc.mpr ordered⟩ ⟨b, right_mem_Icc.mpr ordered⟩ between
  exact ⟨x, x.property, value⟩

abbrev CompactImageOfContinuousMapping := @theorem_9_6_2
abbrev EmptyCompactSetHasNoMaximum := @corollary_9_6_1_obstruction
abbrev ExtremaOnNonemptyCompactSet := @corollary_9_6_1_corrected
abbrev WeierstrassIntervalExtrema := @p049_l45
abbrev UniformContinuityByOscillation := @definition_9_6_7
abbrev CantorUniformContinuity := @theorem_9_6_3
abbrev CantorOnInterval := @p050_l16
abbrev ConnectedSurjectiveImage := @p050_l24
abbrev ConnectedImageOfContinuousMapping := @theorem_9_6_4
abbrev IntermediateValueOnConnectedSpace := @corollary_9_6_2
abbrev IntermediateValueOnInterval := @p050_l51

end
end Zorich.MathematicalAnalysis2.Chapter09
