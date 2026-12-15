import Zoerich.MathematicalAnalysis1.Chapter07.Compact
import Zoerich.MathematicalAnalysis1.Chapter03.Oscillation
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Cauchy

namespace Zoerich.MathematicalAnalysis1.Chapter07
noncomputable section
open Filter Set Topology Bornology
open scoped ENNReal
variable {m n : ℕ} {X Y : Type*} {B : FilterBasis X} {C : FilterBasis Y}
  {f : X → Point n} {a b : Point n}

-- 436:13-30 definition VectorBaseLimit | Image containment in every open neighborhood is convergence over the base.
theorem definition_7_2_1 : Tendsto f B.filter (𝓝 a) ↔
    ∀ V, definition_7_1_4 a V → ∃ U ∈ B, f '' U ⊆ V := by
  simp only [tendsto_def,B.mem_filter_iff,image_subset_iff]
  constructor
  · exact fun h V v => h V (v.1.mem_nhds v.2)
  intro h V v
  obtain ⟨W,s,o,w⟩ := mem_nhds_iff.mp v
  obtain ⟨U,u,t⟩ := h W ⟨o,w⟩
  exact ⟨U,u,t.trans (preimage_mono s)⟩

-- 436:31-32 definition BoundedMap | Boundedness of the entire range.
abbrev definition_7_2_2 (f : X → Point n) := IsBounded (range f)

-- 436:33-34 definition UltimatelyBounded | A single base member has bounded image.
def definition_7_2_3 (B : FilterBasis X) (f : X → Point n) :=
  ∃ U ∈ B, IsBounded (f '' U)

-- 436:35-37 claim UniqueVectorLimit | Convergence over a proper base singles out at most one value.
theorem p436_l37 [B.filter.NeBot] (h : Tendsto f B.filter (𝓝 a))
    (k : Tendsto f B.filter (𝓝 b)) : a = b := tendsto_nhds_unique h k

-- 436:38-39 claim LocalVectorBound | The unit ball about the limit contains a whole base image.
theorem p436_l38 (h : Tendsto f B.filter (𝓝 a)) : definition_7_2_3 B f := by
  obtain ⟨U,u,t⟩ := definition_7_2_1.mp h _ (p432_l60 a zero_lt_one)
  exact ⟨U,u,Metric.isBounded_ball.subset t⟩

-- 436:40-56 definition VectorBasePrecision | Each positive tolerance works on some member of the base.
theorem definition_7_2_1_prime : Tendsto f B.filter (𝓝 a) ↔
    ∀ ε > 0, ∃ U ∈ B, ∀ x ∈ U, dist (f x) a < ε := by
  simp only [Metric.tendsto_nhds,B.hasBasis.eventually_iff,id]

-- 437:4-19 definition DistanceToLimit | The real distance to the proposed value must tend to zero.
theorem definition_7_2_1_double_prime {L : Filter X} :
    Tendsto f L (𝓝 a) ↔ Tendsto (fun x => dist (f x) a) L (𝓝 0) :=
  tendsto_iff_dist_tendsto_zero

-- 437:20-23 claim VectorComponents | Specifying a vector map amounts to specifying one scalar function per coordinate.
def p437_l20 (X : Type*) (n : ℕ) : (X → Point n) ≃ (Fin n → X → ℝ) where
  toFun f i x := f x i
  invFun g x := WithLp.toLp 2 (fun i => g i x)
  left_inv _ := rfl
  right_inv _ := rfl

-- 437:24-28 formula CoordinateEstimate | (7.3) is (7.2) applied to a value and its proposed limit.
abbrev p437_l24 := @p430_l49

-- 437:29-35 formula EuclideanCoordinateLimit | (7.4) All scalar projections converge if and only if the map does.
theorem p437_l29 {L : Filter X} : Tendsto f L (𝓝 a) ↔
    ∀ i, Tendsto (fun x => f x i) L (𝓝 (a i)) := by
  rw [definition_7_2_1_double_prime,p430_l60 f (fun _ => a)]
  exact forall_congr' fun i => tendsto_iff_dist_tendsto_zero.symm

-- 437:36-40 definition EuclideanFundamentalSequence | Strict tails give the usual Cauchy test; slot zero corresponds to the first term.
theorem definition_7_2_4 (y : ℕ → Point n) : CauchySeq y ↔
    ∀ ε > 0, ∃ N, ∀ i > N, ∀ j > N, dist (y i) (y j) < ε := by
  rw [Metric.cauchySeq_iff]
  constructor
  · intro h ε e
    obtain ⟨N,H⟩ := h ε e
    exact ⟨N,fun i p j q => H i p.le j q.le⟩
  intro h ε e
  obtain ⟨N,H⟩ := h ε e
  exact ⟨N+1,fun i p j q => H i p j q⟩

-- 437:41-46 claim FundamentalCoordinates | Cauchy behavior is coordinatewise, by comparing two independently varying terms.
theorem p437_l41 (y : ℕ → Point n) :
    CauchySeq y ↔ ∀ i, CauchySeq (fun j => y j i) := by
  simp only [cauchySeq_iff_tendsto_dist_atTop_0]
  exact p430_l60 (fun p : ℕ × ℕ => y p.1) (fun p => y p.2)

-- 437:47-50 claim EuclideanSequenceCriterion | Assemble the scalar limits to obtain a vector limit, and conversely.
theorem p437_l47 (y : ℕ → Point n) : (∃ a, Tendsto y atTop (𝓝 a)) ↔ CauchySeq y := by
  refine ⟨fun ⟨_,h⟩ => h.cauchySeq,fun h => ?_⟩
  choose a ha using fun i => cauchySeq_tendsto_of_complete ((p437_l41 y).mp h i)
  exact ⟨WithLp.toLp 2 a,p437_l29.mpr ha⟩

-- 437:51-53 definition SequentialCompleteness | A metric space is complete exactly when every fundamental sequence converges.
theorem p437_l51 (Z : Type*) [MetricSpace Z] : CompleteSpace Z ↔
    ∀ u : ℕ → Z, CauchySeq u → ∃ a, Tendsto u atTop (𝓝 a) := by
  refine ⟨?_,Metric.complete_of_cauchySeq_tendsto⟩
  intro c u h
  letI : CompleteSpace Z := c
  exact cauchySeq_tendsto_of_complete h

-- 437:52-53 claim EuclideanCompleteness | All finite Euclidean spaces are complete.
theorem p437_l52 (n : ℕ) : CompleteSpace (Point n) :=
  (p437_l51 _).mpr fun y => (p437_l47 y).mpr

-- 437:54-61 definition VectorOscillation | Use the extended diameter of the image, just as for scalar maps.
abbrev definition_7_2_5 (f : X → Point n) (U : Set X) := Chapter03.osc f U

-- 437:62-63 claim ScalarOscillationAgreement | Projection from dimension one preserves all widths including infinity.
theorem p437_l62 (f : X → Point 1) (U : Set X) :
    Chapter03.osc (fun x => f x 0) U = definition_7_2_5 f U := by
  have i : Isometry (fun z : Point 1 => z 0) := Isometry.of_dist_eq fun x y => by
    rw [Real.dist_eq,(p430_l62.2 x y)]
  simpa [Set.image_image] using i.ediam_image (f '' U)

-- 437:64-438:18 theorem VectorCauchyCriterion | A proper base admits a finite limit exactly when images of its members have arbitrarily small diameter.
theorem theorem_7_2_1 [B.filter.NeBot] (f : X → Point n) :
    (∃ a, Tendsto f B.filter (𝓝 a)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ U ∈ B, definition_7_2_5 f U < ENNReal.ofReal ε := by
  rw [Chapter03.p152_l29]
  refine ⟨fun h ε e => h _ (ENNReal.ofReal_pos.mpr e),fun h ε e => ?_⟩
  obtain ⟨δ,l,u⟩ := exists_between e
  obtain ⟨U,b,t⟩ := h δ.toReal (ENNReal.toReal_pos l.ne' (ne_top_of_lt u))
  rw [ENNReal.ofReal_toReal (ne_top_of_lt u)] at t
  exact ⟨U,b,t.trans u⟩

-- 438:19-35 theorem VectorBaseComposition | Base refinement after the inner map permits substitution in every component.
theorem theorem_7_2_2 {g : Y → Point n} {u : X → Y} (h : Tendsto g C.filter (𝓝 a))
    (s : ∀ V ∈ C, ∃ U ∈ B, u '' U ⊆ V) : Tendsto (g ∘ u) B.filter (𝓝 a) :=
  p437_l29.mpr fun i => Chapter03.theorem_3_2_5 (p437_l29.mp h i) s

abbrev VectorBaseLimit := @definition_7_2_1
abbrev BoundedMap := @definition_7_2_2
abbrev UltimatelyBounded := @definition_7_2_3
abbrev UniqueVectorLimit := @p436_l37
abbrev LocalVectorBound := @p436_l38
abbrev VectorBasePrecision := @definition_7_2_1_prime
abbrev DistanceToLimit := @definition_7_2_1_double_prime
abbrev VectorComponents := @p437_l20
abbrev CoordinateEstimate := @p437_l24
abbrev EuclideanCoordinateLimit := @p437_l29
abbrev EuclideanFundamentalSequence := @definition_7_2_4
abbrev FundamentalCoordinates := @p437_l41
abbrev EuclideanSequenceCriterion := @p437_l47
abbrev SequentialCompleteness := @p437_l51
abbrev EuclideanCompleteness := @p437_l52
abbrev VectorOscillation := @definition_7_2_5
abbrev ScalarOscillationAgreement := @p437_l62
abbrev VectorCauchyCriterion := @theorem_7_2_1
abbrev VectorBaseComposition := @theorem_7_2_2

end
end Zoerich.MathematicalAnalysis1.Chapter07
