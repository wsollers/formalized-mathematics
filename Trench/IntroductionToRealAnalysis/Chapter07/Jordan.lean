import Trench.IntroductionToRealAnalysis.Chapter07.Regions
import Lebl.BasicAnalysis2.Chapter10.Change
import Lebl.BasicAnalysis2.Chapter10.Exceptional
import Mathlib.Topology.Compactness.Lindelof

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open MeasureTheory hiding Content
open Set Bornology Lebl.BasicAnalysis2.Chapter10
open scoped Classical ENNReal Topology
variable {ι : Type} [Fintype ι] {s t u : Set (X ι)} {g : X ι → X ι} {f : X ι → ℝ}

abbrev p495_l14 := @Chi
abbrev p495_l23 := @p123_l18
abbrev p495_l24 := @Jordan
abbrev corollary_7_3_2 := @proposition_10_5_5

theorem theorem_7_3_1 [Nonempty ι] (h : IsBounded s) :
    Jordan s ↔ Small (frontier s) := by
  rw [small_iff,isClosed_frontier.closure_eq,proposition_10_5_1 h]
  exact ⟨fun z => ⟨h.closure.subset frontier_subset_closure,z⟩,And.right⟩

theorem exercise_7_3_2 [Nonempty ι] :
    Small s ↔ Jordan s ∧ Content s = 0 := by
  rw [small_iff]
  constructor
  · rintro ⟨b,z⟩
    have j := fromBoundary b (measure_mono_null frontier_subset_closure z)
    exact ⟨j,by rw [contentVolume j,measureReal_def,measure_mono_null subset_closure z]; simp⟩
  rintro ⟨j,e⟩
  have h := boundedJordan j
  rw [contentVolume j,measureReal_def,ENNReal.toReal_eq_zero_iff] at e
  rw [measure_congr (closure_ae_eq_of_null_frontier (nullBoundary j))]
  exact ⟨h,e.resolve_right (measure_ne_top_of_subset subset_closure h.isCompact_closure.measure_lt_top.ne)⟩

theorem exercise_7_3_3 (a : Jordan s) (b : Jordan t) : Jordan (s ∪ t) ∧ Jordan (s ∩ t) :=
  ⟨joinJordan a b,(proposition_10_5_2 a b).2.2.2.1⟩

theorem exercise_7_3_4_a (a : Jordan s) :
    Jordan (closure s) ∧ Content (closure s) = Content s := by
  have h := (proposition_10_5_2 a a).1
  exact ⟨h,by rw [contentVolume h,contentVolume a,measureReal_def,measureReal_def,
    measure_congr (closure_ae_eq_of_null_frontier (nullBoundary a))]⟩

theorem exercise_7_3_4_b (a : Jordan s) (b : Jordan t) : Jordan (s \ t) :=
  minusNull a (nullBoundary b)

theorem exercise_7_3_5 [Nonempty ι] (c : IsCompact s) (a : Jordan s) (k : t ⊆ s)
    (z : ∀ K, IsCompact K → K ⊆ interior s → Small (t ∩ K)) : Small t := by
  have v : volume (closure t ∩ interior s) = 0 := by
    have p (x : interior s) : ∃ r : ℝ, 0 < r ∧ Metric.closedBall x.val r ⊆ interior s :=
      Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds x.property)
    choose r hr sub using p
    let B := fun x : interior s => Metric.ball x.val (r x)
    obtain ⟨F,co,hF⟩ := (HereditarilyLindelofSpace.isLindelof (interior s)).elim_countable_subcover
      B (fun _ => Metric.isOpen_ball) (fun x hx => mem_iUnion.mpr
        ⟨⟨x,hx⟩,Metric.mem_ball_self (hr _)⟩)
    have l : closure t ∩ interior s ⊆ ⋃ x ∈ F, closure (t ∩ Metric.closedBall x.val (r x)) := by
      rintro x ⟨hx,h⟩
      obtain ⟨u,hu,w⟩ := mem_iUnion₂.mp (hF h)
      exact mem_iUnion₂.mpr ⟨u,hu,mem_closure_iff_nhds.mpr fun V hV => by
        obtain ⟨y,⟨hy,m⟩,q⟩ := mem_closure_iff_nhds.mp hx _
          (Filter.inter_mem hV (Metric.isOpen_ball.mem_nhds w))
        exact ⟨y,hy,q,Metric.ball_subset_closedBall m⟩⟩
    apply measure_mono_null l
    exact (measure_biUnion_null_iff co).mpr fun x _ => (z _ (isCompact_closedBall _ _) (sub x)).data.2
  refine small_iff.mpr ⟨c.isBounded.subset k,measure_mono_null ?_ (measure_union_null v (nullBoundary a))⟩
  intro x hx
  by_cases i : x ∈ interior s
  · exact Or.inl ⟨hx,i⟩
  exact Or.inr ⟨closure_mono k hx,i⟩

def chart (g : X ι → X ι) (s : Set (X ι)) :=
  ∃ u, IsOpen u ∧ s ⊆ u ∧ ContDiffOn ℝ 1 g u ∧ InjOn g u ∧ ∀ x ∈ u, Jac g x ≠ 0

theorem lemma_7_3_4 [Nonempty ι] (c : IsClosed t) (h : Small t) (k : t ⊆ u)
    (d : ContDiffOn ℝ 1 g u) : Small (g '' t) := by
  have v := (h.data.1.isCompact_closure.image_of_continuousOn
    (d.continuousOn.mono (by rwa [c.closure_eq])))
  rw [c.closure_eq] at v
  exact small_iff.mpr ⟨v.isBounded,by rw [v.isClosed.closure_eq]
                                      exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
                                        volume ((d.differentiableOn one_ne_zero).mono k) h.null⟩

theorem theorem_7_3_5 (c : IsCompact s) (j : Jordan s) (h : chart g s) :
    IsCompact (g '' s) ∧ Jordan (g '' s) := by
  obtain ⟨u,o,k,d,_,z⟩ := h
  exact ⟨c.image_of_continuousOn (d.continuousOn.mono k),
    (proposition_10_5_9 o k c j d (fun x hx => z x (k hx))).2⟩

theorem theorem_7_3_7 (c : IsCompact s) (j : Jordan s) (A : X ι →ₗ[ℝ] X ι)
    (e : A.det ≠ 0) :
    Jordan (A '' s) ∧ Content (A '' s) = |A.det| * Content s := by
  let B := A.toContinuousLinearMap
  have h : Jordan (A '' s) := (proposition_10_5_9 (g := B) isOpen_univ (subset_univ s)
    c j B.contDiff.contDiffOn (fun x _ => by rw [Jac,p134_l65,B.fderiv]; exact e)).2
  exact ⟨h,by rw [contentVolume h,contentVolume j,measureReal_def,measureReal_def,
    Measure.addHaar_image_linearMap,ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _)]⟩

abbrev RealMembershipIndicator := @p495_l14 -- 495:14-22
abbrev AnyContainingRectangle := @p495_l23 -- 495:23-23
abbrev JordanMeasurability := @p495_l24 -- 495:24-25
abbrev ContentCriterionAtBoundary := @theorem_7_3_1 -- 495:28-496:44
abbrev ContinuousOnBoundedJordan := @corollary_7_3_2 -- 496:45-47
abbrev SmoothImageOfClosedSmallSet := @lemma_7_3_4 -- 497:25-498:22
abbrev CompactJordanTransport := @theorem_7_3_5 -- 498:23-29
abbrev AbsoluteDeterminantScaling := @theorem_7_3_7 -- 501:3-504:6
abbrev TwoZeroContentDefinitions := @exercise_7_3_2 -- 524:44-46
abbrev JordanUnionAndMeet := @exercise_7_3_3 -- 524:47-48
abbrev ClosureDoesNotAddContent := @exercise_7_3_4_a -- 524:49-53
abbrev JordanRelativeComplement := @exercise_7_3_4_b -- 524:54-56
abbrev InteriorCompactTests := @exercise_7_3_5 -- 524:57-59
end Trench.IntroductionToRealAnalysis.Chapter07
