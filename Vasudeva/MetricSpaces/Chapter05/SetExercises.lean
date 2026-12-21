import Vasudeva.MetricSpaces.Chapter05.Local
import Mathlib.Topology.DerivedSet

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter05
open Set Metric Filter Topology Chapter02
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {A B : Set X}

theorem p202_l11 :
    ¬IsCompact (ball (0 : ℂ) 1) ∧ IsCompact (closedBall (0 : ℂ) 1) :=
  ⟨(example_5_1_2_i_ball ℂ).2, isCompact_closedBall _ _⟩
abbrev CompactClosedDiskOnly := p202_l11

theorem exercise_5_6_2 : IsEmpty (ball (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) :=
  ⟨fun e => p202_l11.1 (isCompact_iff_compactSpace.mpr ((corollary_5_3_2 e).mpr
    (isCompact_iff_compactSpace.mp p202_l11.2)))⟩
abbrev DisksNotHomeomorphic := exercise_5_6_2

theorem exercise_5_6_3 (compact : IsCompact A) (left : A.Nonempty) (right : B.Nonempty) :
    ∃ p ∈ A, infDist p B = definition_2_1_41_sets A B left right := by
  obtain ⟨p, member, minimal⟩ := compact.exists_isMinOn left
    (continuous_infDist_pt (s := B)).continuousOn
  have lower : infDist p B ∈ lowerBounds (image2 dist A B) := by
    rintro _ ⟨x, inside, y, there, rfl⟩
    exact (minimal inside).trans (infDist_le_dist_of_mem there)
  refine ⟨p, member, le_antisymm (le_csInf (left.image2 (f := dist) right) lower) ?_⟩
  exact (le_infDist right).mpr fun y inside =>
    csInf_le ⟨_, lower⟩ (show dist p y ∈ image2 dist A B from ⟨p, member, y, inside, rfl⟩)
abbrev NearestPointToArbitrarySet := @exercise_5_6_3

theorem p202_l16 (left : A.Nonempty) (right : B.Nonempty) (n : ℕ) :
    ∃ x ∈ A, ∃ y ∈ B, dist x y ∈ Ico (definition_2_1_41_sets A B left right)
      (definition_2_1_41_sets A B left right + stepRadius n) := by
  have bounded : BddBelow (image2 dist A B) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, _, _, _, rfl⟩
    exact dist_nonneg
  obtain ⟨_, member, small⟩ := exists_lt_of_csInf_lt (left.image2 (f := dist) right)
    (lt_add_of_pos_right (sInf (image2 dist A B)) (radiusPositive n))
  have lower := csInf_le bounded member
  obtain ⟨x, inside, y, there, rfl⟩ := member
  exact ⟨x, inside, y, there, lower, small⟩
abbrev ApproximateMinimumPair := @p202_l16

theorem exercise_5_6_4 (compact : IsCompact A) (closed : IsClosed B)
    (left : A.Nonempty) (right : B.Nonempty) (apart : Disjoint A B) :
    0 < definition_2_1_41_sets A B left right := by
  obtain ⟨p, member, realizes⟩ := exercise_5_6_3 compact left right
  rw [← realizes]
  exact (closed.notMem_iff_infDist_pos right).mp (disjoint_left.mp apart member)
abbrev PositiveCompactClosedSeparation := @exercise_5_6_4

theorem p203_l47 :
    let rays := fun n : ℕ => Ici ((n : ℝ) + 1)
    (∀ n, IsClosed (rays n)) ∧ definition_5_1_3 rays ∧ (⋂ n, rays n) = ∅ := by
  intro rays
  refine ⟨fun _ => isClosed_Ici, fun indices => ?_, p084_l43.2.2⟩
  let last := indices.sup id
  exact ⟨(last : ℝ)+1, mem_iInter₂.mpr fun i selected =>
    p084_l43.1 (show i ≤ last from Finset.le_sup (f := id) selected) self_mem_Ici⟩
abbrev RaysHaveFiniteIntersections := p203_l47

theorem exercise_5_6_8 : ¬CompactSpace ℝ := by
  intro compact
  obtain ⟨closed, finite, empty⟩ := p203_l47
  exact ((proposition_5_1_4 ℝ).2.mp compact _ closed finite).ne_empty empty
abbrev EscapingRaysDisproveCompactness := exercise_5_6_8

theorem exercise_5_6_10 [CompactSpace X] {f : X → X} (regular : Continuous f)
    (dense : DenseRange f) : range f = univ := by
  rw [← (theorem_5_3_1 regular).isClosed.closure_eq]
  exact dense.closure_range
abbrev DenseCompactEndomorphismOnto := @exercise_5_6_10

theorem exercise_5_6_12 (compact : IsCompact A) (inhabited : A.Nonempty) :
    ∃ x ∈ A, ∃ y ∈ A, diam A = dist x y := by
  obtain ⟨⟨x,y⟩, ⟨left,right⟩, maximal⟩ := (compact.prod compact).exists_isMaxOn
    (inhabited.prod inhabited) (continuous_fst.dist continuous_snd).continuousOn
  exact ⟨x, left, y, right, le_antisymm (diam_le_of_forall_dist_le dist_nonneg
    fun u first v second => maximal (show (u,v) ∈ A ×ˢ A from ⟨first, second⟩))
    (dist_le_diam_of_mem compact.isBounded left right)⟩
abbrev DiameterAttained := @exercise_5_6_12

theorem p204_l14 (inhabited : A.Nonempty) {d : ℝ} (below : d < diam A) (n : ℕ) :
    ∃ x ∈ A, ∃ y ∈ A, d < dist x y ∧ diam A - stepRadius n < dist x y := by
  by_contra! fails
  have estimate : diam A ≤ max d (diam A - stepRadius n) :=
    diam_le_of_forall_dist_le_of_nonempty inhabited fun x left y right => by
      rcases le_or_gt (dist x y) d with small | large
      · exact small.trans (le_max_left _ _)
      exact (fails x left y right large).trans (le_max_right _ _)
  exact (max_lt below (sub_lt_self _ (radiusPositive n))).not_ge estimate
abbrev ImproveADiameterApproximation := @p204_l14

theorem exercise_5_6_15 (compact : IsCompact A) : IsCompact (derivedSet A) :=
  compact.of_isClosed_subset (isClosed_derivedSet A)
    ((isClosed_iff_derivedSet_subset A).mp compact.isClosed)
abbrev CompactDerivedSet := @exercise_5_6_15

theorem exercise_5_6_16 {u : ℕ → X} {x : X} (limit : Tendsto u atTop (𝓝 x)) :
    IsCompact (insert x (range u)) := limit.isCompact_insert_range
abbrev ConvergentSequenceWithLimitCompact := @exercise_5_6_16

theorem exercise_5_6_17 {f : X → Y} (tests : ∀ K, IsCompact K → ContinuousOn f K) :
    Continuous f := by
  apply continuous_iff_seqContinuous.mpr
  intro u x limit
  exact (tests _ (exercise_5_6_16 limit) x (mem_insert _ _)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨limit,
      Eventually.of_forall fun n => mem_insert_of_mem _ (mem_range_self n)⟩)
abbrev TestContinuityOnCompactSubsets := @exercise_5_6_17

theorem exercise_5_6_18 [CompactSpace X] {f : X → Y} (regular : Continuous f) (A : Set X) :
    f '' closure A = closure (f '' A) :=
  Subset.antisymm (image_closure_subset_closure_image regular)
    (closure_minimal (image_mono subset_closure) (regular.isClosedMap _ isClosed_closure))
abbrev CompactDomainImageClosure := @exercise_5_6_18

theorem p207_l37 [LocallyCompactSpace X] {f : X → Y} (regular : Continuous f)
    (opened : IsOpenMap f) (x : X) :
    ∃ r > 0, IsOpen (f '' ball x r) ∧ f x ∈ f '' ball x r ∧
      closure (f '' ball x r) ⊆ f '' closure (ball x r) ∧ IsCompact (closure (f '' ball x r)) := by
  obtain ⟨r, positive, compact⟩ := (definition_5_4_1 X).mp inferInstance x
  have image := compact.image regular
  have inside := closure_minimal (image_mono (f := f) (subset_closure (s := ball x r))) image.isClosed
  exact ⟨r, positive, opened _ isOpen_ball, mem_image_of_mem _ (mem_ball_self positive),
    inside, image.of_isClosed_subset isClosed_closure inside⟩
abbrev ImageNeighborhoodHasCompactClosure := @p207_l37

theorem exercise_5_6_25 [LocallyCompactSpace X] {f : X → Y} (regular : Continuous f)
    (opened : IsOpenMap f) : LocallyCompactSpace (range f) := by
  have quotient : IsOpenQuotientMap (fun x => (⟨f x, mem_range_self x⟩ : range f)) := by
    refine ⟨?_, regular.codRestrict (fun x => mem_range_self x),
      opened.codRestrict (fun x => mem_range_self x)⟩
    rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩
  exact quotient.locallyCompactSpace
abbrev OpenContinuousRangeLocallyCompact := @exercise_5_6_25

end Vasudeva.MetricSpaces.Chapter05
