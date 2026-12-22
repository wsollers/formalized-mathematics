import Vasudeva.MetricSpaces.Chapter02.Intervals
import Vasudeva.MetricSpaces.Chapter01.Transformations
import Vasudeva.MetricSpaces.Chapter01.RationalExamples
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Instances.ENNReal.Lemmas

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter02
open Set Metric Filter Bornology Chapter01
open scoped ENNReal Topology
variable {X : Type*} [MetricSpace X] {A : Set X}

theorem definition_2_1_41_bounded (A : Set X) :
    IsBounded A ↔ ∃ M : ℝ, 0 < M ∧ ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ M := by
  constructor
  · intro bounded
    obtain ⟨M, large, bound⟩ := (Metric.isBounded_iff_exists_ge 1).mp bounded
    exact ⟨M, one_pos.trans_le large, fun _ left _ right => bound left right⟩
  · rintro ⟨M, _, bound⟩
    exact Metric.isBounded_iff.mpr ⟨M, fun x left y right => bound x left y right⟩
abbrev PositiveDistanceBound := @definition_2_1_41_bounded

theorem definition_2_1_41_diameter (A : Set X) :
    ediam A = sSup (image2 edist A A) ∧ (ediam A = ∞ ↔ ¬IsBounded A) :=
  ⟨ediam_eq_sSup A, ediam_eq_top_iff_unbounded⟩
abbrev ExtendedDiameter := @definition_2_1_41_diameter
theorem definition_2_1_41_point (x : X) (inhabited : A.Nonempty) :
    IsGLB ((dist x) '' A) (infDist x A) := isGLB_infDist inhabited
abbrev PointDistanceInfimum := @definition_2_1_41_point
def definition_2_1_41_sets (A B : Set X) (_ : A.Nonempty) (_ : B.Nonempty) :=
  sInf (image2 dist A B)
abbrev SetDistance := @definition_2_1_41_sets

theorem example_2_1_42_i_real (A : Set ℝ) : IsBounded A ↔ ∃ a b, A ⊆ Icc a b := by
  constructor
  · exact fun bounded => ⟨_, _, bounded.subset_Icc_sInf_sSup⟩
  · rintro ⟨a, b, within⟩
    exact isCompact_Icc.isBounded.subset within
abbrev BoundedRealIntervalTest := example_2_1_42_i_real

theorem example_2_1_42_i_plane (S : Set (Tuple 2 2)) :
    IsBounded S ↔ ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, ∀ i, |x i| ≤ r := by
  constructor
  · intro bounded
    obtain ⟨r, contains⟩ := (isBounded_iff_subset_closedBall 0).mp bounded
    refine ⟨max 1 r, one_pos.trans_le (le_max_left _ _), fun x member i => ?_⟩
    simpa using ((PiLp.dist_apply_le x 0 i).trans (mem_closedBall.mp (contains member))).trans
      (le_max_right (1 : ℝ) r)
  · rintro ⟨r, positive, bound⟩
    refine (isBounded_iff_subset_ball 0).mpr ⟨2*r, fun x member => ?_⟩
    rw [example_2_1_2_ii _ _ (by positivity)]
    simp only [PiLp.zero_apply, sub_zero]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) (bound x member 0) 2,
      pow_le_pow_left₀ (abs_nonneg _) (bound x member 1) 2, sq_abs (x 0), sq_abs (x 1)]
abbrev BoundedSquareTest := example_2_1_42_i_plane

theorem example_2_1_42_ii (unit : UnitDiscrete X) (A : Set X) :
    ¬IsBounded (Ioi (0 : ℝ)) ∧ IsBounded A ∧ (A.Nontrivial → diam A = 1) := by
  have bound (x y : X) : dist x y ≤ 1 := by
    by_cases equal : x = y
    · simp [equal]
    exact (unit _ _ equal).le
  have bounded : IsBounded A := Metric.isBounded_iff.mpr ⟨1, fun x _ y _ => bound x y⟩
  refine ⟨fun finite => ?_, bounded, ?_⟩
  · obtain ⟨b, cap⟩ := finite.bddAbove
    have positive : (0 : ℝ) < max 1 (b+1) := one_pos.trans_le (le_max_left _ _)
    exact (lt_max_of_lt_right (show b < b+1 by linarith)).not_ge
      (cap (mem_Ioi.mpr positive))
  · rintro ⟨x, left, y, right, different⟩
    exact le_antisymm (diam_le_of_forall_dist_le zero_le_one (fun x _ y _ => bound x y))
      ((unit x y different).symm.le.trans (dist_le_diam_of_mem bounded left right))
abbrev PositiveRayAndDiscreteDiameter := @example_2_1_42_ii

theorem example_2_1_42_iii :
    letI := example_1_2_4_i.1.space.toPseudoMetricSpace
    (∀ S : Set ℝ, IsBounded S) ∧ diam (univ : Set ℝ) = 1 := by
  letI := example_1_2_4_i.1.space.toPseudoMetricSpace
  have bound (x y : ℝ) : dist x y ≤ 1 := (compress_lt_one (abs_nonneg (x-y))).le
  have bounded (S : Set ℝ) : IsBounded S :=
    Metric.isBounded_iff.mpr ⟨1, fun x _ y _ => bound x y⟩
  refine ⟨bounded, le_antisymm (diam_le_of_forall_dist_le zero_le_one
    (fun x _ y _ => bound x y)) ?_⟩
  by_contra! smaller
  let D := diam (univ : Set ℝ)
  have positive : 0 < 1-D := sub_pos.mpr smaller
  have contradict := dist_le_diam_of_mem (bounded univ)
    (mem_univ (1/(1-D))) (mem_univ (0 : ℝ))
  change compress |1/(1-D) - 0| ≤ D at contradict
  rw [sub_zero, abs_of_pos (by positivity), compress, div_le_iff₀ (by positivity)] at contradict
  field_simp at contradict
  nlinarith [pow_pos positive 2]
abbrev CompressedRealDiameter := example_2_1_42_iii

def axis (n : ℕ) : PowerSpace ℝ 2 := lp.single 2 n 1
theorem example_2_1_42_iv :
    (∀ i j, i ≠ j → dist (axis i) (axis j) = Real.sqrt 2) ∧
    IsBounded (range axis) ∧ diam (range axis) = Real.sqrt 2 := by
  have apart (i j : ℕ) (distinct : i ≠ j) : dist (axis i) (axis j) = Real.sqrt 2 := by
    let coeff := fun n : ℕ => if n = i then (1 : ℝ) else -1
    have squared := lp.norm_sum_single (E := fun _ : ℕ => ℝ)
      (by norm_num : 0 < (2 : ℝ≥0∞).toReal) coeff {i,j}
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (axis i - axis j))]
    congr 1
    simpa [axis, coeff, distinct, distinct.symm, Real.rpow_two, sub_eq_add_neg] using squared
  have bound : ∀ x ∈ range axis, ∀ y ∈ range axis, dist x y ≤ Real.sqrt 2 := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    by_cases equal : i = j
    · simp [equal, Real.sqrt_nonneg]
    exact (apart i j equal).le
  have bounded : IsBounded (range axis) :=
    Metric.isBounded_iff.mpr ⟨_, fun x left y right => bound x left y right⟩
  exact ⟨apart, bounded, le_antisymm (diam_le_of_forall_dist_le (Real.sqrt_nonneg _) bound)
    ((apart 0 1 zero_ne_one).symm.le.trans
      (dist_le_diam_of_mem bounded (mem_range_self 0) (mem_range_self 1)))⟩
abbrev BasisVectorDiameter := example_2_1_42_iv

theorem proposition_2_1_43 (A : Set X) : ediam A = ediam (closure A) :=
  (ediam_closure A).symm
abbrev DiameterClosureInvariant := @proposition_2_1_43

abbrev p084_l40 (F : ℕ → Set X) := Antitone F
abbrev NestedSets := @p084_l40
lemma radiusAntitone : Antitone stepRadius := by
  intro i j earlier
  unfold stepRadius
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem p084_l41 : let I := fun n => Ioo 0 (stepRadius n)
    Antitone I ∧ (∀ n, (I n).Nonempty ∧ ¬IsClosed (I n)) ∧ ⋂ n, I n = ∅ := by
  intro I
  refine ⟨fun _ _ earlier => Ioo_subset_Ioo le_rfl (radiusAntitone earlier),
    fun n => ⟨nonempty_Ioo.mpr (radiusPositive n), ?_⟩, ?_⟩
  · intro closed
    have near : (0 : ℝ) ∈ closure (I n) := by
      unfold I; rw [closure_Ioo (radiusPositive n).ne]; exact ⟨le_rfl, (radiusPositive n).le⟩
    rw [closed.closure_eq] at near
    exact near.1.false
  · apply eq_empty_of_forall_notMem
    intro x all
    obtain ⟨n, small⟩ := smallRadius (mem_iInter.mp all 0).1
    exact small.not_ge (mem_iInter.mp all n).2.le
abbrev ShrinkingOpenIntervals := p084_l41

theorem p084_l43 : let J := fun n : ℕ => Ici ((n : ℝ) + 1)
    Antitone J ∧ (∀ n, IsClosed (J n) ∧ ¬IsBounded (J n)) ∧ ⋂ n, J n = ∅ := by
  intro J
  refine ⟨fun _ _ earlier => Ici_subset_Ici.mpr (by gcongr),
    fun n => ⟨isClosed_Ici, fun bounded => ?_⟩, ?_⟩
  · obtain ⟨b, bound⟩ := bounded.bddAbove
    have start : (n : ℝ)+1 ≤ b := bound self_mem_Ici
    exact (show b < b+1 by linarith).not_ge (bound (show b+1 ∈ J n from by
      change (n : ℝ)+1 ≤ b+1; linarith))
  · apply eq_empty_of_forall_notMem
    intro x all
    obtain ⟨n, large⟩ := exists_nat_gt x
    have : (n : ℝ)+1 ≤ x := mem_iInter.mp all n
    linarith
abbrev EscapingRays := p084_l43

theorem p084_l46 : let K := fun n => {q : ℚ | |(q : ℝ) - Real.sqrt 2| < stepRadius n}
    Antitone K ∧ (∀ n, (K n).Nonempty) ∧ ⋂ n, K n = ∅ := by
  intro K
  refine ⟨fun _ _ earlier _ near => lt_of_lt_of_le near (radiusAntitone earlier), fun n => ?_, ?_⟩
  · obtain ⟨q, left, right⟩ := exists_rat_btwn
      (show Real.sqrt 2 < Real.sqrt 2 + stepRadius n by linarith [radiusPositive n])
    refine ⟨q, ?_⟩
    change |(q : ℝ) - Real.sqrt 2| < stepRadius n
    rw [abs_of_pos (sub_pos.mpr left)]
    linarith
  · apply eq_empty_of_forall_notMem
    intro q all
    have distinct : (q : ℝ) ≠ Real.sqrt 2 := fun equal => irrational_sqrt_two ⟨q, equal⟩
    obtain ⟨n, small⟩ := smallRadius (abs_pos.mpr (sub_ne_zero.mpr distinct))
    exact small.not_ge (le_of_lt (mem_iInter.mp all n))
abbrev RationalNestedGap := p084_l46

theorem p084_l67_rationals : ¬CompleteSpace ℚ := Chapter01.example_1_4_4_i.2.2.2
abbrev IncompleteRationalField := p084_l67_rationals

theorem p084_l67 (a b : ℕ → ℝ) (ordered : ∀ n, a n ≤ b n)
    (nested : Antitone fun n => Icc (a n) (b n)) : (⋂ n, Icc (a n) (b n)).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed _
    (fun n => nested (Nat.le_succ n)) (fun n => nonempty_Icc.mpr (ordered n))
    isCompact_Icc (fun _ => isClosed_Icc)
abbrev RealNestedIntervals := p084_l67

theorem theorem_2_1_44 (X : Type*) [MetricSpace X] : CompleteSpace X ↔
    ∀ F : ℕ → Set X, Antitone F → (∀ n, (F n).Nonempty) → (∀ n, IsClosed (F n)) →
      Tendsto (fun n => ediam (F n)) atTop (𝓝 0) → ∃! x, x ∈ ⋂ n, F n := by
  constructor
  · intro complete F nested inhabited closed shrinks
    letI := complete
    choose u within using inhabited
    have cauchy : CauchySeq u := by
      rw [EMetric.cauchySeq_iff]
      intro ε positive
      obtain ⟨N, small⟩ := (shrinks.eventually (gt_mem_nhds positive)).exists
      exact ⟨N, fun m late n later => (edist_le_ediam_of_mem
        (nested late (within m)) (nested later (within n))).trans_lt small⟩
    obtain ⟨x, limit⟩ := cauchySeq_tendsto_of_complete cauchy
    have common (n : ℕ) : x ∈ F n :=
      (closed n).mem_of_tendsto limit ((eventually_ge_atTop n).mono fun m late => nested late (within m))
    refine ⟨x, mem_iInter.mpr common, fun y all => ?_⟩
    by_contra different
    obtain ⟨n, small⟩ := (shrinks.eventually (gt_mem_nhds (edist_pos.mpr different))).exists
    exact small.not_ge (edist_le_ediam_of_mem (mem_iInter.mp all n) (common n))
  · intro intersection
    apply Metric.complete_of_cauchySeq_tendsto
    intro u cauchy
    let F := fun n => closure (u '' Ici n)
    have nested : Antitone F := fun _ _ earlier =>
      closure_mono (image_mono (Ici_subset_Ici.mpr earlier))
    have within (n : ℕ) : u n ∈ F n := subset_closure ⟨n, self_mem_Ici, rfl⟩
    have shrinks : Tendsto (fun n => ediam (F n)) atTop (𝓝 0) := by
      rw [ENNReal.tendsto_nhds_zero]
      intro ε positive
      obtain ⟨N, tail⟩ := EMetric.cauchySeq_iff.mp cauchy ε positive
      filter_upwards [eventually_ge_atTop N] with n late
      unfold F
      rw [ediam_closure]
      apply ediam_le
      rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
      exact (tail _ (late.trans hi) _ (late.trans hj)).le
    obtain ⟨x, common, _⟩ := intersection F nested (fun n => ⟨_, within n⟩)
      (fun _ => isClosed_closure) shrinks
    refine ⟨x, EMetric.tendsto_nhds.mpr fun ε positive => ?_⟩
    filter_upwards [shrinks.eventually (gt_mem_nhds positive)] with n small
    exact (edist_le_ediam_of_mem (within n) (mem_iInter.mp common n)).trans_lt small
abbrev CantorIntersectionCriterion := @theorem_2_1_44

end Vasudeva.MetricSpaces.Chapter02
