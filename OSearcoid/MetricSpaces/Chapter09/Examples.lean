import OSearcoid.MetricSpaces.Chapter09.Uniform
import OSearcoid.MetricSpaces.Chapter04.Discrete
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter09

open Set Real Filter Metric Bornology Chapter01 Chapter02 Chapter04 Chapter06 Chapter07
open scoped Topology

theorem example_9_1_8 : UniformContinuous sin ∧ UniformContinuous cos :=
  ⟨lipschitzWith_sin.uniformContinuous, lipschitzWith_cos.uniformContinuous⟩
abbrev SineAndCosineAreGloballyUniform := example_9_1_8

theorem p166_l36 (x y : ℝ) : ∃ a ∈ Icc (-π) π, ∃ b ∈ Icc (-π) π,
    |a - b| ≤ |x - y| ∧ sin x = sin a ∧ sin y = sin b := by
  let fold := fun t => arcsin (sin t)
  have bounded (t : ℝ) : fold t ∈ Icc (-π) π := by
    obtain ⟨low, high⟩ := arcsin_mem_Icc (sin t)
    unfold fold
    constructor <;> linarith [pi_pos]
  have agrees (t : ℝ) : sin (fold t) = sin t := sin_arcsin (neg_one_le_sin _) (sin_le_one _)
  refine ⟨fold x, bounded x, fold y, bounded y, ?_, (agrees _).symm, (agrees _).symm⟩
  have ceiling : |fold x - fold y| ≤ π := by
    unfold fold
    rw [abs_le]
    obtain ⟨xl, xu⟩ := arcsin_mem_Icc (sin x)
    obtain ⟨yl, yu⟩ := arcsin_mem_Icc (sin y)
    constructor <;> linarith
  by_contra! longer
  have strict := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) ceiling longer
  rw [cos_abs, cos_abs, cos_sub, cos_sub, agrees, agrees] at strict
  have cosine (t : ℝ) : cos (fold t) = |cos t| := by
    rw [abs_cos_eq_sqrt_one_sub_sin_sq]
    exact cos_arcsin _
  rw [cosine, cosine, ← abs_mul] at strict
  linarith [le_abs_self (cos x * cos y)]
abbrev SineCoordinatesFoldIntoOnePeriodWithoutStretching := p166_l36

abbrev principalBranch := Ioo (-(π/2)) (π/2)

theorem example_9_2_3 : TotallyBounded principalBranch ∧ tan '' principalBranch = univ ∧
    ¬ IsBounded (tan '' principalBranch) := by
  refine ⟨theorem_7_8_5 (isBounded_Ioo _ _), image_tan_Ioo, ?_⟩
  rw [principalBranch, image_tan_Ioo]
  exact fun bounded => not_bddAbove_univ bounded.bddAbove
abbrev TangentSendsATotallyBoundedIntervalOntoTheLine := example_9_2_3

theorem example_9_1_9 : ContinuousOn tan principalBranch ∧ ¬ UniformContinuousOn tan principalBranch :=
  ⟨continuousOn_tan_Ioo, fun uniform =>
    example_9_2_3.2.2 (totalImage uniform example_9_2_3.1).isBounded⟩
abbrev TangentIsNotUniformOnItsCentralBranch := example_9_1_9

theorem p167_l08 {S : Set ℝ} (includes : principalBranch ⊆ S) (nearest : definition_7_11_2 S) :
    ¬ ContinuousOn tan S := by
  intro continuous
  have compact := isCompact_of_isClosed_isBounded
    ((closedOfNearest nearest).inter (isClosed_Icc (a := -(π/2)) (b := π/2)))
    ((isBounded_Icc _ _).subset inter_subset_right)
  exact example_9_1_9.2 ((p165_l29 compact (continuous.mono inter_subset_left)).mono
    (subset_inter includes Ioo_subset_Icc_self))
abbrev NoProperSupersetSupportsContinuousTangent := @p167_l08

theorem p167_l09 {r : ℝ} (margin : r ∈ Ioo (0 : ℝ) (π/2)) :
    definition_7_11_2 (Icc (-(π/2)+r) (π/2-r)) ∧
    ContinuousOn tan (Icc (-(π/2)+r) (π/2-r)) ∧
    UniformContinuousOn tan (Ioo (-(π/2)+r) (π/2-r)) := by
  have inside : Icc (-(π/2)+r) (π/2-r) ⊆ principalBranch := fun _ member => by
    constructor <;> linarith [margin.1, member.1, member.2]
  have continuous := continuousOn_tan_Ioo.mono inside
  exact ⟨example_7_12_2_closed isClosed_Icc, continuous,
    (p165_l29 isCompact_Icc continuous).mono Ioo_subset_Icc_self⟩
abbrev TrimmingBothEndsRestoresUniformTangent := @p167_l09

theorem p167_l27 {δ : ℝ} (positive : 0 < δ) {m n : ℕ} (order : n < m)
    (late : 2/δ < (n:ℝ) + 1) :
    |reciprocal m - reciprocal n| < δ ∧ 1 ≤ |((m:ℝ)+1) - (n+1)| := by
  have gap : (n:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt order
  have small {i : ℕ} (large : 2/δ < (i:ℝ)+1) : reciprocal i < δ := by
    rw [reciprocal, div_lt_iff₀ (by positivity)]
    linarith [(div_lt_iff₀ positive).mp large]
  refine ⟨abs_lt.mpr ⟨?_, ?_⟩, le_trans ?_ (le_abs_self _)⟩
  · linarith [small late, (reciprocalBounds m).1]
  · linarith [small (i := m) (by linarith), (reciprocalBounds n).1]
  linarith
abbrev LateReciprocalsAreCloseButTheirIndicesStaySeparated := @p167_l27

theorem example_9_1_10_reciprocal :
    DiscreteTopology reciprocals ∧ Continuous (fun x : reciprocals => x.val⁻¹) ∧
    ¬ UniformContinuous (fun x : reciprocals => x.val⁻¹) := by
  letI := example_4_3_8_inverse.1
  refine ⟨inferInstance, continuous_of_discreteTopology, fun uniform => ?_⟩
  obtain ⟨δ, positive, controls⟩ := Metric.uniformContinuous_iff.mp uniform 1 zero_lt_one
  obtain ⟨n, large⟩ := exists_nat_gt (2/δ)
  obtain ⟨near, apart⟩ := p167_l27 positive (Nat.lt_succ_self n) (by linarith)
  let point (k : ℕ) : reciprocals := ⟨reciprocal k, mem_range_self _⟩
  have close := controls (a := point (n+1)) (b := point n) (by
    change dist (reciprocal (n+1)) (reciprocal n) < δ
    rwa [Real.dist_eq])
  exact apart.not_gt (by simpa [point, Real.dist_eq, reciprocal, one_div] using close)
abbrev ReciprocalIndexMapIsContinuousDiscreteButNotUniform := example_9_1_10_reciprocal

def unroll (x : Ioc (0 : ℝ) 1) := x.val⁻¹

theorem example_9_2_2_sequence :
    Continuous unroll ∧ CauchySeq intervalReciprocal ∧
    (∀ n : ℕ, unroll (intervalReciprocal n) = (n:ℝ)+1) ∧
    ¬ IsBounded (range (unroll ∘ intervalReciprocal)) ∧ ¬ CauchySeq (unroll ∘ intervalReciprocal) := by
  have value (n : ℕ) : unroll (intervalReciprocal n) = (n:ℝ)+1 := by
    simp [unroll, intervalReciprocal, reciprocal, one_div]
  have escapes : ¬ IsBounded (range (unroll ∘ intervalReciprocal)) := by
    intro bounded
    obtain ⟨bound, upper⟩ := bounded.bddAbove
    obtain ⟨n, large⟩ := exists_nat_gt bound
    have below : unroll (intervalReciprocal n) ≤ bound := upper (mem_range_self n)
    linarith [value n]
  exact ⟨continuous_subtype_val.inv₀ (fun x => x.property.1.ne'), example_6_8_5.1,
    value, escapes, fun cauchy => escapes cauchy.isBounded_range⟩
abbrev InversionTurnsACauchySequenceIntoUnboundedCounts := example_9_2_2_sequence

theorem example_9_2_2_image :
    TotallyBounded (Ioc (0 : ℝ) 1) ∧ range unroll = Ici 1 ∧
      IsClosed (range unroll) ∧ ¬ IsBounded (range unroll) := by
  have image : range unroll = Ici 1 := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      change 1 ≤ x.val⁻¹
      rw [← one_div, le_div_iff₀ x.property.1, one_mul]
      exact x.property.2
    intro above
    change 1 ≤ y at above
    have positive := zero_lt_one.trans_le above
    exact ⟨⟨y⁻¹, inv_pos.mpr positive, by rw [← one_div, div_le_iff₀ positive, one_mul]; exact above⟩,
      inv_inv y⟩
  refine ⟨theorem_7_8_5 (isBounded_Ioc _ _), image, image.symm ▸ isClosed_Ici, ?_⟩
  exact fun bounded => example_9_2_2_sequence.2.2.2.1 (bounded.subset
    (range_subset_iff.mpr fun n => mem_range_self _))
abbrev InversionSendsAHalfOpenIntervalOntoAClosedUnboundedRay := example_9_2_2_image

theorem p168_l41 (a b : ℝ) : IsOpen (unroll ⁻¹' Ioo a b) ∧
    OrdConnected (unroll ⁻¹' Ioo a b) := by
  refine ⟨isOpen_Ioo.preimage example_9_2_2_sequence.1, ⟨?_⟩⟩
  intro x first y last z between
  have reverse {u v : Ioc (0 : ℝ) 1} (le : u ≤ v) : unroll v ≤ unroll u := by
    simpa [one_div, unroll] using one_div_le_one_div_of_le u.property.1
      (show u.val ≤ v.val from le)
  exact ⟨last.1.trans_le (reverse between.2), (reverse between.1).trans_lt first.2⟩
abbrev ReciprocalIntervalPreimagesAreRelativelyOpenIntervals := p168_l41

def uniformFrom {X Y : Type*} [MetricSpace Y] (source : MetricSpace X) (f : X → Y) :=
  letI := source
  UniformContinuous f

theorem question_9_2_6 :
    uniformFrom (example_1_1_7 countingNumbers).toSpace (id : countingNumbers → _) ∧
    boundedFor (example_1_1_7 countingNumbers).toSpace univ ∧
      ¬ IsBounded (range (id : countingNumbers → countingNumbers)) := by
  classical
  refine ⟨example_9_1_10 countingNumbers id, (boundedForPairs _ _).mpr ⟨1, ?_⟩, ?_⟩
  · intro x _ y _
    change Chapter01.discrete x y ≤ 1
    unfold Chapter01.discrete
    split <;> norm_num
  intro bounded
  obtain ⟨bound, upper⟩ := (isBounded_image_subtype_val.mpr bounded).bddAbove
  obtain ⟨n, large⟩ := exists_nat_gt bound
  let point : countingNumbers := ⟨(n:ℝ)+1, n, rfl⟩
  have below : (n:ℝ)+1 ≤ bound := upper (mem_image_of_mem _ (mem_range_self point))
  linarith
abbrev ChangingTheCountingMetricCanUnboundAUniformImage := question_9_2_6

end OSearcoid.MetricSpaces.Chapter09
