import Vasudeva.MetricSpaces.Chapter03.Extensions
import Vasudeva.MetricSpaces.Chapter03.Examples
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.Topology.Instances.Rat

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Set Filter Metric Topology
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
  {f : X → Y} {g : Y → Z} {A B : Set X}

-- 121:12-17 One radius for all pairs at fixed tolerance.
theorem definition_3_4_1 (f : X → Y) :
    UniformContinuous f ↔ ∀ ε > 0, ∃ δ > 0, ∀ ⦃x y⦄, dist x y < δ → dist (f x) (f y) < ε :=
  Metric.uniformContinuous_iff
abbrev UniformMetricTest := @definition_3_4_1

-- 121:2-11 A common positive lower bound on pointwise radii is equivalent to uniformity.
theorem p121_l07 (f : X → Y) :
    UniformContinuous f ↔ ∀ ε > 0, ∃ (r : X → ℝ) (δ : ℝ), 0 < δ ∧
      (∀ x, δ ≤ r x) ∧ ∀ x y, dist x y < r x → dist (f x) (f y) < ε := by
  rw [definition_3_4_1]
  constructor
  · intro uniform ε positive
    obtain ⟨δ, pos, bound⟩ := uniform ε positive
    exact ⟨fun _ => δ, δ, pos, fun _ => le_rfl, fun _ _ near => bound near⟩
  intro radii ε positive
  obtain ⟨r, δ, pos, lower, bound⟩ := radii ε positive
  exact ⟨δ, pos, fun x y near => bound x y (near.trans_le (lower x))⟩
abbrev PositiveRadiusFloor := @p121_l07

-- 121:18-21 Uniform continuity implies continuity, with converse on compact spaces.
theorem p121_l18 (f : X → Y) : (UniformContinuous f → Continuous f) ∧
    (CompactSpace X → Continuous f → UniformContinuous f) :=
  ⟨UniformContinuous.continuous, fun _ => CompactSpace.uniformContinuous_of_continuous⟩
abbrev CompactConverse := @p121_l18

lemma squarePair (δ : ℝ) (positive : 0 < δ) :
    ∃ x y : ℝ, dist x y < δ ∧ 1 < dist (x^2) (y^2) := by
  refine ⟨δ/2 + 1/δ, 1/δ, ?_, ?_⟩
  · rw [Real.dist_eq, add_sub_cancel_right, abs_of_pos (half_pos positive)]
    exact half_lt_self positive
  rw [Real.dist_eq]
  apply lt_of_lt_of_le _ (le_abs_self _)
  have identity : (δ/2 + 1/δ)^2 - (1/δ)^2 = 1 + δ^2/4 := by field_simp; ring
  rw [identity]
  exact lt_add_of_pos_right _ (by positivity)

-- 121:22-50 Squaring on the full line is continuous but not uniformly so.
theorem example_3_4_2_i : Continuous (fun x : ℝ => x^2) ∧
    ¬UniformContinuous (fun x : ℝ => x^2) := by
  refine ⟨continuous_id.pow 2, fun uniform => ?_⟩
  obtain ⟨δ, positive, control⟩ := Metric.uniformContinuous_iff.mp uniform 1 one_pos
  obtain ⟨x, y, near, far⟩ := squarePair δ positive
  exact far.not_ge (control near).le
abbrev SquareNotUniform := example_3_4_2_i

-- 121:50-52 The alternate tolerance one half works for the same obstruction.
theorem p121_l51 (δ : ℝ) (positive : 0 < δ) :
    ∃ x y : ℝ, dist x y < δ ∧ 1/2 < dist (x^2) (y^2) := by
  obtain ⟨x, y, near, far⟩ := squarePair δ positive
  exact ⟨x, y, near, by linarith⟩
abbrev HalfToleranceSquare := p121_l51

-- 122:1-21 Distance to a set is nonexpanding.
theorem example_3_4_2_ii (A : Set X) :
    LipschitzWith 1 (infDist · A) ∧ UniformContinuous (infDist · A) :=
  ⟨lipschitz_infDist_pt A, (lipschitz_infDist_pt A).uniformContinuous⟩
abbrev DistanceToSetUniform := @example_3_4_2_ii

-- 122:25-38 Adjacent reciprocal arguments in the open unit segment have unit image gap.
theorem figure_3_1 (δ : ℝ) (positive : 0 < δ) :
    ∃ n : ℕ, let x := (n : ℝ)⁻¹; let y := (n + 1 : ℝ)⁻¹
             x ∈ Ioo (0 : ℝ) 1 ∧ y ∈ Ioo (0 : ℝ) 1 ∧ dist x y < δ ∧ dist x⁻¹ y⁻¹ = 1 := by
  obtain ⟨n, large⟩ := exists_nat_gt (max 1 δ⁻¹)
  obtain ⟨above, enough⟩ := max_lt_iff.mp large
  have pos : 0 < (n : ℝ) := zero_lt_one.trans above
  have small : (n : ℝ)⁻¹ < δ := (inv_lt_comm₀ pos positive).mpr enough
  have smaller : (n + 1 : ℝ)⁻¹ < (n : ℝ)⁻¹ := by
    simpa [one_div] using one_div_lt_one_div_of_lt pos (lt_add_one (n : ℝ))
  have inside := inv_lt_one_of_one_lt₀ above
  have nextPositive : 0 < (n + 1 : ℝ)⁻¹ := by positivity
  refine ⟨n, ⟨inv_pos.mpr pos, inside⟩, ⟨nextPositive, smaller.trans inside⟩, ?_, ?_⟩
  · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr smaller)]
    exact (sub_lt_self _ nextPositive).trans small
  · rw [Real.dist_eq, inv_inv, inv_inv, show (n : ℝ) - (n+1) = -1 by ring, abs_neg, abs_one]
abbrev ReciprocalNeighbors := figure_3_1

-- 122:22-123:2 Reciprocal fails uniform continuity on the open unit interval.
theorem example_3_4_2_iii : ¬UniformContinuousOn (·⁻¹) (Ioo (0 : ℝ) 1) := by
  intro uniform
  obtain ⟨δ, positive, control⟩ := Metric.uniformContinuousOn_iff.mp uniform (1/2) (by norm_num)
  obtain ⟨n, first, second, near, gap⟩ := figure_3_1 δ positive
  have impossible := control _ first _ second near
  rw [gap] at impossible
  norm_num at impossible
abbrev ReciprocalNotUniform := example_3_4_2_iii

-- 123:3-11 The square on the closed unit interval has Lipschitz constant two.
theorem example_3_4_2_iv :
    LipschitzOnWith 2 (fun x : ℝ => x^2) (Icc 0 1) ∧
    UniformContinuousOn (fun x : ℝ => x^2) (Icc 0 1) := by
  suffices regular : LipschitzOnWith 2 (fun x : ℝ => x^2) (Icc 0 1) from
    ⟨regular, regular.uniformContinuousOn⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro x left y right
  simp only [Real.dist_eq, sq_sub_sq, abs_mul, NNReal.coe_ofNat]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [left.1, right.1],
    by linarith [left.2, right.2]⟩) (abs_nonneg _)
abbrev BoundedSquareUniform := example_3_4_2_iv

-- 123:13-23 Closure is the zero set of distance for inhabited sets.
theorem proposition_3_4_3 (nonempty : A.Nonempty) (x : X) :
    x ∈ closure A ↔ infDist x A = 0 := mem_closure_iff_infDist_zero nonempty
abbrev ClosureZeroDistance := @proposition_3_4_3

-- 123:28-37 Distances to disjoint inhabited closed sets have a positive sum.
theorem p123_l28 (left : IsClosed A) (right : IsClosed B) (apart : Disjoint A B)
    (first : A.Nonempty) (second : B.Nonempty) :
    ∀ x, 0 < infDist x A + infDist x B := by
  intro x
  by_contra! nonpositive
  have firstBound : 0 ≤ infDist x A := infDist_nonneg
  have secondBound : 0 ≤ infDist x B := infDist_nonneg
  exact disjoint_left.mp apart ((left.mem_iff_infDist_zero first).mpr
    (show infDist x A = 0 by linarith)) ((right.mem_iff_infDist_zero second).mpr (by linarith))
abbrev PositiveSeparatorDenominator := @p123_l28

-- 123:25-46 Separation by a continuous unit-valued function, including empty sets.
theorem theorem_3_4_4 (left : IsClosed A) (right : IsClosed B) (apart : Disjoint A B) :
    ∃ u : X → ℝ, Continuous u ∧ (∀ x ∈ A, u x = 0) ∧ (∀ x ∈ B, u x = 1) ∧
      ∀ x, u x ∈ Icc 0 1 := by
  rcases A.eq_empty_or_nonempty with rfl | first
  · exact ⟨fun _ => 1, continuous_const, by simp, by simp, by simp⟩
  rcases B.eq_empty_or_nonempty with rfl | second
  · exact ⟨fun _ => 0, continuous_const, by simp, by simp, by simp⟩
  have positive := p123_l28 left right apart first second
  have regular := fun S : Set X => (example_3_4_2_ii S).2.continuous
  refine ⟨fun x => infDist x A / (infDist x A + infDist x B),
    (regular A).div ((regular A).add (regular B)) (fun x => (positive x).ne'), ?_, ?_, ?_⟩
  · intro x member; simp [infDist_zero_of_mem member]
  · intro x member; exact (div_eq_one_iff_eq (positive x).ne').mpr (by simp [infDist_zero_of_mem member])
  · intro x
    exact ⟨div_nonneg infDist_nonneg (positive x).le,
      (div_le_one (positive x)).mpr (le_add_of_nonneg_right infDist_nonneg)⟩
abbrev SeparateClosedSets := @theorem_3_4_4

-- 124:1-17 Opposite sides of the separator midpoint are disjoint open neighborhoods.
theorem corollary_3_4_5 (left : IsClosed A) (right : IsClosed B) (apart : Disjoint A B) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ A ⊆ U ∧ B ⊆ V ∧ Disjoint U V := by
  obtain ⟨u, regular, zero, one, _⟩ := theorem_3_4_4 left right apart
  refine ⟨u ⁻¹' Iio (1/2), u ⁻¹' Ioi (1/2), isOpen_Iio.preimage regular,
    isOpen_Ioi.preimage regular, ?_, ?_, disjoint_left.mpr fun x below above =>
      (show u x < 1/2 from below).asymm above⟩
  · intro x member; simp [zero x member]
  · intro x member; norm_num [one x member]
abbrev DisjointOpenNeighborhoods := @corollary_3_4_5

-- 124:20-33 Uniform continuity is compositional.
theorem theorem_3_4_6 (first : UniformContinuous f) (second : UniformContinuous g) :
    UniformContinuous (g ∘ f) := second.comp first
abbrev UniformComposition := @theorem_3_4_6

-- 124:34-42 A continuous reciprocal sends a positive Cauchy sequence to the counting numbers.
theorem example_3_4_7 :
    let path := fun n : ℕ => (⟨1 / (n + 1 : ℝ), mem_Ioi.mpr (by positivity)⟩ : Ioi (0 : ℝ))
    let reciprocal := fun x : Ioi (0 : ℝ) => (x : ℝ)⁻¹
    Continuous reciprocal ∧ CauchySeq path ∧ (∀ n, reciprocal (path n) = n + (1 : ℝ)) ∧
      ¬CauchySeq (reciprocal ∘ path) := by
  intro path reciprocal
  have formula : ∀ n, reciprocal (path n) = n + (1 : ℝ) := by simp [path, reciprocal, one_div]
  refine ⟨continuous_subtype_val.inv₀ fun x => (mem_Ioi.mp x.property).ne', ?_, formula, ?_⟩
  · have realCauchy := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).cauchySeq
    apply Metric.cauchySeq_iff.mpr
    intro ε positive
    obtain ⟨N, close⟩ := Metric.cauchySeq_iff.mp realCauchy ε positive
    exact ⟨N, fun m late n later => close m late n later⟩
  · intro cauchy
    obtain ⟨N, tail⟩ := Metric.cauchySeq_iff.mp cauchy 1 one_pos
    have bound := tail N le_rfl (N+1) (Nat.le_succ N)
    simp [Function.comp, formula, Real.dist_eq, ← sub_sub, sub_self] at bound
    <;> linarith [abs_lt.mp bound]
abbrev ContinuousLosesCauchy := example_3_4_7

-- 125:4-9 Uniform radius for the image tolerance.
theorem equation_3_4 (regular : UniformContinuous f) {ε : ℝ} (positive : 0 < ε) :
    ∃ δ > 0, ∀ ⦃x y⦄, dist x y < δ → dist (f x) (f y) < ε :=
  Metric.uniformContinuous_iff.mp regular ε positive
abbrev UniformPairControl := @equation_3_4

-- 125:10-14 All sufficiently late pairs fall within this radius.
theorem equation_3_5 {u : ℕ → X} (cauchy : CauchySeq u) {δ : ℝ} (positive : 0 < δ) :
    ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < δ :=
  Metric.cauchySeq_iff.mp cauchy δ positive
abbrev CauchyTailControl := @equation_3_5

-- 125:1-19 Uniform maps preserve Cauchy sequences.
theorem theorem_3_4_8 (regular : UniformContinuous f) {u : ℕ → X} (cauchy : CauchySeq u) :
    CauchySeq (f ∘ u) := regular.comp_cauchySeq cauchy
abbrev UniformPreservesCauchy := @theorem_3_4_8

-- 125:34-42 Uniform control on the dense subspace.
theorem equation_3_6 {h : A → Y} (regular : UniformContinuous h) {ε : ℝ} (positive : 0 < ε) :
    ∃ δ > 0, ∀ ⦃z y : A⦄, dist (z : X) y < δ → dist (h z) (h y) < ε :=
  equation_3_4 regular positive
abbrev DensePairControl := @equation_3_6

-- 125:43-58 Two approaches to a common ambient point have asymptotically equal images.
theorem equation_3_7 {h : A → Y} (regular : UniformContinuous h) {u v : ℕ → A} {x : X}
    (first : Tendsto (fun n => (u n : X)) atTop (𝓝 x))
    (second : Tendsto (fun n => (v n : X)) atTop (𝓝 x)) :
    Tendsto (fun n => dist (h (u n)) (h (v n))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε positive
  obtain ⟨δ, pos, control⟩ := equation_3_6 regular positive
  filter_upwards [(first.dist second).eventually (gt_mem_nhds (by simpa using pos :
    dist x x < δ))] with n close
  simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using control (z := u n) (y := v n) close
abbrev CommonApproachEstimate := @equation_3_7

-- 125:20-126:33 Uniform extension into a complete space is unique even among continuous extensions.
theorem theorem_3_4_9 [CompleteSpace Y] (dense : Dense A) {h : A → Y}
    (regular : UniformContinuous h) :
    ∃ u : X → Y, UniformContinuous u ∧ (∀ a : A, u a = h a) ∧
      ∀ v : X → Y, Continuous v → (∀ a : A, v a = h a) → v = u := by
  have extended := dense.uniformContinuous_extend regular
  have agreement := dense.extend_of_ind regular
  exact ⟨dense.extend h, extended, agreement, fun v continuous agrees =>
    corollary_3_2_3 continuous extended.continuous (dense.mono fun x member =>
      (agrees ⟨x, member⟩).trans (agreement ⟨x, member⟩).symm)⟩
abbrev UniformDenseExtension := @theorem_3_4_9

-- 126:38-39 A continuous rational-valued map on the real line is constant.
theorem p126_l38 {h : ℝ → ℚ} (regular : Continuous h) (x y : ℝ) : h x = h y := by
  have ordered (x y : ℝ) : ¬(h x : ℝ) < h y := by
    intro less
    obtain ⟨z, irrational, between⟩ := dense_irrational.exists_between less
    obtain ⟨w, _, equal⟩ := intermediate_value_uIcc
      (a := x) (b := y) (Rat.continuous_coe_real.comp regular).continuousOn
      (show z ∈ uIcc (h x : ℝ) (h y) by rw [uIcc_of_le less.le]; exact Ioo_subset_Icc_self between)
    exact irrational ⟨h w, equal⟩
  exact Rat.cast_injective (α := ℝ) (le_antisymm (not_lt.mp (ordered y x)) (not_lt.mp (ordered x y)))
abbrev RationalTargetConstant := @p126_l38

-- 126:34-39 Rational identity is uniform but does not extend continuously to the real line.
theorem remark_3_4_10 : DenseRange ((↑) : ℚ → ℝ) ∧ UniformContinuous (id : ℚ → ℚ) ∧
    ¬∃ h : ℝ → ℚ, Continuous h ∧ ∀ q : ℚ, h q = q := by
  refine ⟨Rat.denseRange_cast, uniformContinuous_id, ?_⟩
  rintro ⟨h, regular, agrees⟩
  exact zero_ne_one ((agrees 0).symm.trans ((p126_l38 regular _ _).trans (agrees 1)))
abbrev IncompleteTargetObstruction := remark_3_4_10

end Vasudeva.MetricSpaces.Chapter03
