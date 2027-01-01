import Vasudeva.MetricSpaces.Chapter03.EquivalentMetrics
import Vasudeva.MetricSpaces.Chapter01.Completion
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Set Function Filter Topology Chapter01
open scoped ENNReal BoundedContinuousFunction
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

def realPowerDistance {n : ℕ} (x y : Fin n → ℝ) (p : ℝ) :=
  (∑ i, dist (x i) (y i) ^ p) ^ (1/p)

-- 154:19 Bound the power metric by the coordinate maximum and its dimension multiple.
theorem p154_l19 {n : ℕ} (x y : Fin n → ℝ) {p : ℝ} (positive : 0 < p) :
    dist x y ≤ realPowerDistance x y p ∧
    realPowerDistance x y p ≤ (n:ℝ)^(1/p) * dist x y := by
  have exponent : 0 ≤ 1/p := by positivity
  have cancel (r : ℝ) (nonnegative : 0 ≤ r) : (r^p)^(1/p) = r := by
    rw [← Real.rpow_mul nonnegative, one_div, mul_inv_cancel₀ positive.ne', Real.rpow_one]
  unfold realPowerDistance
  refine ⟨(dist_pi_le_iff (by positivity)).mpr fun i => ?_, ?_⟩
  · simpa only [cancel _ dist_nonneg] using
      Real.rpow_le_rpow (by positivity) (Finset.single_le_sum
        (f := fun j => dist (x j) (y j)^p) (fun _ _ => by positivity) (Finset.mem_univ i)) exponent
  have major : (∑ i, dist (x i) (y i)^p) ≤ n * dist x y ^ p := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      Real.rpow_le_rpow dist_nonneg (dist_le_pi_dist x y i) positive.le)
  exact (Real.rpow_le_rpow (by positivity) major exponent).trans_eq
    (by rw [Real.mul_rpow (by positivity) (by positivity), cancel _ dist_nonneg])
abbrev PowerDistanceSqueeze := @p154_l19

-- 154:12-17 Real exponents tending to infinity recover the maximum metric.
theorem exercise_3_8_13_limit {n : ℕ} (dimension : 0 < n) (x y : Fin n → ℝ) :
    Tendsto (realPowerDistance x y) atTop (𝓝 (dist x y)) := by
  have exponent : Tendsto (fun p : ℝ => 1/p) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun p : ℝ => p⁻¹) atTop (𝓝 0))
  have upper : Tendsto (fun p : ℝ => (n:ℝ)^(1/p)*dist x y) atTop (𝓝 (dist x y)) := by
    have regular : ContinuousAt (fun t : ℝ => (n:ℝ)^t) 0 :=
      continuousAt_const.rpow continuousAt_id (Or.inl (by positivity))
    simpa [Function.comp_def] using (regular.tendsto.comp exponent).mul_const (dist x y)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
    ((eventually_gt_atTop 0).mono fun _ positive => (p154_l19 x y positive).1)
    ((eventually_gt_atTop 0).mono fun _ positive => (p154_l19 x y positive).2)
abbrev PowerDistanceLimit := @exercise_3_8_13_limit

-- 154:18-19 All finite power metrics are equivalent to the maximum metric.
theorem exercise_3_8_13_equivalent (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    EquivalentMetrics (tupleDistance (n := n) p) (tupleDistance ∞) := example_3_5_7_i n p ∞
abbrev PowerEqualsMaximumTopology := exercise_3_8_13_equivalent

abbrev SmoothPair := {u : C(UnitSegment, ℝ) × C(UnitSegment, ℝ) //
  ∀ t : UnitSegment, HasDerivWithinAt (extension zero_le_one u.1) (u.2 t) (Icc 0 1) t.val}
def valueMetric (u v : SmoothPair) := dist u.val.1 v.val.1
def derivativeMetric (u v : SmoothPair) := valueMetric u v + dist u.val.2 v.val.2

def smoothPower (n : ℕ) : SmoothPair :=
  ⟨(⟨fun t => t.val^(n+1)/(n+1 : ℝ), by fun_prop⟩, ⟨fun t => t.val^n, by fun_prop⟩), by
    intro t
    have derivative : HasDerivAt (fun x : ℝ => x^(n+1)/(n+1:ℝ)) (t.val^n) t.val := by
      apply ((hasDerivAt_pow (n+1) t.val).div_const (n+1:ℝ)).congr_deriv
      rw [Nat.add_sub_cancel]
      push_cast
      field_simp
    apply derivative.hasDerivWithinAt.congr
    · intro x inside
      simp [extension, projIcc_of_mem zero_le_one inside]
    · simp [extension, projIcc_of_mem zero_le_one t.property]⟩

def smoothZero : SmoothPair :=
  ⟨(0,0), fun t => (hasDerivAt_const t.val (0 : ℝ)).hasDerivWithinAt⟩

-- 154:20-49 Scaled powers lose their values uniformly but retain unit endpoint derivative.
theorem exercise_3_8_14 : ¬EquivalentMetrics derivativeMetric valueMetric := by
  intro equivalent
  have small : Approaches valueMetric smoothPower smoothZero := by
    intro ε positive
    obtain ⟨N, tail⟩ := eventually_atTop.1
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds positive))
    refine ⟨N, fun n late => lt_of_le_of_lt ?_ (tail n late)⟩
    apply (ContinuousMap.dist_le (by positivity)).mpr
    intro t
    change dist (t.val^(n+1)/(n+1:ℝ)) 0 ≤ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (pow_nonneg t.property.1 _)
      (by positivity))]
    exact div_le_div_of_nonneg_right (pow_le_one₀ t.property.1 t.property.2) (by positivity)
  obtain ⟨N, tail⟩ := (equivalent _ _).mpr small 1 one_pos
  have bound := tail N le_rfl
  have endpointBound := ContinuousMap.dist_apply_le_dist (f := (smoothPower N).val.2)
    (g := smoothZero.val.2) (⟨1, by simp⟩ : UnitSegment)
  have lower : 1 ≤ dist (smoothPower N).val.2 smoothZero.val.2 := by
    simpa [smoothPower, smoothZero, Real.dist_eq] using endpointBound
  exact bound.not_ge (lower.trans (le_add_of_nonneg_left (show 0 ≤ valueMetric _ _ from dist_nonneg)))
abbrev DerivativeTopologyStronger := exercise_3_8_14

def ontoEquivalence {f : X → Y} (iso : Isometry f) (onto : Surjective f) : X ≃ᵢ Y :=
  { Equiv.ofBijective f ⟨iso.injective, onto⟩ with isometry_toFun := iso }

-- 154:50-57 Complete spaces have complete surjective isometric images.
theorem exercise_3_8_15 [CompleteSpace X] {f : X → Y} (iso : Isometry f) (onto : Surjective f) :
    CompleteSpace Y := (ontoEquivalence iso onto).completeSpace_iff.mp inferInstance
abbrev CompleteIsometricImage := @exercise_3_8_15

def insertZero {p : ℝ≥0∞} [Fact (1 ≤ p)] (positive : 0 < p.toReal)
    (x : PowerSpace ℝ p) : PowerSpace ℝ p :=
  ⟨fun i => Nat.casesOn i 0 (fun j => x j), by
    apply memℓp_gen
    rw [← summable_nat_add_iff 1]
    exact (lp.memℓp x).summable positive⟩

-- 154:58-155:2 Prepending zero is an isometry for every finite exponent at least one.
-- Errata Vasudeva-033: the distance includes the `p`-th root.
theorem exercise_3_8_16 {p : ℝ≥0∞} [Fact (1 ≤ p)] (positive : 0 < p.toReal) :
    Isometry (insertZero positive) := by
  apply Isometry.of_dist_eq
  intro x y
  obtain ⟨finite, shifted⟩ := example_1_2_2_vii positive (insertZero positive x) (insertZero positive y)
  rw [shifted, (example_1_2_2_vii positive x y).2, finite.tsum_eq_zero_add]
  simp [insertZero, Real.zero_rpow positive.ne']
abbrev RightShiftIsometry := @exercise_3_8_16

-- 155:1-2 The squared distance cannot replace the distance in the shift computation.
theorem p155_l01_counterexample :
    ∃ x y : PowerSpace ℝ 2, dist x y ≠ ∑' i, dist (x i) (y i)^2 := by
  let x : PowerSpace ℝ 2 := lp.single 2 0 (2:ℝ)
  refine ⟨x, 0, ?_⟩
  have size : dist x 0 = 2 := by
    rw [dist_zero_right, lp.norm_single (by norm_num : (0:ℝ≥0∞) < 2)]
    norm_num
  rw [size, tsum_eq_single 0]
  · norm_num [x, lp.single_apply_self, Real.dist_eq]
  · intro i different
    simp [x, Pi.single_eq_of_ne different]
abbrev MissingSquareRoot := p155_l01_counterexample

def distanceProfile (base x : X) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun y => dist y x - dist y base, by fun_prop⟩ (2*dist x base) (by
      intro y z
      change dist (dist y x - dist y base) (dist z x - dist z base) ≤ _
      rw [Real.dist_eq, dist_comm y x, dist_comm y base, dist_comm z x, dist_comm z base]
      exact (abs_sub _ _).trans (by linarith [abs_dist_sub_le x base y, abs_dist_sub_le x base z]))

-- 155:3-28 Base-point subtraction embeds an arbitrary metric space into bounded continuous maps.
theorem exercise_3_8_17_embed (base : X) : Isometry (distanceProfile base) ∧
    ∀ x, LipschitzWith 2 (distanceProfile base x) := by
  constructor
  · apply Isometry.of_dist_eq
    intro x y
    apply le_antisymm
    · apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
      intro t
      change dist (dist t x - dist t base) (dist t y - dist t base) ≤ _
      rw [Real.dist_eq, sub_sub_sub_cancel_right]
      rw [dist_comm t x, dist_comm t y]
      exact abs_dist_sub_le x y t
    · have estimate := BoundedContinuousFunction.dist_coe_le_dist
        (f := distanceProfile base x) (g := distanceProfile base y) x
      change dist (dist x x - dist x base) (dist x y - dist x base) ≤ _ at estimate
      rw [Real.dist_eq, sub_sub_sub_cancel_right, dist_self, zero_sub, abs_neg,
        abs_of_nonneg dist_nonneg] at estimate
      exact estimate
  intro x
  apply LipschitzWith.of_dist_le_mul
  intro y z
  change dist (dist y x - dist y base) (dist z x - dist z base) ≤ _
  rw [Real.dist_eq, sub_sub_sub_comm]
  push_cast
  refine (abs_sub _ _).trans ?_
  linarith [abs_dist_sub_le y z x, abs_dist_sub_le y z base]
abbrev BoundedDistanceEmbedding := @exercise_3_8_17_embed

-- 155:17-21 The profile is bounded pointwise by the distance to its base.
theorem p155_l17 (base x y : X) : |distanceProfile base x y| ≤ dist x base := by
  change |dist y x - dist y base| ≤ _
  rw [dist_comm y x, dist_comm y base]
  exact abs_dist_sub_le _ _ _
abbrev ProfileAbsoluteBound := @p155_l17

def profileCompletion (base : X) (x : X) : closure (range (distanceProfile base)) :=
  ⟨distanceProfile base x, subset_closure (mem_range_self x)⟩

-- 155:32-43 Extend the matching of the two dense images and recover surjectivity by closedness.
theorem p155_l32 {Z : Type*} [MetricSpace Z] {i : X → Y} {j : X → Z}
    (first : IsCompletion i) (second : IsCompletion j) :
    ∃ e : Y ≃ᵢ Z, ∀ x, e (i x) = j x := by
  letI := first.1
  letI := second.1
  have dense : Dense (range i) := by
    intro y
    obtain ⟨u, limit⟩ := first.2.2 y
    exact mem_closure_of_tendsto limit (Eventually.of_forall fun n => mem_range_self (u n))
  let matchImages := fun y : range i => j (Classical.choose y.property)
  have agrees (x : X) : matchImages ⟨i x, mem_range_self x⟩ = j x :=
    congrArg j (first.2.1.injective (Classical.choose_spec (mem_range_self x)))
  have preserves : Isometry matchImages := by
    apply Isometry.of_dist_eq
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩
    rw [agrees, agrees, second.2.1.dist_eq]
    exact (first.2.1.dist_eq x y).symm
  obtain ⟨g, regular, onImage, _⟩ := theorem_3_4_9 dense preserves.uniformContinuous
  have values (x : X) : g (i x) = j x := (onImage ⟨i x, mem_range_self x⟩).trans (agrees x)
  have iso : Isometry g := by
    apply Isometry.of_dist_eq
    intro y z
    obtain ⟨u, left⟩ := first.2.2 y
    obtain ⟨v, right⟩ := first.2.2 z
    exact tendsto_nhds_unique
      (((regular.continuous.tendsto y).comp left).dist ((regular.continuous.tendsto z).comp right))
      ((left.dist right).congr' (Eventually.of_forall fun n => by
        simp only [comp_apply, values, first.2.1.dist_eq, second.2.1.dist_eq]))
  have onto : Surjective g := by
    intro z
    obtain ⟨u, limit⟩ := second.2.2 z
    exact iso.isClosedEmbedding.isClosed_range.mem_of_tendsto limit
      (Eventually.of_forall fun n => ⟨i (u n), values (u n)⟩)
  exact ⟨ontoEquivalence iso onto, values⟩
abbrev CompareDenseCompletions := @p155_l32

-- 155:29-43 The closure supplies a completion and comparison isometries fixing the image.
theorem exercise_3_8_17_completion (base : X) :
    IsCompletion (profileCompletion base) ∧ ∀ f : X → Y, IsCompletion f →
      ∃ e : closure (range (distanceProfile base)) ≃ᵢ Y, ∀ x, e (profileCompletion base x) = f x := by
  have existsCompletion : IsCompletion (profileCompletion base) := by
    refine ⟨isClosed_closure.completeSpace_coe,
      Isometry.of_dist_eq (fun x y => (exercise_3_8_17_embed base).1.dist_eq x y), ?_⟩
    intro y
    obtain ⟨u, members, tends⟩ := mem_closure_iff_seq_limit.mp y.property
    choose v equals using members
    exact ⟨v, tendsto_subtype_rng.mpr (by
      change Tendsto (fun n => distanceProfile base (v n)) atTop (𝓝 y.val)
      simpa only [funext equals] using tends)⟩
  exact ⟨existsCompletion, fun _ other => p155_l32 existsCompletion other⟩
abbrev CompleteByDistanceProfiles := @exercise_3_8_17_completion

-- 155:44-45 The open ray inclusion preserves distance but fails the homeomorphism test.
theorem exercise_3_8_18_counterexample :
    Isometry (Subtype.val : Ioi (0:ℝ) → ℝ) ∧ ¬IsHomeomorph (Subtype.val : Ioi (0:ℝ) → ℝ) :=
  ⟨p127_l23_counterexample.1, fun homeo => p127_l23_counterexample.2 homeo.bijective.2⟩
abbrev IsometricInclusionNotHomeomorphic := exercise_3_8_18_counterexample

-- 155:44-156:2 Isometric embeddings require surjectivity for a homeomorphism of the codomain.
-- `onto` added because of Errata Vasudeva-027.
theorem exercise_3_8_18_corrected {f : X → Y} (iso : Isometry f) (onto : Surjective f) :
    IsHomeomorph f := isHomeomorph_iff_exists_homeomorph.mpr ⟨(ontoEquivalence iso onto).toHomeomorph, rfl⟩
abbrev OntoIsometryHomeomorphism := @exercise_3_8_18_corrected

-- 155:45-156:2 A homeomorphism need not preserve distances.
theorem exercise_3_8_18_converse : IsHomeomorph example_3_5_2_i ∧ ¬Isometry example_3_5_2_i :=
  ⟨example_3_5_2_i.isHomeomorph, (p127_l23 (IsometryEquiv.refl ℝ)).2⟩
abbrev HomeomorphicNotIsometric := exercise_3_8_18_converse

end Vasudeva.MetricSpaces.Chapter03
