import OSearcoid.MetricSpaces.Chapter09.Lipschitz
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter09

open Set Metric Function Filter
open scoped Topology
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → X}

def p177_l32 (g : X → Y) := ∃ k ≤ 1, PositiveLipschitzConstant k g
abbrev ContractionBetweenSpaces := @p177_l32

def p177_l33 (g : X → Y) := ∃ k < 1, PositiveLipschitzConstant k g
abbrev StrongContractionBetweenSpaces := @p177_l33

theorem p177_l34 {g : X → Y} (strong : p177_l33 g) {a b : X} (distinct : a ≠ b) :
    dist (g a) (g b) < dist a b := by
  obtain ⟨_, below, bound⟩ := strong
  exact (bound.2 a b).trans_lt (mul_lt_of_lt_one_left (dist_pos.mpr distinct) below)
abbrev StrongContractionsStrictlyShrinkEveryDistinctPair := @p177_l34

def definition_9_9_1 (g : X → X) :=
  ∃ k ∈ Ico (0 : ℝ) 1, ∀ a b, dist (g a) (g b) ≤ k * dist a b
abbrev StrongContraction {X : Type*} [MetricSpace X] := @definition_9_9_1 X _

theorem theorem_9_9_2_i (strong : StrongContraction f) :
    ∃ k < 1, PositiveLipschitzConstant k f := by
  obtain ⟨k, limits, estimate⟩ := strong
  obtain ⟨l, above, below⟩ := exists_between limits.2
  exact ⟨l, below, limits.1.trans_lt above, fun x y =>
    (estimate x y).trans (mul_le_mul_of_nonneg_right above.le dist_nonneg)⟩
abbrev StrongContractionsAdmitAPositiveConstantBelowOne := @theorem_9_9_2_i

theorem theorem_9_9_2_ii (strong : StrongContraction f) : UniformContinuous f := by
  obtain ⟨_, _, bound⟩ := theorem_9_9_2_i strong
  exact (asLipschitz bound).uniformContinuous
abbrev StrongContractionsAreUniformlyContinuous := @theorem_9_9_2_ii

theorem question_9_9_3 (strict : ∀ a b, dist (f a) (f b) < dist a b) :
    IsEmpty X ∧ StrongContraction f := by
  have empty : IsEmpty X := ⟨fun a => by simpa using strict a a⟩
  exact ⟨empty, 0, ⟨le_rfl, zero_lt_one⟩, fun a => (empty.false a).elim⟩
abbrev StrictDecreaseEvenOnTheDiagonalForcesAnEmptySpace := @question_9_9_3

theorem p178_l16_counterexample :
    StrongContraction (fun _ : ℝ => (0:ℝ)) ∧
      ¬ ∃ k ∈ Ico (0:ℝ) 1, ∀ a b : ℝ, dist (0:ℝ) 0 < k * dist a b := by
  refine ⟨⟨0, ⟨le_rfl, zero_lt_one⟩, by simp⟩, ?_⟩
  rintro ⟨k, _, strict⟩
  simpa using strict 0 0
abbrev StrictFactorBoundsFailOnEqualArguments := p178_l16_counterexample

-- The points are distinct because of Errata OSearcoid-026.
theorem p178_l16_distinct : StrongContraction f ↔
    ∃ k ∈ Ico (0:ℝ) 1, ∀ a b, a ≠ b → dist (f a) (f b) < k * dist a b := by
  constructor
  · rintro ⟨k, limits, estimate⟩
    obtain ⟨l, above, below⟩ := exists_between limits.2
    exact ⟨l, ⟨limits.1.trans above.le, below⟩, fun a b different =>
      (estimate a b).trans_lt (mul_lt_mul_of_pos_right above (dist_pos.mpr different))⟩
  rintro ⟨k, limits, estimate⟩
  refine ⟨k, limits, fun a b => ?_⟩
  by_cases equal : a = b
  · simp [equal]
  exact (estimate a b equal).le
abbrev StrictFactorBoundsOnDistinctPairsCharacterizeStrongContractions := @p178_l16_distinct

abbrev UnitInterior := Ioo (0:ℝ) 1
def halveSquare (x : UnitInterior) : UnitInterior :=
  ⟨x.val^2 / 2, half_pos (sq_pos_of_pos x.property.1), by
    nlinarith [x.property.1, x.property.2]⟩

theorem p178_l21 : Subtype.val '' range halveSquare = Ioo (0:ℝ) (1/2) := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨(halveSquare x).property.1, show x.val^2 / 2 < 1/2 by
      nlinarith [x.property.1, x.property.2]⟩
  rintro ⟨positive, small⟩
  have square := Real.sq_sqrt (show 0 ≤ 2*y by linarith)
  let x : UnitInterior := ⟨Real.sqrt (2*y), Real.sqrt_pos.mpr (by linarith), by nlinarith⟩
  exact ⟨_, mem_range_self (f := halveSquare) x, show Real.sqrt (2*y)^2 / 2 = y by linarith⟩
abbrev HalfSquaringHasExactlyTheLowerHalfIntervalAsImage := p178_l21

theorem p178_l23_counterexample :
    ¬ ∀ a b, dist (halveSquare a) (halveSquare b) < dist a b := by
  let x : UnitInterior := ⟨1/2, by norm_num⟩
  intro decreases
  simpa using decreases x x
abbrev HalfSquaringCannotStrictlyDecreaseAZeroDistance := p178_l23_counterexample

theorem halfSquareRatio (a b : UnitInterior) :
    dist (halveSquare a) (halveSquare b) = (a.val+b.val)/2 * dist a b := by
  change dist (a.val^2 / 2) (b.val^2 / 2) = _ * dist a.val b.val
  rw [Real.dist_eq, Real.dist_eq, show a.val^2/2 - b.val^2/2 =
    (a.val+b.val)/2 * (a.val-b.val) by ring, abs_mul,
    abs_of_pos (half_pos (add_pos a.property.1 b.property.1))]

-- The points are distinct because of Errata OSearcoid-026.
theorem question_9_9_3_distinct :
    (∀ a b, a ≠ b → dist (halveSquare a) (halveSquare b) < dist a b) ∧
      ¬ StrongContraction halveSquare := by
  constructor
  · intro a b different
    rw [halfSquareRatio]
    exact mul_lt_of_lt_one_left (dist_pos.mpr different) (by linarith [a.property.2, b.property.2])
  rintro ⟨k, ⟨nonnegative, below⟩, bound⟩
  obtain ⟨s, ks, upper⟩ := exists_between below
  obtain ⟨t, st, last⟩ := exists_between upper
  let a : UnitInterior := ⟨s, nonnegative.trans_lt ks, upper⟩
  let b : UnitInterior := ⟨t, nonnegative.trans_lt (ks.trans st), last⟩
  have different : a ≠ b := fun same => st.ne (congrArg Subtype.val same)
  have estimate := bound a b
  rw [halfSquareRatio] at estimate
  have impossible : (s+t)/2 ≤ k := le_of_mul_le_mul_right estimate (dist_pos.mpr different)
  linarith
abbrev StrictlyShrinkingEveryDistinctPairNeedNotGiveAStrongContraction :=
  question_9_9_3_distinct

theorem p178_l36 {k : ℝ} (nonnegative : 0 ≤ k)
    (estimate : ∀ a b, dist (f a) (f b) ≤ k * dist a b) (a b : X) (n : ℕ) :
    dist (f^[n] a) (f^[n] b) ≤ k^n * dist a b := by
  induction n with
  | zero => simp
  | succ n previous =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
    exact (estimate _ _).trans (mul_le_mul_of_nonneg_left previous nonnegative)
abbrev IterationRaisesTheDistanceFactorToAPower := @p178_l36

theorem theorem_9_9_4_i (strong : StrongContraction f) (a b : X) :
    Tendsto (fun n : ℕ => dist (f^[n] a) (f^[n] b)) atTop (𝓝 0) := by
  obtain ⟨k, limits, bound⟩ := strong
  exact squeeze_zero (fun _ => dist_nonneg) (p178_l36 limits.1 bound a b)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one limits.1 limits.2).mul_const (dist a b))
abbrev TwoOrbitsOfAStrongContractionApproachEachOther := @theorem_9_9_4_i

theorem p179_l03 {k : ℝ} (limits : k ∈ Ico (0:ℝ) 1)
    (estimate : ∀ a b, dist (f a) (f b) ≤ k * dist a b) (x : X) (m n : ℕ) :
    dist (f^[m] x) (f^[m+n] x) ≤ k^m / (1-k) * dist x (f x) := by
  have initial : dist x (f^[n] x) ≤ dist x (f x) / (1-k) := by
    have denominator : 0 < 1-k := sub_pos.mpr limits.2
    induction n with
    | zero => simpa using div_nonneg (dist_nonneg (x := x) (y := f x)) denominator.le
    | succ n previous =>
      rw [iterate_succ_apply']
      apply (dist_triangle _ (f x) _).trans
      apply (add_le_add le_rfl ((estimate x _).trans
        (mul_le_mul_of_nonneg_left previous limits.1))).trans
      exact le_of_eq (by field_simp <;> ring)
  rw [iterate_add_apply, div_mul_eq_mul_div, mul_div_assoc]
  exact (p178_l36 limits.1 estimate x _ m).trans
    (mul_le_mul_of_nonneg_left initial (pow_nonneg limits.1 m))
abbrev UniformGeometricBoundForAnEntireOrbitTail := @p179_l03

theorem theorem_9_9_4_ii (strong : StrongContraction f) (x : X) :
    CauchySeq (fun n : ℕ => f^[n] x) := by
  obtain ⟨k, limits, bound⟩ := strong
  apply cauchySeq_of_le_geometric k (dist x (f x)) limits.2
  intro n
  change dist (f^[n] x) (f^[n.succ] x) ≤ dist x (f x) * k^n
  rw [iterate_succ_apply, mul_comm]
  exact p178_l36 limits.1 bound x (f x) n
abbrev EveryStrongContractionOrbitIsCauchy := @theorem_9_9_4_ii

def halvePositive (x : Ioi (0:ℝ)) : Ioi (0:ℝ) :=
  ⟨x.val/2, mem_Ioi.mpr (half_pos (mem_Ioi.mp x.property))⟩

theorem p177_l36 : StrongContraction halvePositive ∧ ¬ ∃ x, halvePositive x = x := by
  refine ⟨⟨1/2, by norm_num, fun x y => ?_⟩, ?_⟩
  · change dist (x.val/2) (y.val/2) ≤ 1/2 * dist x.val y.val
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact le_of_eq (by ring)
  rintro ⟨x, fixed⟩
  have equal : x.val/2 = x.val := congrArg Subtype.val fixed
  linarith [show 0 < x.val from x.property]
abbrev AStrongContractionOnAnIncompleteRayCanLackAFixedPoint := p177_l36

abbrev UpperRay := Ici (1:ℝ)
def addReciprocal (x : UpperRay) : UpperRay :=
  ⟨x.val + x.val⁻¹, mem_Ici.mpr (le_add_of_le_of_nonneg (mem_Ici.mp x.property)
    (inv_nonneg.mpr (zero_le_one.trans (mem_Ici.mp x.property))))⟩

theorem reciprocalRatio (a b : UpperRay) :
    dist (addReciprocal a) (addReciprocal b) = (1 - (a.val*b.val)⁻¹) * dist a b := by
  have lower : 1 ≤ a.val*b.val := one_le_mul_of_one_le_of_one_le a.property b.property
  have first : 0 < a.val := zero_lt_one.trans_le a.property
  have second : 0 < b.val := zero_lt_one.trans_le b.property
  change dist (a.val+a.val⁻¹) (b.val+b.val⁻¹) = _ * dist a.val b.val
  rw [Real.dist_eq, Real.dist_eq, show a.val+a.val⁻¹-(b.val+b.val⁻¹) =
    (1-(a.val*b.val)⁻¹)*(a.val-b.val) by field_simp <;> ring, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ lower))]

theorem exercise_9_14 : p177_l32 addReciprocal ∧ ¬ StrongContraction addReciprocal := by
  refine ⟨⟨1, le_rfl, zero_lt_one, fun a b => ?_⟩, ?_⟩
  · rw [reciprocalRatio]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ (inv_nonneg.mpr
      (zero_le_one.trans (one_le_mul_of_one_le_of_one_le a.property b.property)))) dist_nonneg
  rintro ⟨k, limits, bound⟩
  have gap := sub_pos.mpr limits.2
  let t := 1/(1-k)+1
  have above : 1 < t := lt_add_of_pos_left _ (one_div_pos.mpr gap)
  let a : UpperRay := ⟨1, mem_Ici.mpr le_rfl⟩
  let b : UpperRay := ⟨t, above.le⟩
  have different : a ≠ b := fun equal => above.ne (congrArg Subtype.val equal)
  have estimate := bound a b
  rw [reciprocalRatio] at estimate
  have factor : 1 - (1*t)⁻¹ ≤ k := le_of_mul_le_mul_right estimate (dist_pos.mpr different)
  rw [one_mul, ← one_div] at factor
  have small : 1/t < 1-k := (div_lt_iff₀ (zero_lt_one.trans above)).mpr (by
    rw [mul_comm]; exact (div_lt_iff₀ gap).mp (lt_add_one (1/(1-k))))
  linarith
abbrev AddingTheReciprocalIsNonexpansiveButNotStronglyContractive := exercise_9_14

end OSearcoid.MetricSpaces.Chapter09
