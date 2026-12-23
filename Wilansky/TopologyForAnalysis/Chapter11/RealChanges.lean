import Wilansky.TopologyForAnalysis.Chapter11.Covers
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Algebra.UniformMulAction

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace
open scoped Uniformity
variable {X : Type*}

def example_11_1_2_a : PseudoMetricSpace ℝ :=
  PseudoMetricSpace.induced (fun x : ℝ => 2*x) inferInstance
abbrev DoubledDistance := example_11_1_2_a -- 223:20-23
def example_11_1_2_b : PseudoMetricSpace ℝ :=
  PseudoMetricSpace.induced Chapter04.LineToOpenInterval inferInstance
abbrev CompressedDistance := example_11_1_2_b -- 223:22-25

theorem example_11_1_2_scaled :
    (∀ x y, @dist ℝ DoubledDistance.toDist x y = 2 * dist x y) ∧
    DoubledDistance.toUniformSpace = (inferInstance : UniformSpace ℝ) ∧
    DoubledDistance ≠ (inferInstance : PseudoMetricSpace ℝ) := by
  have formula (x y : ℝ) : dist (2*x) (2*y) = 2 * dist x y := by
    rw [Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine ⟨formula,le_antisymm ?_ ?_,?_⟩
  · apply problem_11_1_9
    intro x y
    change dist x y ≤ dist (2*x) (2*y)
    rw [formula]; linarith [dist_nonneg (x := x) (y := y)]
  · exact uniformContinuous_iff_le_comap.mp (uniformContinuous_id.const_mul' (2:ℝ))
  · intro same
    have bad : @dist ℝ DoubledDistance.toDist 0 1 = dist (0:ℝ) 1 := by rw [same]
    change dist (2*0:ℝ) (2*1) = dist (0:ℝ) 1 at bad
    norm_num [Real.dist_eq] at bad
abbrev DoublingChangesDistanceOnly := example_11_1_2_scaled -- 223:26-28

theorem example_11_1_2_topology :
    CompressedDistance.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace ℝ) :=
  Chapter04.LineToOpenInterval.isEmbedding.eq_induced.symm
abbrev CompressionPreservesTopology := example_11_1_2_topology -- 223:24-26

theorem example_11_1_2_bound (x y : ℝ) :
    |x / (1 + |x|) - y / (1 + |y|)| ≤ |x-y| := by
  have above : 0 < 1 + |x| := by positivity
  have below : 0 < 1 + |y| := by positivity
  rw [div_sub_div _ _ above.ne' below.ne',abs_div,abs_of_pos (mul_pos above below),
    div_le_iff₀ (mul_pos above below)]
  have product := mul_nonneg (abs_nonneg (x-y)) (mul_nonneg (abs_nonneg x) (abs_nonneg y))
  have extra := mul_nonneg (abs_nonneg (x-y)) (add_nonneg (abs_nonneg x) (abs_nonneg y))
  have remainder : abs (x * |y| - y * |x|) ≤ |x-y| * |x| + |x-y| * |y| := by
    rw [show x * |y| - y * |x| = (x-y) * |y| + y * (|y| - |x|) by ring]
    by_cases ordered : |y| ≤ |x|
    · refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_abs]
      have small := abs_abs_sub_abs_le_abs_sub y x
      rw [abs_sub_comm y x] at small
      nlinarith [mul_le_mul_of_nonneg_left small (abs_nonneg y),
        mul_le_mul_of_nonneg_left ordered (abs_nonneg (x-y))]
    · rw [show (x-y) * |y| + y * (|y| - |x|) = (x-y) * |x| + x * (|y| - |x|) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_abs]
      have small := abs_abs_sub_abs_le_abs_sub y x
      rw [abs_sub_comm y x] at small
      nlinarith [mul_le_mul_of_nonneg_left small (abs_nonneg x),
        mul_le_mul_of_nonneg_left (le_of_not_ge ordered) (abs_nonneg (x-y))]
  rw [show x * (1 + |y|) - (1 + |x|) * y = (x-y) + (x * |y| - y * |x|) by ring]
  exact (abs_add_le _ _).trans (by linarith)
abbrev CompressionDoesNotExpand := example_11_1_2_bound -- 223:29-30

theorem example_11_1_2_strict :
    (inferInstance : UniformSpace ℝ) < CompressedDistance.toUniformSpace := by
  refine lt_of_le_not_ge (problem_11_1_9 _ _ ?_) ?_
  · intro x y
    change dist (x/(1+|x|)) (y/(1+|y|)) ≤ dist x y
    simpa [Real.dist_eq] using example_11_1_2_bound x y
  intro reverse
  obtain ⟨r,positive,inside⟩ := (@Metric.uniformity_basis_dist ℝ CompressedDistance).mem_iff.mp
    (UniformSpace.le_def.mp reverse (Metric.dist_mem_uniformity one_pos))
  let x := 2/r
  have pos : 0 < x := by unfold x; positivity
  have gap : dist (x/(1+|x|)) ((x+2)/(1+|x+2|)) < r := by
    rw [Real.dist_eq,abs_of_pos pos,abs_of_pos (by linarith : 0 < x+2),
      abs_sub_comm,show (x+2)/(1+(x+2)) - x/(1+x) = 2/((1+x)*(3+x)) by
        field_simp; ring,abs_of_pos (by positivity),div_lt_iff₀ (by positivity)]
    have cancel : r*x = 2 := by unfold x; field_simp
    have larger : x < (1+x)*(3+x) := by nlinarith [sq_nonneg x]
    exact cancel.symm.trans_lt (mul_lt_mul_of_pos_left larger positive)
  have far : dist x (x+2) < 1 := inside (show (x,x+2) ∈
    @p221_l04 ℝ CompressedDistance r from gap)
  rw [Real.dist_eq,abs_lt] at far
  linarith
abbrev CompressionStrictlyCoarsensUniformity := example_11_1_2_strict -- 223:28-41

theorem problem_11_2_101 [d : PseudoMetricSpace X] :
    (Chapter02.asSpace (Chapter02.problem_2_3_102_b (Chapter02.distSemimetric (X := X))).1).toUniformSpace =
      d.toUniformSpace := by
  let capped := Chapter02.asSpace (Chapter02.problem_2_3_102_b (Chapter02.distSemimetric (X := X))).1
  refine le_antisymm ?_ (problem_11_1_9 d capped fun _ _ => min_le_left _ _)
  apply UniformSpace.le_def.mpr
  apply (@Metric.uniformity_basis_dist X d).ge_iff.mpr
  intro r positive
  apply mem_of_superset ((@Metric.uniformity_basis_dist X capped).mem_of_mem (lt_min positive one_pos))
  rintro ⟨x,y⟩ close
  change min (@dist X d.toDist x y) 1 < min r 1 at close
  change @dist X d.toDist x y < r
  exact lt_of_not_ge fun large => close.not_ge (min_le_min_right 1 large)
abbrev CappingPreservesUniformity := @problem_11_2_101 -- 232:25-26

theorem problem_11_2_4_a : ∃ u : UniformSpace ℝ,
    u.toTopologicalSpace = (inferInstance : TopologicalSpace ℝ) ∧
    UniformContinuous[u,(inferInstance : UniformSpace ℝ)] (fun x : ℝ => x^2) := by
  let square := fun x : ℝ => x^2
  let usual := (inferInstance : UniformSpace ℝ)
  have squareContinuous : Continuous square := continuous_id.pow 2
  refine ⟨usual ⊓ usual.comap square,?_,?_⟩
  · rw [UniformSpace.toTopologicalSpace_inf,UniformSpace.toTopologicalSpace_comap]
    exact inf_eq_left.mpr (continuous_iff_le_induced.mp squareContinuous)
  · change UniformContinuous[usual ⊓ usual.comap square,usual] square
    rw [uniformContinuous_iff_le_comap]
    exact inf_le_right
abbrev GraphUniformityForSquaring := problem_11_2_4_a -- 231:50-52
theorem problem_11_2_4_b : ¬ UniformContinuous (fun x : ℝ => x^2) := by
  intro uniform
  obtain ⟨δ,positive,bound⟩ := Metric.uniformContinuous_iff.mp uniform 1 one_pos
  have small : dist (1/δ) (1/δ+δ/2) < δ := by
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith
  have close := bound small
  rw [Real.dist_eq,abs_lt] at close
  have cancel : 1/δ * δ = 1 := by field_simp
  nlinarith [sq_nonneg δ]
abbrev EuclideanSquareNotUniform := problem_11_2_4_b -- 231:53-54

theorem problem_11_2_10 : ∃ r : ℝ × ℝ → ℝ, Continuous r ∧ (∀ x, r (x,0) = x) ∧
    ¬ UniformContinuous r := by
  refine ⟨fun p => p.1 + p.2 * (p.1^2 - p.1),by fun_prop,by simp,fun uniform => ?_⟩
  apply problem_11_2_4_b
  convert uniform.comp (uniformContinuous_id.prodMk (uniformContinuous_const (b := (1:ℝ)))) using 1
  ext x
  simp
abbrev PlaneRetractionNotUniform := problem_11_2_10 -- 232:23-24

theorem problem_11_2_10_hint_counterexample :
    1 + |(1:ℝ)/2| = 3/2 ∧ ¬ ∃ y : ℝ, y^2 = (-1:ℝ)^3 := by
  refine ⟨by norm_num,?_⟩
  rintro ⟨y,power⟩
  nlinarith [sq_nonneg y]
abbrev NegativeBaseHalfIntegerObstruction := problem_11_2_10_hint_counterexample -- 232:24

theorem problem_11_2_104 : ∃ f : ℝ → ℝ, UniformContinuous f ∧ ¬ UniformContinuous (fun x => f x ^ 2) :=
  ⟨id,uniformContinuous_id,problem_11_2_4_b⟩
abbrev SquareOfIdentityCounterexample := problem_11_2_104 -- 232:31-32

theorem problem_11_2_105 : UniformContinuous (fun x : Icc (0:ℝ) 1 => Real.sqrt x.val) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε pos
  refine ⟨ε^2,by positivity,?_⟩
  intro x y close
  change dist x.val y.val < ε^2 at close
  rw [Real.dist_eq,abs_lt] at close ⊢
  have first := Real.sq_sqrt x.property.1
  have second := Real.sq_sqrt y.property.1
  have firstPos := Real.sqrt_nonneg x.val
  have secondPos := Real.sqrt_nonneg y.val
  constructor
  · by_contra! wrong
    nlinarith [mul_nonneg firstPos (show 0 ≤ Real.sqrt y.val - Real.sqrt x.val by linarith)]
  · by_contra! wrong
    nlinarith [mul_nonneg secondPos (show 0 ≤ Real.sqrt x.val - Real.sqrt y.val by linarith)]
abbrev DirectUniformSquareRoot := problem_11_2_105 -- 232:33-35 Real.sq_sqrt

variable [UniformSpace X] {f g : X → ℝ}
theorem problem_11_2_102 (first : UniformContinuous f) (second : UniformContinuous g)
    {a b : ℝ} (left : ∀ x, |f x| ≤ a) (right : ∀ x, |g x| ≤ b) :
    UniformContinuous fun x => f x * g x := by
  let pair : X → Icc (-a) a × Icc (-b) b :=
    fun x => (⟨f x,abs_le.mp (left x)⟩,⟨g x,abs_le.mp (right x)⟩)
  have uniform : UniformContinuous pair :=
    (first.subtype_mk _).prodMk (second.subtype_mk _)
  exact (CompactSpace.uniformContinuous_of_continuous
    (show Continuous (fun p : Icc (-a) a × Icc (-b) b => p.1.val*p.2.val) by fun_prop)).comp uniform
abbrev ProductOfBoundedUniformMaps := @problem_11_2_102 -- 232:27-28
theorem problem_11_2_106_a (first : UniformContinuous f) (second : UniformContinuous g) (a b : ℝ) :
    UniformContinuous fun x => a*f x + b*g x := (first.const_mul' a).add (second.const_mul' b)
abbrev UniformLinearCombination := @problem_11_2_106_a -- 232:36-40 UniformContinuous.const_mul'
theorem problem_11_2_106_b (first : UniformContinuous f) :
    UniformContinuous fun x => |f x| := uniformContinuous_norm.comp first
abbrev UniformAbsoluteValue := @problem_11_2_106_b -- 232:36-40 uniformContinuous_norm
theorem problem_11_2_106_c (first : UniformContinuous f) (second : UniformContinuous g) :
    UniformContinuous fun x => max (f x) (g x) := by
  convert ((first.add second).add (problem_11_2_106_b (first.sub second))).const_mul' (1/2:ℝ) using 1
  ext x
  rcases le_total (f x) (g x) with le | ge
  · rw [max_eq_right le,abs_of_nonpos (sub_nonpos.mpr le)]; ring
  · rw [max_eq_left ge,abs_of_nonneg (sub_nonneg.mpr ge)]; ring
abbrev UniformMaximum := @problem_11_2_106_c -- 232:36-40
theorem problem_11_2_106_d (first : UniformContinuous f) (second : UniformContinuous g) :
    UniformContinuous fun x => min (f x) (g x) := by
  convert (problem_11_2_106_c first.neg second.neg).neg using 1
  ext x
  change min (f x) (g x) = -max (-f x) (-g x)
  rcases le_total (f x) (g x) with le | ge
  · rw [min_eq_left le,max_eq_left (neg_le_neg le),neg_neg]
  · rw [min_eq_right ge,max_eq_right (neg_le_neg ge),neg_neg]
abbrev UniformMinimum := @problem_11_2_106_d -- 232:36-40

end Wilansky.TopologyForAnalysis.Chapter11
