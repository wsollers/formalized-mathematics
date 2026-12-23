import OSearcoid.MetricSpaces.Chapter09.Cantor
import OSearcoid.MetricSpaces.Chapter09.Lipschitz
import OSearcoid.MetricSpaces.Chapter09.Examples
import OSearcoid.MetricSpaces.Chapter08.Products

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter09

open Set Metric Chapter01 Chapter04

section Coordinates
variable {ι Z : Type*} [Fintype ι] [Nonempty ι] {E : ι → Type*}
  [∀ i, MetricSpace (E i)] [MetricSpace Z]
  {d : (∀ i, E i) → (∀ i, E i) → ℝ} (conserving : definition_1_6_2 d)

theorem theorem_9_8_1 (i : ι) :
    letI := conserving.1.toSpace
    PositiveLipschitzConstant 1 (fun x : ∀ j, E j => x i) := by
  refine ⟨zero_lt_one, fun x y => ?_⟩
  rw [one_mul]
  exact (dist_le_pi_dist x y i).trans (conserving.2 x y).1
abbrev ConservingProjectionsHaveConstantOne := @theorem_9_8_1

theorem theorem_9_8_2_i (f : Z → ∀ i, E i) :
    (letI := conserving.1.toSpace.toPseudoMetricSpace.toUniformSpace; UniformContinuous f) ↔
      ∀ i, UniformContinuous (fun z => f z i) := by
  letI productMetric := conserving.1.toSpace
  letI productDistances := productMetric.toPseudoMetricSpace
  letI := @PseudoMetricSpace.toPseudoEMetricSpace _ productDistances
  letI := productDistances.toUniformSpace
  constructor
  · intro uniform i
    exact (asLipschitz (theorem_9_8_1 conserving i)).uniformContinuous.comp uniform
  intro coordinates
  apply Metric.uniformContinuous_iff.mpr
  intro ε positive
  have size : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  let estimate (i : ι) (t : ℝ) :=
    ∀ a b, dist a b = t → dist (f a i) (f b i) < ε / Fintype.card ι
  have each (i : ι) : ∃ r > 0, ∀ t < r, estimate i t := by
    obtain ⟨r, radius, bound⟩ := Metric.uniformContinuous_iff.mp (coordinates i) _
      (div_pos positive size)
    exact ⟨r, radius, fun t small a b equal => bound (equal.trans_lt small)⟩
  obtain ⟨δ, radius, common⟩ := commonRadius (finite_univ (α := ι))
    (P := estimate) (fun i _ => each i)
  refine ⟨δ, radius, ?_⟩
  intro a b near
  exact p081_l29 conserving positive (f b) (f a) fun i => common i trivial _ near a b rfl
abbrev UniformContinuityIntoConservingProductsIsCoordinatewise := @theorem_9_8_2_i

theorem p177_l24 {f : Z → ∀ i, E i} {constants : ι → ℝ}
    (bounds : ∀ i, PositiveLipschitzConstant (constants i) (fun z => f z i)) :
    letI := conserving.1.toSpace
    PositiveLipschitzConstant (∑ i, constants i) f := by
  refine ⟨Finset.sum_pos (fun i _ => (bounds i).1) Finset.univ_nonempty, fun x y => ?_⟩
  rw [Finset.sum_mul]
  exact (conserving.2 (f x) (f y)).2.trans (Finset.sum_le_sum fun i _ => (bounds i).2 x y)
abbrev CoordinateConstantsSumToAProductBound := @p177_l24

theorem theorem_9_8_2_ii (f : Z → ∀ i, E i) :
    (letI := conserving.1.toSpace; hasConstant f) ↔ ∀ i, hasConstant (fun z => f z i) := by
  constructor
  · rintro ⟨k, positive, bound⟩ i
    exact ⟨k, positive, fun a b =>
      ((dist_le_pi_dist (f a) (f b) i).trans (conserving.2 (f a) (f b)).1).trans (bound a b)⟩
  intro coordinates
  unfold hasConstant at coordinates
  choose constants bounds using coordinates
  exact ⟨_, p177_l24 conserving bounds⟩
abbrev LipschitzContinuityIntoConservingProductsIsCoordinatewise := @theorem_9_8_2_ii
end Coordinates

abbrev PositiveRay := Ioi (0 : ℝ)

def reciprocalCoordinate : (Fin 1 → PositiveRay) ≃ₜ PositiveRay where
  toFun x := ⟨(x 0).val⁻¹, mem_Ioi.mpr (inv_pos.mpr (mem_Ioi.mp (x 0).property))⟩
  invFun t _ := ⟨t.val⁻¹, mem_Ioi.mpr (inv_pos.mpr (mem_Ioi.mp t.property))⟩
  left_inv x := by
    funext i
    rw [Subsingleton.elim i 0]
    exact Subtype.ext (inv_inv _)
  right_inv t := Subtype.ext (inv_inv _)
  continuous_toFun := by
    have coordinate : Continuous (fun x : Fin 1 → PositiveRay => (x 0).val) :=
      continuous_subtype_val.comp (continuous_apply (0 : Fin 1))
    exact (coordinate.inv₀ (fun x => (mem_Ioi.mp (x 0).property).ne')).subtype_mk _
  continuous_invFun := continuous_pi fun _ =>
    (continuous_subtype_val.inv₀ (fun x : PositiveRay => (mem_Ioi.mp x.property).ne')).subtype_mk _

def reciprocalProduct : MetricSpace (Fin 1 → PositiveRay) :=
  MetricSpace.induced reciprocalCoordinate reciprocalCoordinate.injective inferInstance

theorem p303_l64 : definition_4_5_2_metric (X := fun _ : Fin 1 => PositiveRay) reciprocalProduct ∧
    ∀ a b, reciprocalProduct.dist a b = |(a 0).val⁻¹ - (b 0).val⁻¹| := by
  have same : underlyingTopology reciprocalProduct =
      (inferInstance : TopologicalSpace (Fin 1 → PositiveRay)) :=
    reciprocalCoordinate.isInducing.eq_induced.symm
  refine ⟨?_, fun a b => Real.dist_eq (a 0).val⁻¹ (b 0).val⁻¹⟩
  change {S | @IsOpen _ (underlyingTopology reciprocalProduct) S} = _
  rw [same]
  exact Set.ext fun W => (boxTopology W).symm
abbrev InverseCoordinateDistanceIsAOneFactorProductMetric := p303_l64

theorem p303_l67 {δ : ℝ} (radius : 0 < δ) :
    let a := 1 / Real.sqrt δ
    0 < a ∧ |a⁻¹ - (a+1)⁻¹| < δ ∧ |a - (a+1)| = 1 := by
  have root := Real.sqrt_pos.mpr radius
  let a := 1 / Real.sqrt δ
  have positive : 0 < a := one_div_pos.mpr root
  have identity : δ * a ^ 2 = 1 := by
    unfold a
    rw [div_pow, Real.sq_sqrt radius.le]
    field_simp
  refine ⟨positive, ?_, by simp⟩
  change |a⁻¹ - (a+1)⁻¹| < δ
  rw [show a⁻¹ - (a+1)⁻¹ = 1 / (a * (a+1)) by field_simp <;> ring,
    abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos radius positive]
abbrev ReciprocalSquareRootWitnessCollapsesAUnitStep := @p303_l67

theorem exercise_9_6 :
    ∃ space : MetricSpace (Fin 1 → PositiveRay),
      definition_4_5_2_metric (X := fun _ : Fin 1 => PositiveRay) space ∧
      ¬ uniformFrom space (fun x => x 0) := by
  refine ⟨reciprocalProduct, p303_l64.1, fun uniform => ?_⟩
  obtain ⟨δ, radius, bound⟩ := (@Metric.uniformContinuous_iff (Fin 1 → PositiveRay)
    PositiveRay reciprocalProduct.toPseudoMetricSpace inferInstance (fun x => x 0)).mp
      uniform 1 zero_lt_one
  obtain ⟨positive, near, far⟩ := p303_l67 radius
  let a : PositiveRay := ⟨1 / Real.sqrt δ, mem_Ioi.mpr positive⟩
  let b : PositiveRay := ⟨a.val + 1, mem_Ioi.mpr (add_pos positive zero_lt_one)⟩
  have close : reciprocalProduct.dist (fun _ => a) (fun _ => b) < δ := by
    rw [p303_l64.2]; exact near
  have conflict : dist a.val b.val < 1 := bound (a := fun _ => a) (b := fun _ => b) close
  rw [Real.dist_eq] at conflict
  exact conflict.ne far
abbrev AProductProjectionNeedNotBeUniformlyContinuous := exercise_9_6

end OSearcoid.MetricSpaces.Chapter09
