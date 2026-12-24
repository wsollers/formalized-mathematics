import Tao.Analysis2.Chapter06.BoundedTransformations
import Tao.Analysis1.Chapter10.Differentiation

/-! Lemma 6.2.1, Definition 6.2.2 and Exercise 6.2.1, PDF 132–135.
Functions have ambient representatives, evaluated only on the given
domain. As in Volume I both membership and accumulation are required.
The denominator is the length of the increment. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Filter Topology Set Tao.Analysis1.Chapter09 Tao.Analysis1.Chapter10

theorem p132_l28 {E : Set ℝ} {f : ℝ → ℝ} {x L : ℝ} (hx : x ∈ E) (ha : Cluster E x) :
    HasSlope E f x L ↔ Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[E \ {x}] x) (𝓝 L) := by
  exact ⟨fun h => valueT h.2,fun h => ⟨hx,(definition_9_3_6_iff ha).mpr h⟩⟩

abbrev OneVariableQuotient := @p132_l28

theorem lemma_6_2_1 {E : Set ℝ} {f : ℝ → ℝ} {x L : ℝ} (hx : x ∈ E) (ha : Cluster E x) :
    HasSlope E f x L ↔ Tendsto (fun y => |f y - (f x + L*(y-x))| / |y-x|)
      (𝓝[E \ {x}] x) (𝓝 0) := by
  rw [p132_l28 hx ha,tendsto_iff_norm_sub_tendsto_zero]
  apply tendsto_congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have h : y-x ≠ 0 := sub_ne_zero.mpr hy.2
  rw [Real.norm_eq_abs,← abs_div]
  congr 1
  field_simp
  ring

abbrev LinearErrorCriterion := @lemma_6_2_1
abbrev exercise_6_2_1 := @lemma_6_2_1
abbrev VerifyLinearErrorCriterion := @exercise_6_2_1

variable {m n : ℕ} [NeZero m] [NeZero n]
variable {E : Set (RowVector n)} {f L : RowVector n → RowVector m} {x : RowVector n}

def relativeError (f L : RowVector n → RowVector m) (x y : RowVector n) :=
  ‖f y - (f x + L (y-x))‖ / ‖y-x‖

def definition_6_2_2 (E : Set (RowVector n)) (f : RowVector n → RowVector m)
    (x : RowVector n) (L : RowVector n → RowVector m) :=
  x ∈ E ∧ x ∈ closure (E \ {x}) ∧ LinearTransformation L ∧
    Tendsto (relativeError f L x) (𝓝[E \ {x}] x) (𝓝 0)

abbrev HasTotalDerivative := @definition_6_2_2

theorem p133_l33 (x : RowVector n) : ‖x‖ = Real.sqrt (∑ i, x i ^ 2) := by
  simp only [EuclideanSpace.norm_eq,Real.norm_eq_abs,sq_abs]

abbrev VectorLengthFormula := @p133_l33

theorem relativeErrorAtBase (f L : RowVector n → RowVector m) (x : RowVector n) :
    relativeError f L x x = 0 := by simp [relativeError]

theorem totalDerivativeBridge (hx : x ∈ E) (ha : x ∈ closure (E \ {x}))
    (hL : LinearTransformation L) :
    HasTotalDerivative E f x L ↔ HasFDerivWithinAt f (asContinuousLinearMap hL) E x := by
  have he : (fun y => ‖y-x‖⁻¹ * ‖f y - f x - asContinuousLinearMap hL (y-x)‖) =
      relativeError f L x := by
    funext y
    rw [relativeError,div_eq_inv_mul,sub_add_eq_sub_sub]
    rfl
  rw [hasFDerivWithinAt_iff_tendsto,he]
  constructor
  · intro h
    have hu : insert x (E \ {x}) = E := by
      ext y
      by_cases hy : y = x <;> simp [hy,hx]
    have hv : Tendsto (relativeError f L x) (pure x) (𝓝 0) := by
      rw [Tendsto,Filter.map_pure,relativeErrorAtBase]
      exact pure_le_nhds _
    have hi : Tendsto (relativeError f L x) (𝓝[insert x (E \ {x})] x) (𝓝 0) := by
      rw [nhdsWithin_insert]
      exact hv.sup h.2.2.2
    rwa [hu] at hi
  · intro h
    exact ⟨hx,ha,hL,h.mono_left (nhdsWithin_mono _ sdiff_subset)⟩

theorem puncturedInterior (hx : x ∈ interior E) : 𝓝[E \ {x}] x = 𝓝[≠] x := by
  rw [sdiff_eq,nhdsWithin_inter,nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hx)]
  exact inf_eq_right.mpr nhdsWithin_le_nhds

theorem interiorAccumulation (hx : x ∈ interior E) : x ∈ closure (E \ {x}) := by
  rw [mem_closure_iff_nhdsWithin_neBot,puncturedInterior hx]
  infer_instance

end

end Tao.Analysis2.Chapter06
