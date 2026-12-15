import Zorich.MathematicalAnalysis1.Chapter07.Distance
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.Asymptotics.Lemmas

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Asymptotics InnerProductGeometry
open scoped Matrix RealInnerProductSpace
variable {m n k : ℕ} {X : Type*} {l : Filter X}

-- 447:7-31 Vector addition and scalar multiplication act by coordinates in the real module.
theorem p447_l07 (x y : Point m) (r : ℝ) (i : Fin m) :
    (x + y) i = x i + y i ∧ (r • x) i = r * x i := ⟨rfl,rfl⟩

-- 447:32-38 The standard orthonormal basis provides the maximal independent family.
abbrev p447_l32 (i : Fin m) := EuclideanSpace.basisFun (Fin m) ℝ i

-- 447:36-38 The real dimension is the number of slots.
theorem p447_l36 : Module.finrank ℝ (Point m) = m := finrank_euclideanSpace_fin

-- 447:39-448:9 Explicit finite sum for the repeated-index expansion (8.4–5).
theorem p447_l39 (x : Point m) : ∑ i, x i • p447_l32 i = x :=
  (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr x

-- 448:11-15 The two-scalar identity is equivalent to additivity and homogeneity.
theorem p448_l11 {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
    (f : E → F) : IsLinearMap ℝ f ↔ ∀ (a b : ℝ) (x y : E),
      f (a • x + b • y) = a • f x + b • f y := by
  constructor
  · intro h a b x y
    rw [h.map_add,h.map_smul,h.map_smul]
  · exact fun h => ⟨fun x y => by simpa using h 1 1 x y,
      fun a x => by simpa using h a 0 x x⟩

variable (u : Module.Basis (Fin m) ℝ (Point m)) (v : Module.Basis (Fin n) ℝ (Point n))
  (w : Module.Basis (Fin k) ℝ (Point k)) (A B : Point m →ₗ[ℝ] Point n)

-- 448:16-23 Image coordinates are entries of the corresponding column.
theorem p448_l16 (i : Fin m) (j : Fin n) :
    LinearMap.toMatrix u v A j i = v.repr (A (u i)) j := LinearMap.toMatrix_apply u v A j i

-- 448:24-42 Expand an arbitrary image by input coordinates and then expand every column.
theorem p448_l24 (x : Point m) : A x = ∑ i, u.repr x i •
    ∑ j, LinearMap.toMatrix u v A j i • v j := by
  simp_rw [p448_l16, v.sum_repr, ← map_smul, ← map_sum, u.sum_repr]

-- 448:43-50 A map is linear precisely when all its coordinate functions are linear.
theorem p448_l43 (f : Point m → Point n) : IsLinearMap ℝ f ↔
    ∀ j, IsLinearMap ℝ (fun x => v.repr (f x) j) := by
  simp only [p448_l11]
  constructor
  · intro h j a b x y
    simp [h]
  · intro h a b x y
    apply v.repr.injective
    ext j
    simpa using h j a b x y

-- 448:51-449:12 The basis-dependent linear equivalence has output rows and input columns; multiply on the left.
theorem p448_l51 (x : Point m) : LinearMap.toMatrix u v A *ᵥ (u.repr x) = v.repr (A x) :=
  LinearMap.toMatrix_mulVec_repr u v A x

-- 449:13-16 Linear combinations of vector-valued functions are pointwise.
theorem p449_l13 (f g : X → Point n) (a b : ℝ) (x : X) :
    (a • f + b • g) x = a • f x + b • g x := rfl

-- 449:17-21 Corresponding matrices combine with the same coefficients.
theorem p449_l17 (a b : ℝ) : LinearMap.toMatrix u v (a • A + b • B) =
    a • LinearMap.toMatrix u v A + b • LinearMap.toMatrix u v B := by rw [map_add,map_smul,map_smul]

-- 449:22-27 Postcomposition gives left multiplication.
theorem p449_l22 (C : Point n →ₗ[ℝ] Point k) : LinearMap.toMatrix u w (C.comp A) =
    LinearMap.toMatrix v w C * LinearMap.toMatrix u v A := LinearMap.toMatrix_comp u v w C A

-- 449:29-34 The Euclidean norm is the square root of the sum of squares.
theorem p449_l29 (x : Point m) : ‖x‖ = Real.sqrt (∑ i, (x i)^2) := by simpa using p430_l08 x 0

-- 449:35-450:5 The four norm laws, including absolute homogeneity, hold for every real normed space.
theorem p449_l35 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) (a : ℝ) :
    0 ≤ ‖x‖ ∧ (‖x‖ = 0 ↔ x = 0) ∧ ‖a • x‖ = |a| * ‖x‖ ∧ ‖x+y‖ ≤ ‖x‖ + ‖y‖ :=
  ⟨norm_nonneg _,norm_eq_zero,by rw [norm_smul,Real.norm_eq_abs],norm_add_le _ _⟩

-- 450:6-16 Length equals distance to zero; both distance and difference norm detect convergence.
theorem p450_l06 (f : X → Point m) (x y : Point m) : ‖y - x‖ = dist x y ∧ ‖x‖ = dist 0 x ∧
    (Tendsto f l (𝓝 x) ↔ Tendsto (fun z => ‖f z - x‖) l (𝓝 0)) := by
  exact ⟨by rw [dist_comm,dist_eq_norm], by simp,
    by simpa only [dist_eq_norm] using (tendsto_iff_dist_tendsto_zero (f := f) (a := x) (x := l))⟩

-- 450:17-20 Triangle inequality for an arbitrary finite list.
theorem p450_l17 (x : Fin k → Point m) : ‖∑ i, x i‖ ≤ ∑ i, ‖x i‖ := norm_sum_le _ _

-- 450:21-24 Compare norms along the specified base.
abbrev p450_l21 (l : Filter X) (f : X → Point m) (g : X → Point n) := f =o[l] g

-- 450:25-36 Each absolute coordinate is below the norm, itself bounded by the sum of absolute coordinates.
theorem p450_l25 (x : Point m) : (∀ i, |x i| ≤ ‖x‖) ∧ ‖x‖ ≤ ∑ i, |x i| := by
  refine ⟨fun i => by simpa using (p430_l49 x 0 i).1, ?_⟩
  have b := norm_sum_le Finset.univ (fun i => x i • p447_l32 i)
  rw [p447_l39] at b
  simpa [norm_smul,p447_l32, Real.norm_eq_abs] using
    b

variable {f : X → Point m} {g : X → Point n}
private theorem coordO (i : Fin m) : (fun z => f z i) =O[l] f :=
  isBigO_of_le _ (fun z => by simpa using (p450_l25 (f z)).1 i)
private theorem vecO : f =O[l] (fun z => ∑ i, ‖f z i‖) :=
  isBigO_of_le _ fun z => by
    simp only [Real.norm_eq_abs]
    exact (p450_l25 (f z)).2.trans (le_abs_self _)

-- 450:37-45 Small order is equivalent to small order of every component.
theorem p450_l37 : f =o[l] g ↔ ∀ i, (fun z => f z i) =o[l] g := by
  exact ⟨fun h i => (coordO i).trans_isLittleO h,
    fun h => vecO.trans_isLittleO (IsLittleO.sum fun i _ => (h i).norm_left)⟩

-- 450:46-47 Bounded order compares the two lengths.
abbrev p450_l46 (l : Filter X) (f : X → Point m) (g : X → Point n) := f =O[l] g

-- 450:48-57 Bounded order is equivalent to bounded order of every component.
theorem p450_l48 : f =O[l] g ↔ ∀ i, (fun z => f z i) =O[l] g := by
  exact ⟨fun h i => (coordO i).trans h, fun h => vecO.trans (IsBigO.sum fun i _ => (h i).norm_left)⟩

-- 450:58-81 Bound the image by the weighted column norms and then their sum times the input norm.
theorem p450_l58 (h : Point m) : ‖A h‖ ≤ ∑ i, ‖A (p447_l32 i)‖ * |h i| ∧
    (∑ i, ‖A (p447_l32 i)‖ * |h i|) ≤ (∑ i, ‖A (p447_l32 i)‖) * ‖h‖ := by
  constructor
  · have e : A h = ∑ i, h i • A (p447_l32 i) := by
      conv_lhs => rw [← p447_l39 h]
      simp only [map_sum,map_smul]
    rw [e]
    simpa [norm_smul, Real.norm_eq_abs, mul_comm] using
      norm_sum_le Finset.univ (fun i => h i • A (p447_l32 i))
  · rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ((p450_l25 h).1 i) (norm_nonneg _)

-- 451:4-11 Linear growth at zero, continuity everywhere and uniform continuity.
theorem p451_l04 : (⇑A =O[𝓝 0] id) ∧ Continuous A ∧ UniformContinuous A := by
  let L := A.toContinuousLinearMap
  exact ⟨L.isBigO_id _, L.continuous, L.uniformContinuous⟩

-- 451:13-21 Positivity, definiteness, symmetry, homogeneity and additivity of the real scalar product.
theorem p451_l13 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y z : E) (r : ℝ) :
    0 ≤ ⟪x,x⟫ ∧ (⟪x,x⟫ = 0 ↔ x = 0) ∧ ⟪x,y⟫ = ⟪y,x⟫ ∧
    ⟪r • x,y⟫ = r * ⟪x,y⟫ ∧ ⟪x+y,z⟫ = ⟪x,z⟫ + ⟪y,z⟫ :=
  ⟨real_inner_self_nonneg,inner_self_eq_zero,real_inner_comm _ _,real_inner_smul_left _ _ _,inner_add_left _ _ _⟩

-- 451:22-27 Gram matrix expression relative to an arbitrary basis.
theorem p451_l22 (x y : Point m) : ⟪x,y⟫ = ∑ i, ∑ j, ⟪u i,u j⟫ * u.repr x i * u.repr y j := by
  conv_lhs => rw [← u.sum_repr x, ← u.sum_repr y]
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intros; ring

-- 451:28-28 Orthogonal means vanishing scalar product.
abbrev p451_l28 (x y : Point m) := ⟪x,y⟫ = 0

-- 451:29-35 The Gram matrix is the Kronecker delta exactly in an orthonormal frame.
theorem p451_l29 : Orthonormal ℝ u ↔ ∀ i j, ⟪u i,u j⟫ = if i = j then 1 else 0 := orthonormal_iff_ite

-- 451:36-42 In Cartesian coordinates only the diagonal terms remain.
theorem p451_l36 (hu : Orthonormal ℝ u) (x y : Point m) : ⟪x,y⟫ = ∑ i, u.repr x i * u.repr y i := by
  rw [p451_l22 u]; simp [(p451_l29 u).mp hu, ite_mul]

-- 452:4-8 Inner square gives squared Euclidean length.
theorem p452_l04 (x : Point m) : ⟪x,x⟫ = ‖x‖^2 := real_inner_self_eq_norm_sq x

-- 452:9-10 Squared scalar product is bounded by the product of inner squares.
theorem p452_l09 (x y : Point m) : ⟪x,y⟫^2 ≤ ⟪x,x⟫ * ⟪y,y⟫ := by
  rw [p452_l04,p452_l04,← mul_pow,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) _

-- 452:11-15 The chosen angle is in the closed half-turn and realizes the cosine formula even for a zero vector.
theorem p452_l11 (x y : Point m) : angle x y ∈ Icc 0 Real.pi ∧ ⟪x,y⟫ = ‖x‖ * ‖y‖ * Real.cos (angle x y) :=
  ⟨⟨angle_nonneg _ _,angle_le_pi _ _⟩,by rw [mul_comm, cos_angle_mul_norm_mul_norm]⟩

-- 452:16-20 Every real linear functional has exactly one representing vector.
theorem p452_l16 (L : Point m →ₗ[ℝ] ℝ) : ∃! v : Point m, ∀ x, L x = ⟪v,x⟫ := by
  let e := InnerProductSpace.toDual ℝ (Point m)
  refine ⟨e.symm L.toContinuousLinearMap, fun x => ?_, fun y hy => ?_⟩
  · exact (congrArg (fun F : Point m →L[ℝ] ℝ => F x) (e.apply_symm_apply L.toContinuousLinearMap)).symm
  · apply e.injective
    rw [e.apply_symm_apply]
    ext x
    exact (hy x).symm

abbrev TupleOperations := @p447_l07
abbrev Axis := @p447_l32
abbrev TupleDimension := @p447_l36
abbrev AxisExpansion := @p447_l39
abbrev LinearCombinationCriterion := @p448_l11
abbrev ImageColumn := @p448_l16
abbrev LinearExpansion := @p448_l24
abbrev CoordinateLinearity := @p448_l43
abbrev ColumnAction := @p448_l51
abbrev PointwiseCombination := @p449_l13
abbrev LinearMatrixCombination := @p449_l17
abbrev LinearMatrixComposition := @p449_l22
abbrev VectorLength := @p449_l29
abbrev RealNormLaws := @p449_l35
abbrev NormConvergence := @p450_l06
abbrev FiniteTriangle := @p450_l17
abbrev VectorLittleO := @p450_l21
abbrev CoordinateSandwich := @p450_l25
abbrev LittleOByCoordinates := @p450_l37
abbrev VectorBigO := @p450_l46
abbrev BigOByCoordinates := @p450_l48
abbrev AxisImageBound := @p450_l58
abbrev LinearGrowth := @p451_l04
abbrev ScalarProductLaws := @p451_l13
abbrev GramExpansion := @p451_l22
abbrev OrthogonalVectors := @p451_l28
abbrev OrthonormalCoordinates := @p451_l29
abbrev CartesianProductSum := @p451_l36
abbrev EuclideanSquare := @p452_l04
abbrev SchwarzSquare := @p452_l09
abbrev VectorAngle := @p452_l11
abbrev FunctionalRepresentative := @p452_l16

end
end Zorich.MathematicalAnalysis1.Chapter08
