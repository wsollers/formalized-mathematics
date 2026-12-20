import Lebl.BasicAnalysis2.Chapter08.Norms
import Mathlib.Data.Real.Sign
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Orientation
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter08
open Matrix Module Equiv MeasureTheory
open scoped Matrix RealInnerProductSpace ENNReal
variable {l m n : ℕ}

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ
abbrev op (A : Mat m n) := A.toEuclideanLin.toContinuousLinearMap

abbrev p025_l05 := @LinearMap.toMatrix
abbrev MatrixInBases := @p025_l05 -- 25:5-43 Fixed bases identify linear maps with rectangular coefficient tables.

theorem p025_l44 (A : Mat m n) (x : E n) (i : Fin m) :
    op A x i = ∑ j, A i j * x j := rfl
abbrev RowTimesColumn := @p025_l44 -- 25:44-67 Each output coordinate is the dot product with a matrix row.

theorem p025_l68 (A : Mat m n) (B : Mat n l) (i : Fin m) (k : Fin l) :
    (A*B) i k = ∑ j, A i j*B j k := rfl
abbrev MatrixProductEntries := @p025_l68 -- 25:68-84 Matrix products contract the shared index.

abbrev p025_l77 := @LinearMap.toMatrix_comp
abbrev CompositionInBases := @p025_l77 -- 25:75-26:6 Using the same middle basis makes composition correspond to matrix multiplication.

theorem p026_l07 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b c : Basis (Fin n) ℝ V) :
    ∃ T : V ≃ₗ[ℝ] V, (∀ j, T (b j) = c j) ∧
      ∀ i j, LinearMap.toMatrix b b T.toLinearMap i j = b.repr (c j) i := by
  refine ⟨b.equiv c (Equiv.refl _),fun j => by simp,fun i j => ?_⟩
  simp [LinearMap.toMatrix_apply]
abbrev ChangeOfBasis := @p026_l07 -- 26:7-11 The matrix of the basis-matching isomorphism has the new vectors as columns in the old coordinates.

theorem p026_l12 (A : Mat m n) :
    ‖op A‖ ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) := by
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  rw [p020_l27]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  let y : E n := WithLp.toLp 2 (A i)
  have h := (theorem_8_2_2 y x).1
  rw [hx,mul_one,p020_l18] at h
  have e := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,EuclideanSpace.real_norm_sq_eq] at e
  exact e
abbrev FrobeniusUpperBound := @p026_l12 -- 26:12-70 Rowwise Cauchy–Schwarz bounds the Euclidean operator norm.

theorem p026_l71 (A : Mat m n) :
    ∑ i, ∑ j, A i j ^ 2 ≤ n * ‖op A‖^2 := by
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _ : Fin n, ‖op A‖^2 := by
      apply Finset.sum_le_sum
      intro j _
      have h := (op A).le_opNorm (axis j)
      have e : ‖axis j‖ = 1 := by simp [axis]
      rw [e,mul_one] at h
      have k := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [EuclideanSpace.real_norm_sq_eq] at k
      simpa [p025_l44,axis,EuclideanSpace.single_apply] using k
    _ = _ := by simp
abbrev ColumnBound := @p026_l71 -- 26:71-89 The squared sum of entries costs at most n squared operator norms.

def matrixCoordinates (m n : ℕ) : Mat m n ≃L[ℝ] (E n →L[ℝ] E m) :=
  (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv

theorem proposition_8_2_7 {S : Type*} [TopologicalSpace S] (f : S → Mat m n)
    (g : (E n →L[ℝ] E m) → S) :
    (Continuous f ↔ Continuous (matrixCoordinates m n ∘ f)) ∧
    (Continuous g ↔ Continuous (g ∘ matrixCoordinates m n)) := by
  let e := matrixCoordinates m n
  exact ⟨⟨e.continuous.comp,fun h => by simpa [Function.comp_def,e] using e.symm.continuous.comp h⟩,
    ⟨fun h => h.comp e.continuous,fun h => by simpa [Function.comp_def,e] using h.comp e.symm.continuous⟩⟩
abbrev EntryAndOperatorTopologies := @proposition_8_2_7 -- 26:90-94 Continuity into and out of the operator space is invariant under matrix coordinates.

abbrev p027_l03 := Real.sign
abbrev RealSign := p027_l03 -- 27:3-12 The three-valued sign function.
abbrev p027_l13 := @Equiv.Perm.sign_eq_prod_prod_Ioi
abbrev InversionProduct := @p027_l13 -- 27:13-19 Each inverted pair contributes a factor minus one.
theorem exercise_8_2_7_a (σ : Perm (Fin n)) :
    ∃ l : List (Perm (Fin n)), l.prod = σ ∧ ∀ τ ∈ l, τ.IsSwap :=
  ⟨_,σ.swapFactors.property⟩
abbrev FactorIntoSwaps := @exercise_8_2_7_a -- 32:26-27 Every finite permutation factors into swaps.
theorem exercise_8_2_7_b (l : List (Perm (Fin n))) (h : ∀ τ ∈ l, τ.IsSwap) :
    (∏ i, ∏ j ∈ Finset.Ioi i, (if l.prod i < l.prod j then 1 else (-1 : ℤˣ))) =
    (-1 : ℤˣ)^l.length := by
  rw [← Perm.sign_eq_prod_prod_Ioi,Perm.sign_prod_list_swap h]; rfl
abbrev SwapParity := @exercise_8_2_7_b -- 32:28-29 The sign product is minus one to the swap count, independent of the decomposition.

theorem p027_l22 : Perm.sign (swap (0:Fin 4) 1 * swap 1 3) = 1 := by
  simp [Perm.sign_swap (show (0:Fin 4) ≠ 1 by decide),Perm.sign_swap (show (1:Fin 4) ≠ 3 by decide)]
abbrev EvenFourPermutation := p027_l22 -- 27:20-25 The four-place example uses two swaps and has positive sign.

theorem p027_l26 (A : Mat n n) :
    A.det = ∑ σ : Perm (Fin n), σ.sign • ∏ i, A i (σ i) := by
  rw [← det_transpose,det_apply]; rfl
abbrev SignedExpansion := @p027_l26 -- 27:26-35 The determinant expands by choosing a different column for each row.

theorem proposition_8_2_8_i : det (1 : Mat n n) = 1 := det_one
abbrev IdentityDeterminant := @proposition_8_2_8_i -- 27:37-37 Normalization on the identity.
theorem proposition_8_2_8_ii (A : Mat n n) (j : Fin n) (x y : Fin n → ℝ) (a b : ℝ) :
    (A.updateCol j (a • x + b • y)).det =
      a*(A.updateCol j x).det + b*(A.updateCol j y).det := by
  rw [det_updateCol_add,det_updateCol_smul,det_updateCol_smul]
abbrev LinearOneColumn := @proposition_8_2_8_ii -- 27:38-42 The determinant is linear in one variable column.
theorem proposition_8_2_8_iii (A : Mat n n) {i j : Fin n} (h : i ≠ j) :
    (A.submatrix id (swap i j)).det = -A.det := by simp [det_permute',Perm.sign_swap h]
abbrev ColumnSwapSign := @proposition_8_2_8_iii -- 27:43-43 Swapping different columns reverses sign.
abbrev proposition_8_2_8_iv := @Matrix.det_zero_of_column_eq
abbrev RepeatedColumn := @proposition_8_2_8_iv -- 27:44-44 Repeated columns force zero.
abbrev proposition_8_2_8_v := @Matrix.det_eq_zero_of_column_eq_zero
abbrev ZeroColumn := @proposition_8_2_8_v -- 27:45-45 A zero column annihilates the determinant.
theorem proposition_8_2_8_vi : Continuous (fun A : E n →L[ℝ] E n => A.det) :=
  ContinuousLinearMap.continuous_det
abbrev ContinuousDeterminant := @proposition_8_2_8_vi -- 27:46-46 Determinant is continuous for the operator norm.
theorem proposition_8_2_8_vii (a b c d : ℝ) :
    det !![a,b;c,d] = a*d-b*c ∧ det !![a] = a := ⟨det_fin_two_of _ _ _ _,det_fin_one_of _⟩
abbrev SmallDeterminants := proposition_8_2_8_vii -- 27:47-51 Explicit determinants of sizes two and one.

theorem p027_l52 (D : (Fin n → ℝ) [⋀^Fin n]→ₗ[ℝ] ℝ)
    (h : D (Pi.basisFun ℝ (Fin n)) = 1) (A : Mat n n) : D (fun j i => A i j) = A.det := by
  rw [D.eq_smul_basis_det (Pi.basisFun ℝ (Fin n)),h,one_smul,Pi.basisFun_det]
  change A.transpose.det = _
  exact det_transpose _
abbrev NormalizedAlternatingVolume := @p027_l52 -- 27:52-79 Normalization on the coordinate basis uniquely fixes the alternating multilinear function of the columns.

abbrev p028_l13 := @Matrix.eval_det_mvPolynomialX
abbrev DeterminantPolynomial := @p028_l13 -- 28:12-15 One polynomial on all the entries evaluates to the determinant.

theorem p028_l19 (A : E n →ₗ[ℝ] E n) (s : Set (E n)) :
    volume (A '' s) = ENNReal.ofReal |A.det| * volume s :=
  Measure.addHaar_image_linearMap _ _ _
abbrev VolumeMultiplier := @p028_l19 -- 28:19-34 Volume scales by the absolute determinant in all dimensions.

theorem p028_l22 (A : E n →ₗ[ℝ] E n) :
    volume (A '' parallelepiped (EuclideanSpace.basisFun (Fin n) ℝ)) = ENNReal.ofReal |A.det| := by
  rw [p028_l19,OrthonormalBasis.volume_parallelepiped,mul_one]
abbrev UnitBoxImageVolume := @p028_l22 -- 28:21-30 The standard orthonormal box has volume one before the linear map.

theorem p028_l32 (b : Basis (Fin n) ℝ (E n)) (A : E n ≃ₗ[ℝ] E n) :
    ((b.map A).orientation = b.orientation ↔ 0 < A.toLinearMap.det) ∧
    ((b.map A).orientation = -b.orientation ↔ A.toLinearMap.det < 0) :=
  ⟨b.orientation_comp_linearEquiv_eq_iff_det_pos A,
    b.orientation_comp_linearEquiv_eq_neg_iff_det_neg A⟩
abbrev DeterminantAndOrientation := @p028_l32 -- 28:31-34 The sign distinguishes preserving a basis orientation from reversing it.

theorem p028_l43 : det (!![1,1;-1,1] : Mat 2 2) = 2 ∧
    ‖plane 1 (-1)‖ = Real.sqrt 2 ∧ ‖plane 1 1‖ = Real.sqrt 2 ∧ ⟪plane 1 (-1),plane 1 1⟫ = 0 ∧
    volume ((!![1,1;-1,1] : Mat 2 2).toEuclideanLin ''
      parallelepiped (EuclideanSpace.basisFun (Fin 2) ℝ)) = 2 := by
  rw [p028_l22, Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  norm_num [det_fin_two,p020_l27,p020_l18,Fin.sum_univ_two,plane]
abbrev RotatedSquare := p028_l43 -- 28:43-49 Perpendicular image edges of length square root two give area two.

theorem proposition_8_2_9 (A B : Mat n n) : (A*B).det = A.det*B.det ∧
    (IsUnit A ↔ A.det ≠ 0) ∧ (IsUnit A → (A⁻¹).det = 1/A.det) := by
  refine ⟨det_mul _ _,A.isUnit_iff_isUnit_det.trans isUnit_iff_ne_zero,fun h => ?_⟩
  have k := A.isUnit_iff_isUnit_det.mp h
  exact (eq_div_iff k.ne_zero).mpr (A.det_nonsing_inv_mul_det k)
abbrev DeterminantProductAndInverse := @proposition_8_2_9 -- 28:50-29:96 Multiplicativity, the unit criterion and the reciprocal law.
abbrev p029_l53 := @Matrix.det_transpose
abbrev TransposeInvariant := @p029_l53 -- 29:50-53 Transposition preserves determinant.

theorem proposition_8_2_10 (A B : Mat n n) (h : IsUnit B) : A.det = (B⁻¹*A*B).det := by
  rw [det_mul,det_mul,mul_comm _ A.det,mul_assoc,B.det_nonsing_inv_mul_det (B.isUnit_iff_isUnit_det.mp h),mul_one]
abbrev SimilarityInvariant := @proposition_8_2_10 -- 29:97-30:6 Conjugation leaves the determinant unchanged.

theorem p030_l15 {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b c : Basis (Fin n) ℝ V) (T : V →ₗ[ℝ] V) :
    b.toMatrix c * c.toMatrix b = 1 ∧ c.toMatrix b * b.toMatrix c = 1 ∧
    c.toMatrix b * LinearMap.toMatrix b b T * b.toMatrix c = LinearMap.toMatrix c c T :=
  ⟨b.toMatrix_mul_toMatrix_flip c,c.toMatrix_mul_toMatrix_flip b,
    basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix c b c b T⟩
abbrev BasisTransitionDiagram := @p030_l15 -- 30:7-33 Conjugation by the inverse coordinate changes represents the same endomorphism.

abbrev p030_l32 := @LinearMap.det_toMatrix
abbrev IntrinsicDeterminant := @p030_l32 -- 30:7-36 Matrix determinants in a common input-output basis give the intrinsic determinant.

def rowScale (i : Fin n) (c : ℝ) : Mat n n := diagonal fun j => if j = i then c else 1
def rowSwap (i j : Fin n) : Mat n n := (1 : Mat n n).submatrix (swap i j) id

theorem p030_l37 (i : Fin n) (a : ℝ) (M : Mat n m) (k : Fin n) (b : Fin m) :
    (rowScale i a * M) k b = (if k = i then a else 1) * M k b := by simp [rowScale]
abbrev ScaleOneRow := @p030_l37 -- 30:37-47 Left diagonal multiplication scales the chosen row.

theorem p030_l55_corrected (j k : Fin n) (a : ℝ) (M : Mat n m) (b : Fin m) :
    (transvection k j a * M) k b = M k b + a*M j b := by simp
abbrev ShearTargetRow := @p030_l55_corrected -- 30:48-56 Adding a multiple of axis k to axis j changes row k by row j.

theorem p030_l55_counterexample :
    (transvection (1:Fin 2) 0 (1:ℝ) * (1 : Mat 2 2)) 0 1 ≠
    (1 : Mat 2 2) 0 1 + (1 : Mat 2 2) 1 1 := by norm_num [transvection,Matrix.one_apply]
abbrev ReversedRowIndices := p030_l55_counterexample -- 30:55-56 The identity exposes the reversed source and destination in the row description.

theorem p031_l03 (j k : Fin n) (M : Mat n m) (a : Fin n) (b : Fin m) :
    (rowSwap j k * M) a b = M (swap j k a) b := by
  simp [rowSwap,Matrix.mul_apply,Matrix.one_apply]
abbrev SwapRows := @p031_l03 -- 31:3-14 A transposition matrix exchanges the corresponding rows.

theorem exercise_8_2_8 {j k : Fin n} (h : j ≠ k) (c : ℝ) :
    (rowScale j c).det = c ∧ (transvection k j c).det = 1 ∧ (rowSwap j k).det = -1 := by
  refine ⟨by simp [rowScale,det_diagonal],det_transvection_of_ne _ _ h.symm c,?_⟩
  simp [rowSwap,det_permute,Perm.sign_swap h]
abbrev ElementaryDeterminants := @exercise_8_2_8 -- 32:30-30 Scaling, shearing and swapping contribute c, one and minus one respectively.

def Elementary (M : Mat n n) : Prop :=
  (∃ j c, c ≠ 0 ∧ M = rowScale j c) ∨
  (∃ j k a, j ≠ k ∧ M = transvection j k a) ∨ ∃ j k, j ≠ k ∧ M = rowSwap j k

def Factored (M : Mat n n) := ∃ l : List (Mat n n), (∀ A ∈ l, Elementary A) ∧ l.prod = M
theorem Factored.mul {A B : Mat n n} (ha : Factored A) (hb : Factored B) : Factored (A*B) := by
  obtain ⟨l,hl,rfl⟩ := ha
  obtain ⟨r,hr,rfl⟩ := hb
  exact ⟨l++r,fun _ h => (List.mem_append.mp h).elim (hl _) (hr _),List.prod_append⟩
theorem elementaryFactored {A : Mat n n} (h : Elementary A) : Factored A :=
  ⟨[A],by simpa,by simp⟩

theorem exercise_8_2_9 (A : Mat n n) (h : IsUnit A) : Factored A := by
  apply diagonal_transvection_induction_of_det_ne_zero Factored A (A.isUnit_iff_isUnit_det.mp h).ne_zero
  · intro d hd
    have hn : ∀ i, d i ≠ 0 := by simpa [det_diagonal,Finset.prod_ne_zero_iff] using hd
    suffices ∀ s : Finset (Fin n), Factored (diagonal fun i => if i ∈ s then d i else 1) by
      simpa using this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨[],by simp,by simp [diagonal_one]⟩
    | @insert i s hi ih =>
      have f := (elementaryFactored (A := rowScale i (d i)) (.inl ⟨i,d i,hn i,rfl⟩)).mul ih
      convert f using 1
      ext j k
      rw [p030_l37]
      by_cases e : j = i <;> by_cases f : j = k <;> simp_all only [diagonal_apply, Finset.mem_insert, if_true, if_false, mul_one, one_mul, mul_zero, or_false, false_or, not_false_eq_true] <;> subst_vars <;> simp_all
  · intro t
    exact elementaryFactored (.inr (.inl ⟨t.i,t.j,t.c,t.hij,rfl⟩))
  · exact fun _ _ _ _ h₁ h₂ => h₁.mul h₂
abbrev ElementaryFactorization := @exercise_8_2_9 -- 32:31-32 Split each invertible diagonal into single scales and use transvection induction.

theorem proposition_8_2_11 (A : Mat n n) (h : IsUnit A) :
    ∃ l : List (Mat n n), (∀ M ∈ l, Elementary M) ∧ l.prod = A ∧
      A.det = (l.map Matrix.det).prod := by
  obtain ⟨l,hl,rfl⟩ := exercise_8_2_9 A h
  exact ⟨l,hl,rfl,by induction l <;> simp_all [det_mul]⟩
abbrev DeterminantByElimination := @proposition_8_2_11 -- 31:15-27 The product decomposition also computes determinant.

abbrev exercise_8_2_2 := @Matrix.det_mul_comm
abbrev ReverseTwoFactors := @exercise_8_2_2 -- 31:31-31 Either order of two square factors gives the same determinant.
theorem exercise_8_2_10_a (A : Mat n n) (h : ∀ i j, i ≠ j → A i j = 0) :
    A.det = ∏ i, A i i := by
  have e : A = diagonal (fun i => A i i) := by
    ext i j; by_cases k : i = j <;> simp [diagonal_apply,k,h]
  exact (congrArg det e).trans det_diagonal
abbrev DiagonalProduct := @exercise_8_2_10_a -- 32:33-35 A diagonal matrix contributes the product of diagonal entries.
theorem exercise_8_2_10_b (A B : Mat n n) (h : IsUnit B) (d : Fin n → ℝ)
    (e : B⁻¹*A*B = diagonal d) : A.det = ∏ i, d i := by
  rw [proposition_8_2_10 A B h,e,det_diagonal]
abbrev DiagonalizableProduct := @exercise_8_2_10_b -- 32:36-37 Read determinant in a diagonalizing basis.
theorem exercise_8_2_14 (A : Mat n n) (h : ∀ i j, j < i → A i j = 0) :
    A.det = ∏ i, A i i := Matrix.det_of_upperTriangular (M := A) (fun i j e => h i j e)
abbrev TriangularProduct := @exercise_8_2_14 -- 33:25-26 The rule extends to upper triangular matrices.

end Lebl.BasicAnalysis2.Chapter08
