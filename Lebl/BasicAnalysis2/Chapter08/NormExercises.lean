import Lebl.BasicAnalysis2.Chapter08.Matrices
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter08
open Set Metric Module MeasureTheory Filter Polynomial
open scoped Topology NNReal ENNReal RealInnerProductSpace
variable {n : ℕ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem sharp (A : Mat 2 2) (c : ℝ) (hc : 0 ≤ c)
    (bound : ∀ x : E 2, ‖op A x‖^2 ≤ c^2 * ‖x‖^2)
    (v : E 2) (hv : 0 < ‖v‖) (eq : ‖op A v‖^2 = c^2 * ‖v‖^2) : ‖op A‖ = c := by
  apply le_antisymm
  · apply (op A).opNorm_le_bound hc
    intro x
    exact le_of_sq_le_sq (by rw [mul_pow]; exact bound x) (by positivity)
  · apply le_of_mul_le_mul_right _ hv
    refine le_trans ?_ ((op A).le_opNorm v)
    exact le_of_sq_le_sq (by rw [mul_pow,eq]) (norm_nonneg _)

private theorem normPlane (v : E 2) : ‖v‖^2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]

theorem p022_l15 : ‖op !![1,1;2,0]‖ = Real.sqrt (3+Real.sqrt 5) := by
  let r := Real.sqrt 5
  have er : r^2 = 5 := Real.sq_sqrt (by norm_num)
  have hr : 0 < r := by unfold r; positivity
  have e : Real.sqrt (3+Real.sqrt 5)^2 = 3+r := Real.sq_sqrt (by positivity)
  refine sharp _ _ (by positivity) ?bound (plane (2+r) 1) ?pos ?attain
  case pos => exact norm_pos_iff.mpr (fun h => by simpa [plane] using congrArg (fun v : E 2 => v 1) h)
  case attain =>
    simp [normPlane,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,e,plane]
    linear_combination -(r+2)*er
  case bound =>
    intro x
    simp [normPlane,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,e]
    have t : (2+r)*((3+r)*(x 0^2+x 1^2)-((x 0+x 1)^2+(2*x 0)^2)) =
        (x 0-(2+r)*x 1)^2 := by linear_combination x 0^2 * er
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (t.ge.trans' (sq_nonneg _)) (by positivity))
abbrev NonDiagonalOperatorNorm := p022_l15 -- 22:15-43 Complete a square and realize equality in the direction with first coordinate two plus root five.

theorem p022_l17 (x : E 2) (hx : ‖x‖ = 1) :
    ∃ t ∈ Icc (0:ℝ) 1, |x 0| = t ∧ |x 1| = Real.sqrt (1-t^2) := by
  have h := normPlane x
  rw [hx,one_pow] at h
  refine ⟨|x 0|,⟨abs_nonneg _,?_⟩,rfl,?_⟩
  · exact le_of_sq_le_sq (by rw [sq_abs]; nlinarith [sq_nonneg (x 1)]) zero_le_one
  · rw [sq_abs,show 1-x 0^2 = x 1^2 by linarith,Real.sqrt_sq_eq_abs]
abbrev UnitCircleMagnitudes := p022_l17 -- 22:17-21 Absolute coordinate values parametrize the four sign choices.

theorem p022_l71 (x : E n) (hx : ‖x‖ = 1) (i : Fin n) :
    ⟪x,axis i⟫ = x i ∧ |x i| ≤ 1 := by
  have h : ⟪x,axis i⟫ = x i := by simp [p020_l18,axis,EuclideanSpace.single_apply]
  exact ⟨h,by simpa [h,hx,show ‖axis i‖ = 1 by simp [axis]] using (theorem_8_2_2 x (axis i)).1⟩
abbrev UnitAxisCoefficients := @p022_l71 -- 22:65-72 Projection onto a unit axis reads a coordinate of magnitude at most one.

theorem exercise_8_2_5_a : ‖op !![1,0;0,2]‖ = 2 := by
  refine sharp _ _ (by norm_num) ?_ (plane 0 1) ?_ ?_
  · intro x; simp [normPlane,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail]; nlinarith [sq_nonneg (x 0)]
  · exact norm_pos_iff.mpr (fun h => by simpa [plane] using congrArg (fun v : E 2 => v 1) h)
  · norm_num [normPlane,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,plane]
abbrev VerticalDilationNorm := exercise_8_2_5_a -- 32:3-8 Vertical doubling has norm two.
theorem exercise_8_2_5_b : ‖op !![0,1;-1,0]‖ = 1 := by
  refine sharp _ _ (by norm_num) ?_ (plane 0 1) ?_ ?_
  · intro x; simp [normPlane,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,add_comm]; linarith
  · exact norm_pos_iff.mpr (fun h => by simpa [plane] using congrArg (fun v : E 2 => v 1) h)
  · norm_num [normPlane,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,plane]
abbrev QuarterTurnNorm := exercise_8_2_5_b -- 32:9-12 A quarter turn has norm one.
theorem exercise_8_2_5_c : ‖op !![1,1;0,1]‖ = (1+Real.sqrt 5)/2 := by
  let t := (1+Real.sqrt 5)/2
  have ht : 0 < t := by unfold t; positivity
  have e : t^2 = t+1 := by unfold t; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  change _ = t
  refine sharp _ _ ht.le ?_ (plane 1 t) ?_ ?_
  · intro x
    simp [normPlane,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,e]
    have k : t*((t+1)*(x 0^2+x 1^2)-((x 0+x 1)^2+x 1^2)) = (t*x 0-x 1)^2 := by
      linear_combination x 1^2 * e
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (k.ge.trans' (sq_nonneg _)) ht)
  · exact norm_pos_iff.mpr (fun h => by simpa [plane] using congrArg (fun v : E 2 => v 0) h)
  · simp [normPlane,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,plane,e]; nlinarith
abbrev GoldenShearNorm := exercise_8_2_5_c -- 32:13-16 The shear has golden-ratio norm.
theorem exercise_8_2_5_d : ‖op !![0,1;0,0]‖ = 1 := by
  refine sharp _ _ (by norm_num) ?_ (plane 0 1) ?_ ?_
  · intro x; simp [normPlane,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,sq_nonneg]
  · exact norm_pos_iff.mpr (fun h => by simpa [plane] using congrArg (fun v : E 2 => v 1) h)
  · norm_num [normPlane,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail,plane]
abbrev NilpotentShiftNorm := exercise_8_2_5_d -- 32:17-20 The coordinate shift attains one.

theorem exercise_8_2_6_a (a : E n) : ‖(ContinuousLinearMap.id ℝ ℝ).smulRight a‖ = ‖a‖ := by
  rw [ContinuousLinearMap.norm_smulRight_apply,ContinuousLinearMap.norm_id,one_mul]
abbrev ColumnOperatorNorm := @exercise_8_2_6_a -- 32:21-23 A one-column operator has norm the length of that column.
theorem exercise_8_2_6_b (b : E n) : ‖innerSL ℝ b‖ = ‖b‖ := innerSL_apply_norm _ _
abbrev RowOperatorNorm := @exercise_8_2_6_b -- 32:24-25 The functional given by a dot product has norm the row length.

theorem exercise_8_2_11_a : definition_8_2_1 (fun p : ℝ[X] => p.supNorm) := by
  refine ⟨fun p => ⟨p.supNorm_nonneg,p.supNorm_eq_zero_iff⟩,fun a p => ?_,fun p q => ?_⟩
  · apply le_antisymm
    · obtain ⟨i,e⟩ := (a • p).exists_eq_supNorm
      dsimp only
      rw [e,coeff_smul,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (p.le_supNorm _) (abs_nonneg _)
    · obtain ⟨i,e⟩ := p.exists_eq_supNorm
      simpa [coeff_smul,norm_smul,e] using (a • p).le_supNorm i
  · obtain ⟨i,e⟩ := (p+q).exists_eq_supNorm
    dsimp only
    rw [e,coeff_add]
    exact (norm_add_le _ _).trans (add_le_add (p.le_supNorm _) (q.le_supNorm _))
abbrev CoefficientMaximumNorm := exercise_8_2_11_a -- 32:38-45 The largest absolute coefficient satisfies the norm laws.

theorem exercise_8_2_11_b (C : ℝ) : ∃ p : ℝ[X], p.supNorm = 1 ∧ C < (derivative p).supNorm := by
  obtain ⟨k,hk⟩ := exists_nat_gt C
  refine ⟨X^(k+1),by simp [X_pow_eq_monomial],?_⟩
  apply lt_of_lt_of_le _ ((derivative (X^(k+1) : ℝ[X])).le_supNorm k)
  rw [coeff_derivative]
  simp [coeff_X_pow,abs_of_pos (show 0 < (k:ℝ)+1 by positivity)]
  linarith
abbrev UnboundedPolynomialDerivative := exercise_8_2_11_b -- 32:46-46 Powers have norm one and derivatives with arbitrarily large coefficients.

section
variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
private theorem equivalenceBounds (e : V ≃ₗ[ℝ] W) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x, m*‖x‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ M*‖x‖ := by
  let f := e.toContinuousLinearEquiv
  let a := ‖f.symm.toContinuousLinearMap‖ + 1
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a⁻¹,‖f.toContinuousLinearMap‖+1,by positivity,by positivity,fun x => ?_⟩
  change a⁻¹ * ‖x‖ ≤ ‖f x‖ ∧ ‖f x‖ ≤ _
  rw [inv_mul_le_iff₀ ha]
  constructor
  · have h := f.symm.toContinuousLinearMap.le_opNorm (f x)
    change ‖f.symm (f x)‖ ≤ _ at h
    rw [f.symm_apply_apply] at h
    unfold a; nlinarith [norm_nonneg (f x)]
  · exact (f.toContinuousLinearMap.le_opNorm x).trans (by gcongr; linarith)

theorem exercise_8_2_13_c (e : V ≃ₗ[ℝ] W) (s : Set V) :
    IsOpen s ↔ IsOpen (e '' s) := e.toContinuousLinearEquiv.toHomeomorph.isOpen_image.symm
abbrev EquivalentOpenSets := @exercise_8_2_13_c -- 33:11-24 The linear identification is a homeomorphism, hence preserves continuity and convergence.

theorem p034_l20 (e : V ≃ₗ[ℝ] W) (s : Set V) :
    IsCompact s ↔ IsCompact (e '' s) := e.toContinuousLinearEquiv.toHomeomorph.isCompact_image.symm
abbrev EquivalentCompactSets := @p034_l20 -- 34:18-20 Compactness is independent of the chosen finite-dimensional norm.

theorem p033_l24 (e : V ≃ₗ[ℝ] W) {X : Type*} [TopologicalSpace X]
    (f : X → V) (u : ℕ → V) (x : V) : (Continuous (e ∘ f) ↔ Continuous f) ∧
    (Tendsto (e ∘ u) atTop (𝓝 (e x)) ↔ Tendsto u atTop (𝓝 x)) := by
  let k := e.toContinuousLinearEquiv
  constructor
  · exact ⟨fun h => by simpa [Function.comp_def,k] using k.symm.continuous.comp h,
      fun h => k.continuous.comp h⟩
  · exact ⟨fun h => by simpa [Function.comp_def,k] using (k.symm.continuous.tendsto (e x)).comp h,
      fun h => (k.continuous.tendsto x).comp h⟩
abbrev TransportConvergence := @p033_l24 -- 33:24-24 The same identification preserves both continuity and all sequence limits.

def synth (b : Basis (Fin n) ℝ V) := (p016_l40 b).symm
theorem synth_eq (b : Basis (Fin n) ℝ V) (x : E n) :
    synth b x = ∑ i, x i • b i := by
  apply (p016_l40 b).injective
  rw [synth, LinearEquiv.apply_symm_apply, map_sum]
  simpa only [map_smul, p016_l40, Basis.equiv_apply, Equiv.refl_apply,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, axis] using (p012_l38 x).symm

theorem exercise_8_2_12_a (b : Basis (Fin n) ℝ V) :
    Continuous fun c : E n => ‖∑ i, c i • b i‖ := by fun_prop
abbrev ContinuousSynthesisLength := @exercise_8_2_12_a -- 32:47-53 Length after basis synthesis is continuous.
theorem exercise_8_2_13_a (b : Basis (Fin n) ℝ V) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ c : E n,
      m*‖c‖ ≤ ‖∑ i, c i • b i‖ ∧ ‖∑ i, c i • b i‖ ≤ M*‖c‖ := by
  simpa only [synth_eq] using equivalenceBounds (synth b)
abbrev CoordinateComparison := @exercise_8_2_13_a -- 33:3-7 Basis synthesis has two positive global comparison constants.

theorem exercise_8_2_13_b (e : V ≃ₗ[ℝ] W) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x, m*‖x‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ M*‖x‖ := by
  let b := finBasis ℝ V
  obtain ⟨a,A,ha,hA,l⟩ := exercise_8_2_13_a b
  obtain ⟨d,D,hd,hD,r⟩ := exercise_8_2_13_a (b.map e)
  refine ⟨d/A,D/a,by positivity,by positivity,fun x => ?_⟩
  obtain ⟨c,rfl⟩ := (synth b).surjective x
  rw [synth_eq,map_sum]
  simp only [map_smul]
  have k := r c
  simp only [Basis.map_apply] at k
  constructor
  · refine le_trans ?_ k.1
    rw [div_mul_eq_mul_div,div_le_iff₀ hA]
    nlinarith [mul_le_mul_of_nonneg_left (l c).2 hd.le]
  · refine k.2.trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_left (l c).1 hD.le]
abbrev CompareTwoNorms := @exercise_8_2_13_b -- 33:8-10 Compare the two synthesis bounds on the same coordinates in transported bases.

theorem exercise_8_2_12_b (b : Basis (Fin n) ℝ V) :
    ∃ m M : ℝ, 0 < m ∧ ∀ c : E n, ‖c‖ = 1 → ‖∑ i, c i • b i‖ ∈ Icc m M := by
  obtain ⟨m,M,hm,_,h⟩ := exercise_8_2_13_a b
  exact ⟨m,M,hm,fun c e => by simpa [e,mem_Icc] using h c⟩
abbrev SynthesisOnSphere := @exercise_8_2_12_b -- 32:54-55 Length on the unit sphere is bounded above and bounded away from zero.
theorem exercise_8_2_12_c (b : Basis (Fin n) ℝ V) :
    ∃ B : ℝ, ∀ c : E n, ‖∑ i, c i • b i‖ = 1 → ∀ j, |c j| ≤ B := by
  obtain ⟨m,M,hm,_,h⟩ := exercise_8_2_13_a b
  refine ⟨1/m,fun c e j => le_trans (PiLp.norm_apply_le c j) ((le_div_iff₀ hm).mpr ?_)⟩
  rw [mul_comm]; exact (h c).1.trans e.le
abbrev UnitVectorCoefficients := @exercise_8_2_12_c -- 32:56-56 Every coefficient of a synthesized unit vector is uniformly bounded.
theorem exercise_8_2_12_d {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : Basis (Fin n) ℝ V) (A : V →ₗ[ℝ] Y) : ExtendedOperatorNorm A < ⊤ := by
  obtain ⟨B,hB⟩ := exercise_8_2_12_c b
  let M := ∑ i, |B| * ‖A (b i)‖
  apply lt_of_le_of_lt _ (ENNReal.ofReal_lt_top (r := M))
  apply (extended_le A M (by unfold M; positivity)).mpr
  intro x hx
  obtain ⟨c,rfl⟩ := (synth b).surjective x
  rw [synth_eq] at hx ⊢
  rw [map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((hB c hx i).trans (le_abs_self B)) (norm_nonneg _)
abbrev FiniteBoundFromCoordinates := @exercise_8_2_12_d -- 32:57-57 Bound the operator by summing the basis image lengths times the coefficient bound.
end

theorem exercise_8_2_15 (A : Mat n n) : |A.det| ≤ ‖op A‖^n := by
  have sub : A.toEuclideanLin '' ball 0 1 ⊆ closedBall 0 ‖op A‖ := by
    rintro _ ⟨x,hx,rfl⟩
    rw [mem_ball,dist_zero_right] at hx
    rw [mem_closedBall,dist_zero_right]
    exact ((op A).le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg _) hx.le)
  have h := measure_mono (μ := volume) sub
  rw [p028_l19,Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin,
    Measure.addHaar_closedBall volume _ (norm_nonneg _),p012_l54] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((ENNReal.mul_le_mul_iff_left (measure_ball_pos volume (0 : E n) zero_lt_one).ne'
      (measure_ball_lt_top.ne)).mp h)
abbrev DeterminantBound := @exercise_8_2_15 -- 33:27-41 Compare volumes of the image unit ball and the ball of radius operator norm.

theorem p033_l34 (A : Mat n n) (h : ‖op A‖ = 1) :
    (∀ i, ‖op A (axis i)‖ ≤ 1) ∧ |A.det| ≤ 1 := by
  exact ⟨fun i => by simpa [h,axis] using (op A).le_opNorm (axis i),
    by simpa [h] using exercise_8_2_15 A⟩
abbrev NormalizedColumnBounds := @p033_l34 -- 33:34-41 The normalized case bounds all column lengths and the determinant magnitude by one.

theorem p033_l47 : ∃ A B : Mat 2 2, A*B = 1 ∧ B*A = 1 ∧ 1 < ‖op A‖*‖op B‖ := by
  let B : Mat 2 2 := !![1,0;0,1/2]
  refine ⟨!![1,0;0,2],B,?_,?_,?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [B,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [B,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  · have e : op B (axis 0) = axis 0 := by
      ext i; fin_cases i <;> simp [B,p025_l44,Fin.sum_univ_two,axis,EuclideanSpace.single_apply]
    have h := (op B).le_opNorm (axis 0)
    rw [e,show ‖axis (0:Fin 2)‖ = 1 by simp [axis],mul_one] at h
    rw [exercise_8_2_5_a]; linarith
abbrev InverseNormProductCanExceedOne := p033_l47 -- 33:47-47 An anisotropic dilation and its inverse have norm product greater than one.

theorem p033_l48 (x : E n) (h : ‖x‖ = 1) :
    ∃ (u : Finset (E n)) (b : OrthonormalBasis u ℝ (E n)), x ∈ Set.range b := by
  have h₁ : Orthonormal ℝ ((↑) : ({x} : Set (E n)) → E n) := by
    rw [orthonormal_subsingleton_iff]
    rintro ⟨y,hy⟩
    change y = x at hy
    simpa [hy] using h
  obtain ⟨u,b,sub,e⟩ := h₁.exists_orthonormalBasis_extension
  exact ⟨u,b,⟨⟨x,sub (Set.mem_singleton x)⟩,by rw [e]⟩⟩
abbrev CompleteUnitDirection := @p033_l48 -- 33:47-49 Extend the selected unit vector to an orthonormal basis, making every other direction perpendicular to it.

private theorem leftCancelUnit (A : (E n →L[ℝ] E n)ˣ) (x : E n) :
    (↑A⁻¹ : E n →L[ℝ] E n) (A.val x) = x := by
  change ((↑A⁻¹ : E n →L[ℝ] E n) * A.val) x = x
  rw [Units.inv_mul]; rfl

private theorem singularPerturbation [NeZero n] (A : (E n →L[ℝ] E n)ˣ) :
    ∃ (D : E n →L[ℝ] E n) (u : E n), ‖u‖ = 1 ∧ D u = A.val u ∧
      ‖D‖ = 1/‖(↑A⁻¹ : E n →L[ℝ] E n)‖ := by
  let B := (↑A⁻¹ : E n →L[ℝ] E n)
  have hb : 0 < ‖B‖ := norm_pos_iff.mpr (Units.ne_zero _)
  obtain ⟨y,hy,hymax⟩ := (isCompact_sphere (0:E n) 1).exists_isMaxOn
    (NormedSpace.sphere_nonempty.mpr zero_le_one) B.continuous.norm.continuousOn
  rw [mem_sphere,dist_zero_right] at hy
  have byeq : ‖B y‖ = ‖B‖ := le_antisymm (by simpa [hy] using B.le_opNorm y)
    (ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _) fun z hz =>
      hymax (by simpa [mem_sphere] using hz))
  let u := ‖B‖⁻¹ • B y
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,byeq,inv_mul_cancel₀ hb.ne']
  have au : ‖A.val u‖ = 1/‖B‖ := by
    have e : A.val (B y) = y := by simpa [B] using leftCancelUnit A⁻¹ y
    simp [u,e,norm_smul,hy,one_div]
  let D := (innerSL ℝ u).smulRight (A.val u)
  have du : D u = A.val u := by simp [D,real_inner_self_eq_norm_sq,hu]
  refine ⟨D,u,hu,du,?_⟩
  change ‖D‖ = 1/‖B‖
  rw [← au]
  apply le_antisymm
  · apply D.opNorm_le_bound (norm_nonneg _)
    intro z
    change ‖⟪u,z⟫ • A.val u‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa [hu] using (theorem_8_2_2 u z).1) (norm_nonneg _)
  · simpa [du,hu] using D.le_opNorm u

theorem exercise_8_2_16_a [NeZero n] (A : (E n →L[ℝ] E n)ˣ) :
    ∃ B : E n →L[ℝ] E n, ‖A.val-B‖ = 1/‖(↑A⁻¹ : E n →L[ℝ] E n)‖ ∧ ¬ IsUnit B := by
  obtain ⟨D,u,hu,e,b⟩ := singularPerturbation A
  refine ⟨A.val-D,by rwa [sub_sub_cancel],?_⟩
  rintro ⟨B,hB⟩
  have k := leftCancelUnit B u
  rw [hB,ContinuousLinearMap.sub_apply,e,sub_self,map_zero] at k
  simp [← k] at hu
abbrev ExactDistanceToSingular := @exercise_8_2_16_a -- 33:42-49 A rank-one perturbation in a least-stretched direction reaches a singular operator exactly at the boundary.

theorem exercise_8_2_16_b [NeZero n] (A : (E n →L[ℝ] E n)ˣ) (C : ℝ) :
    ∃ B : (E n →L[ℝ] E n)ˣ, ‖A.val-B.val‖ < 1/‖(↑A⁻¹ : E n →L[ℝ] E n)‖ ∧
      C < ‖(↑B⁻¹ : E n →L[ℝ] E n)‖ := by
  obtain ⟨D,u,hu,e,b⟩ := singularPerturbation A
  have hd : 0 < ‖D‖ := by rw [b]; exact one_div_pos.mpr (norm_pos_iff.mpr (Units.ne_zero _))
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, C*(t*‖A.val u‖) < 1 ∧ t < 1 := by
    have k : Continuous (fun t : ℝ => C*(t*‖A.val u‖)) := by fun_prop
    exact ((k.tendsto 0).eventually (gt_mem_nhds (by simp : C*(0*‖A.val u‖) < 1))).filter_mono
      nhdsWithin_le_nhds |>.and (eventually_lt_nhds zero_lt_one |>.filter_mono nhdsWithin_le_nhds)
  obtain ⟨t,ht,hk,ht'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and small).exists
  change 0 < t at ht
  let T := A.val-(1-t) • D
  have close : ‖A.val-T‖ < 1/‖(↑A⁻¹ : E n →L[ℝ] E n)‖ := by
    rw [← b,show A.val-T = (1-t) • D from sub_sub_cancel _ _,norm_smul,Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr ht')]
    nlinarith
  obtain ⟨B,hB⟩ := (proposition_8_2_6_i A T close).1
  refine ⟨B,by rwa [hB],?_⟩
  have k := (↑B⁻¹ : E n →L[ℝ] E n).le_opNorm (B.val u)
  have eu : B.val u = t • A.val u := by
    rw [hB]; simp [T,e,sub_smul]
  rw [leftCancelUnit,hu,eu,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at k
  exact lt_of_not_ge fun he => hk.not_ge (k.trans (mul_le_mul_of_nonneg_right he (by positivity)))
abbrev UnboundedInverseNearBoundary := @exercise_8_2_16_b -- 33:50-53 Approach the sharp boundary radially; the inverse must undo an arbitrarily small image of a unit vector.

abbrev CE (n : ℕ) := EuclideanSpace ℂ (Fin n)
abbrev Operator (n : ℕ) := CE n →L[ℂ] CE n
abbrev p033_l54 := @Module.End.hasEigenvalue_iff_mem_spectrum
abbrev EigenvaluesAsSpectrum := @p033_l54 -- 33:54-58 Work over the complex numbers even for a real array.
theorem p033_l56 (A : Mat n n) (a b : E n) (i : Fin n) :
    ∑ j, (A i j : ℂ) * ((a j:ℂ) + Complex.I * b j) =
    (op A a i : ℂ) + Complex.I * op A b i := by
  simp only [p025_l44,Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring
abbrev RealMatrixComplexAction := @p033_l56 -- 33:55-57 Apply the real array separately to real and imaginary coordinate vectors.

abbrev p033_l59 (A : Operator n) := spectralRadius ℂ A
abbrev SpectralRadius := @p033_l59 -- 33:59-61 Supremum of complex eigenvalue moduli.
theorem p033_l62 [NeZero n] (A : Operator n) : (spectrum ℂ A).Nonempty :=
  spectrum.nonempty A
abbrev ComplexSpectrumNonempty := @p033_l62 -- 33:62-65 In positive finite dimension a complex eigenvalue exists.

theorem p033_l63 (A : Operator n) :
    (spectrum ℂ A).Finite ∧ (spectrum ℂ A).ncard ≤ n := by
  classical
  rw [ContinuousLinearMap.spectrum_eq]
  let F : Module.End ℂ (CE n) := A.toLinearMap
  let s := spectrum ℂ F
  have h : s.Finite := F.finite_spectrum
  letI := h.fintype
  have e (z : s) := (Module.End.hasEigenvalue_iff_mem_spectrum.mpr z.property).exists_hasEigenvector
  choose v hv using e
  refine ⟨h,?_⟩
  change s.ncard ≤ n
  rw [← Set.fintypeCard_eq_ncard]
  simpa [CE] using (F.eigenvectors_linearIndependent s v hv).fintype_card_le_finrank
abbrev CountDistinctEigenvalues := @p033_l63 -- 33:62-65 Independent eigenvectors for distinct roots bound their number by the dimension.

theorem exercise_8_2_17 (A : Operator n) (S : (Operator n)ˣ) :
    spectrum ℂ ((↑S⁻¹ : Operator n) * A * (S : Operator n)) = spectrum ℂ A ∧
    SpectralRadius ((↑S⁻¹ : Operator n) * A * (S : Operator n)) = SpectralRadius A := by
  refine ⟨spectrum.units_conjugate',?_⟩
  unfold SpectralRadius p033_l59 spectralRadius
  rw [spectrum.units_conjugate']
abbrev SpectrumUnderSimilarity := @exercise_8_2_17 -- 33:66-68 A basis change preserves every eigenvalue and hence the radius.

theorem p033_l68 {X : Type*} [AddCommGroup X] [Module ℝ X]
    (b c : Basis (Fin n) ℝ X) (T : X →ₗ[ℝ] X) :
    spectralRadius ℂ ((LinearMap.toMatrix c c T).map (algebraMap ℝ ℂ)) =
      spectralRadius ℂ ((LinearMap.toMatrix b b T).map (algebraMap ℝ ℂ)) := by
  let φ : Mat n n →+* Matrix (Fin n) (Fin n) ℂ := (algebraMap ℝ ℂ).mapMatrix
  obtain ⟨h₁,h₂,h₃⟩ := p030_l15 b c T
  let S : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
    ⟨φ (b.toMatrix c), φ (c.toMatrix b), by rw [← map_mul,h₁,map_one],
      by rw [← map_mul,h₂,map_one]⟩
  have e : φ (LinearMap.toMatrix c c T) = (↑S⁻¹ : Matrix (Fin n) (Fin n) ℂ) * φ (LinearMap.toMatrix b b T) * (S : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← h₃, map_mul, map_mul]
    rfl
  change spectralRadius ℂ (φ (LinearMap.toMatrix c c T)) =
    spectralRadius ℂ (φ (LinearMap.toMatrix b b T))
  unfold spectralRadius
  rw [e, spectrum.units_conjugate']
abbrev IntrinsicSpectralRadius := @p033_l68 -- 33:67-68 Complexifying the real transition matrices preserves the conjugacy and the radius.

theorem exercise_8_2_18_a [NeZero n] (A : Operator n) : SpectralRadius A ≤ ‖A‖₊ :=
  spectrum.spectralRadius_le_nnnorm A
abbrev RadiusBound := @exercise_8_2_18_a -- 34:3-4 Spectral radius does not exceed the complex Euclidean operator norm.
theorem p033_l64 [NeZero n] (A : Operator n) : 0 ≤ SpectralRadius A ∧ SpectralRadius A < ⊤ :=
  ⟨bot_le,lt_of_le_of_lt (exercise_8_2_18_a A) ENNReal.coe_lt_top⟩
abbrev FiniteSpectralRadius := @p033_l64 -- 33:62-65 The radius is finite and nonnegative.

theorem exercise_8_2_18_b [NeZero n] (A : Operator n) (k : ℕ) :
    SpectralRadius A ≤ (‖A^(k+1)‖₊ : ℝ≥0∞) ^ (1/((k:ℝ)+1)) := by
  simpa using spectrum.spectralRadius_le_pow_nnnorm_pow_one_div ℂ A k
abbrev RadiusByPositivePower := @exercise_8_2_18_b -- 34:5-5 Use the positive integer k plus one to avoid a zeroth root.
theorem exercise_8_2_18_c [NeZero n] (A : Operator n) (h : Tendsto (fun k : ℕ => A^k) atTop (𝓝 0)) :
    SpectralRadius A < 1 := by
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and
    (h.eventually (Metric.ball_mem_nhds _ zero_lt_one))).exists
  rw [dist_zero_right] at hk'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact (exercise_8_2_18_b A k).trans_lt
    (ENNReal.rpow_lt_one (by exact_mod_cast hk') (by positivity))
abbrev VanishingPowers := @exercise_8_2_18_c -- 34:6-7 One positive power with norm below one suffices.

theorem exercise_8_2_19_a [FiniteDimensional ℝ V] :
    IsCompact (closedBall (0 : V) 1) ∧ (∀ x ∈ closedBall (0 : V) 1, -x ∈ closedBall (0 : V) 1) ∧
    Convex ℝ (closedBall (0 : V) 1) := by
  letI := FiniteDimensional.proper ℝ V
  exact ⟨isCompact_closedBall _ _,fun x h => by simpa [mem_closedBall] using h,convex_closedBall _ _⟩
abbrev SymmetricCompactUnitBall := @exercise_8_2_19_a -- 34:8-10 The closed unit ball in any finite dimensional norm is compact, symmetric and convex.

theorem exercise_8_2_19_b {s : Set (E n)} (h : IsCompact s) (hc : Convex ℝ s)
    (hs : ∀ x ∈ s, -x ∈ s) (hz : 0 ∈ s) (ht : Submodule.span ℝ s = ⊤) :
    definition_8_2_1 (gauge s) ∧ s = {x | gauge s x ≤ 1} := by
  have hb := (balanced_iff_neg_mem hc).mpr (fun _ hx => hs _ hx)
  have ha : Absorbent ℝ s := by
    rw [absorbent_iff_eventually_nhdsNE_zero]
    intro x
    have hm : x ∈ Submodule.span ℝ s := by rw [ht]; trivial
    suffices ∀ᶠ t : ℝ in 𝓝 0, t • x ∈ s from this.filter_mono nhdsWithin_le_nhds
    induction hm using Submodule.span_induction with
    | mem y hy =>
      filter_upwards [Metric.ball_mem_nhds (0:ℝ) zero_lt_one] with t ht
      exact hb.smul_mem (by simpa [mem_ball] using (show dist t 0 ≤ 1 from le_of_lt ht)) hy
    | zero => simp [hz]
    | add u v _ _ hu hv =>
      have e : Tendsto (fun t : ℝ => 2*t) (𝓝 0) (𝓝 0) := by simpa using ((continuousAt_id (x := (0:ℝ))).const_mul 2).tendsto
      filter_upwards [e.eventually hu,e.eventually hv] with t tu tv
      convert hc tu tv (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num) using 1
      module
    | smul a u _ hu =>
      have e : Tendsto (fun t : ℝ => t*a) (𝓝 0) (𝓝 0) := by simpa using ((continuousAt_id (x := (0:ℝ))).mul_const a).tendsto
      simpa [mul_smul] using e.eventually hu
  refine ⟨⟨fun x => ⟨gauge_nonneg _,gauge_eq_zero ha (h.isVonNBounded ℝ)⟩,
    fun a x => gauge_smul hb a x,gauge_add_le hc ha⟩,Subset.antisymm self_subset_setOf_gauge_le_one ?_⟩
  exact fun _ hx => h.isClosed.closure_eq ▸ mem_closure_of_gauge_le_one hc hz ha hx
abbrev GaugeRecoversBody := @exercise_8_2_19_b -- 34:11-20 Span induction proves absorption; the gauge is a genuine norm with exactly the prescribed closed ball.

end Lebl.BasicAnalysis2.Chapter08
