import Lebl.BasicAnalysis2.Chapter08.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Gauge

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter08
open Set Metric Function
open scoped RealInnerProductSpace ENNReal Topology NNReal
variable {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ}

def definition_8_2_1 {X : Type*} [AddCommGroup X] [Module ℝ X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x ∧ (p x = 0 ↔ x = 0)) ∧
  (∀ (a : ℝ) x, p (a • x) = |a| * p x) ∧ ∀ x y, p (x+y) ≤ p x + p y
abbrev RealNormLaws := @definition_8_2_1 -- 20:9-14 Positivity with separation, absolute homogeneity and subadditivity.

theorem normLaws : definition_8_2_1 (fun x : V => ‖x‖) :=
  ⟨fun x => ⟨norm_nonneg _,norm_eq_zero⟩,fun a x => norm_smul a x,norm_add_le⟩

theorem exercise_8_2_1 {X : Type*} [AddCommGroup X] [Module ℝ X] {p : X → ℝ}
    (h : definition_8_2_1 p) (x y z : X) :
    0 ≤ p (x-y) ∧ (p (x-y) = 0 ↔ x = y) ∧ p (x-y) = p (y-x) ∧
    p (x-z) ≤ p (x-y) + p (y-z) := by
  refine ⟨(h.1 _).1,(h.1 _).2.trans sub_eq_zero,?_,?_⟩
  · simpa using h.2.1 (-1) (y-x)
  · simpa using h.2.2 (x-y) (y-z)
abbrev DistanceFromNorm := @exercise_8_2_1 -- 31:30-30 The difference norm satisfies all metric laws.

theorem p020_l18 (x y : E n) : ⟪x,y⟫ = ∑ i, x i*y i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
abbrev DotCoordinates := @p020_l18 -- 20:17-23 Real inner product is the sum of coordinate products.

theorem p020_l24 (x y z : E n) (a : ℝ) :
    ⟪a • x + y,z⟫ = a * ⟪x,z⟫ + ⟪y,z⟫ ∧ ⟪z,x⟫ = ⟪x,z⟫ ∧
    ⟪z,a • x + y⟫ = a * ⟪z,x⟫ + ⟪z,y⟫ := by
  simp [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,real_inner_comm]
abbrev SymmetricBilinearProduct := @p020_l24 -- 20:24-26 Symmetry and both linearity identities.

theorem p020_l27 (x : E n) : ‖x‖ = Real.sqrt (∑ i, x i ^ 2) := by
  rw [← EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _)]
abbrev EuclideanLength := @p020_l27 -- 20:26-31 The square root of the sum of squares.

theorem theorem_8_2_2 (x y : E n) : |⟪x,y⟫| ≤ ‖x‖ * ‖y‖ ∧
    (|⟪x,y⟫| = ‖x‖ * ‖y‖ ↔ ∃ a : ℝ, x = a • y ∨ y = a • x) := by
  refine ⟨abs_real_inner_le_norm _ _,?_⟩
  change ‖⟪x,y⟫‖ = _ ↔ _
  have h : ‖⟪x,y⟫‖ = ‖x‖ * ‖y‖ ↔ x = 0 ∨ ∃ r : ℝ, y = r • x :=
    (norm_inner_eq_norm_tfae ℝ x y).out 0 2
  rw [h]
  constructor
  · rintro (rfl|⟨a,e⟩)
    · exact ⟨0,.inl (zero_smul _ _).symm⟩
    · exact ⟨a,.inr e⟩
  · rintro ⟨a,e|e⟩
    · by_cases h : a = 0
      · exact .inl (by simpa [h] using e)
      · exact .inr ⟨a⁻¹,by rw [e,inv_smul_smul₀ h]⟩
    · exact .inr ⟨a,e⟩
abbrev CauchySchwarzAndEquality := @theorem_8_2_2 -- 20:41-21:13 Equality includes zero vectors and exactly the dependent pairs.

theorem p021_l07 (x y : E n) (t : ℝ) :
    ‖x+t • y‖^2 = ‖x‖^2 + 2*t*⟪x,y⟫ + t^2*‖y‖^2 := by
  simp only [← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm y x]
  ring
abbrev SquaredLengthPolynomial := @p021_l07 -- 21:7-12 Squared length on a line is quadratic.

theorem p021_l14 (x y : E n) : ‖x+y‖ ≤ ‖x‖+‖y‖ ∧ dist x y = ‖x-y‖ :=
  ⟨norm_add_le _ _,dist_eq_norm _ _⟩
abbrev EuclideanMetric := @p021_l14 -- 21:14-19 Triangle inequality and compatibility with the metric.

def definition_8_2_3 (A : V →ₗ[ℝ] W) : ℝ≥0∞ := ⨆ x : V, ⨆ (_ : ‖x‖ = 1), ‖A x‖ₑ
abbrev ExtendedOperatorNorm := @definition_8_2_3 -- 21:20-28 Supremum on the unit sphere allowing infinity, with empty supremum zero.

theorem extended_le (A : V →ₗ[ℝ] W) (c : ℝ) (hc : 0 ≤ c) :
    ExtendedOperatorNorm A ≤ ENNReal.ofReal c ↔ ∀ x, ‖x‖ = 1 → ‖A x‖ ≤ c := by
  simp only [ExtendedOperatorNorm,definition_8_2_3,iSup_le_iff,← ofReal_norm_eq_enorm,
    ENNReal.ofReal_le_ofReal_iff hc]

theorem p021_l54 (A : V →L[ℝ] W) :
    ExtendedOperatorNorm A.toLinearMap = ENNReal.ofReal ‖A‖ := by
  have le := (extended_le A.toLinearMap _ (norm_nonneg A)).mpr
    (fun x hx => by simpa [hx] using A.le_opNorm x)
  refine le_antisymm le ?_
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top le
  have h := (extended_le A.toLinearMap _ (ENNReal.toReal_nonneg (a := ExtendedOperatorNorm A.toLinearMap))).mp
    (by rw [ENNReal.ofReal_toReal ht])
  simpa [ENNReal.ofReal_toReal ht] using ENNReal.ofReal_le_ofReal
    (ContinuousLinearMap.opNorm_le_of_unit_norm (f := A) ENNReal.toReal_nonneg h)
abbrev UnitSupremumBridge := @p021_l54 -- 21:54-56 For bounded operators the sphere supremum equals the least nonnegative Lipschitz bound.

theorem p021_l29 (a : ℝ) : ‖a • ContinuousLinearMap.id ℝ ℝ‖ = |a| := by
  simp [norm_smul,ContinuousLinearMap.norm_id]
abbrev ScalarOperatorNorm := p021_l29 -- 21:29-31 Absolute value is the scalar multiplication norm.

theorem p021_l32 (A : V →ₗ[ℝ] W) (x : V) (hx : x ≠ 0) :
    ‖‖x‖⁻¹ • x‖ = 1 ∧ ‖A (‖x‖⁻¹ • x)‖ = ‖A x‖/‖x‖ := by
  simp [norm_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx),div_eq_inv_mul]
abbrev NormalizeInput := @p021_l32 -- 21:32-44 Normalize any nonzero vector to realize its norm ratio on the sphere.

theorem p021_l45 (A : V →ₗ[ℝ] W) :
    ExtendedOperatorNorm A = ⨆ x : V, ⨆ (_ : x ≠ 0), ENNReal.ofReal (‖A x‖ / ‖x‖) := by
  unfold ExtendedOperatorNorm definition_8_2_3
  apply le_antisymm
  · refine iSup_le fun x => iSup_le fun hx => ?_
    have h : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx]; exact one_ne_zero)
    exact le_iSup_of_le x (le_iSup_of_le h (by simp [hx]))
  · refine iSup_le fun x => iSup_le fun hx => ?_
    obtain ⟨u,e⟩ := p021_l32 A x hx
    rw [← e,ofReal_norm_eq_enorm]
    exact le_iSup_of_le _ (le_iSup_of_le u le_rfl)
abbrev SupremumOfRatios := @p021_l45 -- 21:45-53 Every nonzero input gives the same ratio as a unit vector; both suprema can be infinite.

theorem p022_l03 (A : V →ₗ[ℝ] W) : ExtendedOperatorNorm A = 0 ↔ ∀ x, A x = 0 := by
  constructor
  · intro h x
    by_cases hx : x = 0
    · simp [hx]
    have k := (extended_le A 0 le_rfl).mp (by simp [h]) _ (p021_l32 A x hx).1
    rw [(p021_l32 A x hx).2,div_le_iff₀ (norm_pos_iff.mpr hx),zero_mul] at k
    exact norm_eq_zero.mp (le_antisymm k (norm_nonneg _))
  · intro h
    simp [ExtendedOperatorNorm,definition_8_2_3,h]
abbrev OperatorSeparation := @p022_l03 -- 22:3-4 Norm zero means the map vanishes everywhere.

theorem p022_l05_counterexample : ‖ContinuousLinearMap.id ℝ (E 0)‖ = 0 := by
  exact norm_eq_zero.mpr (Subsingleton.elim _ _)
abbrev EmptySphereIdentity := p022_l05_counterexample -- 22:4-14 On the zero space the identity is zero.
theorem p022_l05_corrected [Nontrivial V] : ‖ContinuousLinearMap.id ℝ V‖ = 1 :=
  ContinuousLinearMap.norm_id
abbrev NontrivialIdentityNorm := @p022_l05_corrected -- 22:4-14 A nontrivial domain gives identity norm one.

theorem p022_l44 (x : I) : IsGreatest {r | ∃ f : Curves, ‖f‖ = 1 ∧ |f x| = r} 1 := by
  refine ⟨⟨1,by simp,by simp⟩,?_⟩
  rintro _ ⟨f,h,rfl⟩
  simpa [h] using f.norm_coe_le_norm x
abbrev EvaluationNorm := p022_l44 -- 22:43-47 Point evaluation attains one at the constant one function.

theorem p022_l50 (A : V →ₗ[ℝ] W) : ExtendedOperatorNorm A < ⊤ ↔ Continuous A := by
  constructor
  · intro h
    let M := (ExtendedOperatorNorm A).toReal
    have b := (extended_le A M ENNReal.toReal_nonneg).mp (ENNReal.ofReal_toReal h.ne).ge
    have bound (x : V) : ‖A x‖ ≤ M*‖x‖ := by
      by_cases e : x = 0
      · simp [e]
      obtain ⟨u,d⟩ := p021_l32 A x e
      exact (div_le_iff₀ (norm_pos_iff.mpr e)).mp (d ▸ b _ u)
    exact (A.mkContinuous M bound).continuous
  · intro h
    rw [show ExtendedOperatorNorm A = _ from p021_l54 (⟨A,h⟩ : V →L[ℝ] W)]
    exact ENNReal.ofReal_lt_top
abbrev FiniteNormIffContinuous := @p022_l50 -- 22:48-51 Normalize nonzero inputs to convert a finite sphere bound into a global continuity bound.

theorem proposition_8_2_4 [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] W) :
    ExtendedOperatorNorm A < ⊤ ∧ LipschitzWith ‖A.toContinuousLinearMap‖₊ A ∧ UniformContinuous A := by
  have k := A.toContinuousLinearMap.lipschitz
  refine ⟨?_,k,k.uniformContinuous⟩
  rw [show ExtendedOperatorNorm A = _ from p021_l54 A.toContinuousLinearMap]
  exact ENNReal.ofReal_lt_top
abbrev FiniteSourceLipschitz := @proposition_8_2_4 -- 22:61-23:39 Finite dimensional source alone ensures boundedness and uniform continuity.

theorem proposition_8_2_5_i (A B : V →L[ℝ] W) (c : ℝ) :
    ‖A+B‖ ≤ ‖A‖+‖B‖ ∧ ‖c • A‖ = |c| * ‖A‖ := ⟨norm_add_le _ _,norm_smul _ _⟩
abbrev OperatorTriangleAndScaling := @proposition_8_2_5_i -- 23:40-45 Operator norm obeys the norm laws.
theorem proposition_8_2_5_ii (B : W →L[ℝ] Z) (A : V →L[ℝ] W) :
    ‖B.comp A‖ ≤ ‖B‖ * ‖A‖ := B.opNorm_comp_le A
abbrev CompositionBound := @proposition_8_2_5_ii -- 23:46-47 Operator norm is submultiplicative.

section
variable [FiniteDimensional ℝ V]
local instance : CompleteSpace V := FiniteDimensional.complete ℝ V

theorem proposition_8_2_6_i (A : (V →L[ℝ] V)ˣ) (B : V →L[ℝ] V)
    (h : ‖(A : V →L[ℝ] V)-B‖ < 1/‖(↑A⁻¹ : V →L[ℝ] V)‖) :
    IsUnit B ∧ IsOpen {T : V →L[ℝ] V | IsUnit T} := by
  rw [norm_sub_rev,one_div] at h
  exact ⟨(A.ofNearby B h).isUnit,Units.isOpen⟩
abbrev InvertibleNeighborhood := @proposition_8_2_6_i -- 23:76-24:8 The inverse norm gives an explicit open radius of invertibility.

theorem proposition_8_2_6_ii : ContinuousOn (Ring.inverse : (V →L[ℝ] V) → _)
    {T | IsUnit T} := by
  rintro _ ⟨A,rfl⟩
  exact (NormedRing.inverse_continuousAt A).continuousWithinAt
abbrev ContinuousInversion := @proposition_8_2_6_ii -- 24:9-9 Inversion is continuous on the general linear group.
end

theorem p024_l10 {a b : ℝ} (ha : a ≠ 0) (h : |a-b| < 1/|a⁻¹|) :
    b ≠ 0 ∧ ContinuousAt (fun t : ℝ => 1/t) a := by
  refine ⟨fun e => ?_,continuousAt_const.div continuousAt_id ha⟩
  simp [e] at h
abbrev ScalarPerturbation := @p024_l10 -- 24:10-16 The scalar special case excludes zero and gives reciprocal continuity.

theorem p024_l47 {R : Type*} [NormedRing R] (A B : Rˣ) :
    (↑B⁻¹ : R)-↑A⁻¹ = ↑A⁻¹ * ((A:R)-B) * ↑B⁻¹ := by
  simp [mul_sub,sub_mul,mul_assoc]
abbrev ResolventIdentity := @p024_l47 -- 24:47-51 The difference of two inverses factors through the original difference.

theorem exercise_8_2_3_a : definition_8_2_1 (fun x : Fin n → ℝ => ‖x‖) := normLaws
abbrev SupremumNorm := @exercise_8_2_3_a -- 31:32-39 The finite function space uses the maximum norm.
theorem exercise_8_2_3_b (x : Fin n → ℝ) :
    x ∈ ball (0 : Fin n → ℝ) 1 ↔ ∀ i, |x i| < 1 := by
  rw [mem_ball,dist_zero_right,pi_norm_lt_iff zero_lt_one]; simp
abbrev OpenCube := @exercise_8_2_3_b -- 31:40-40 The open unit cube excludes its faces.

abbrev Taxi (n : ℕ) := PiLp 1 (fun _ : Fin n => ℝ)
theorem exercise_8_2_4_a : definition_8_2_1 (fun x : Taxi n => ∑ i, |x i|) := by
  simpa [PiLp.norm_eq_of_L1] using (normLaws (V := Taxi n))
abbrev TaxicabNorm := @exercise_8_2_4_a -- 31:41-48 The sum of absolute coordinates defines a norm.
theorem exercise_8_2_4_b (x : Taxi n) :
    x ∈ ball (0 : Taxi n) 1 ↔ ∑ i, |x i| < 1 := by
  simp [mem_ball,PiLp.norm_eq_of_L1]
abbrev OpenCrossPolytope := @exercise_8_2_4_b -- 31:49-50 The diamond and octahedron are the two and three dimensional strict sublevels.

theorem p031_l50_counterexample : ¬∃ s : Set ℝ, s.Finite ∧ convexHull ℝ s = ball 0 1 := by
  rintro ⟨s,hs,h⟩
  have k : IsCompact (convexHull ℝ s) := hs.isCompact_convexHull (𝕜 := ℝ)
  rw [h,Real.ball_eq_Ioo] at k
  have e := k.isClosed.closure_eq
  rw [closure_Ioo (by norm_num)] at e
  have t : (1:ℝ) ∈ Icc (0-1:ℝ) (0+1) := by simp
  rw [e] at t
  norm_num at t
abbrev OpenBallNotFiniteHull := p031_l50_counterexample -- 31:49-50 Even the one-dimensional open ball is not a compact finite hull.

theorem p031_l50_corrected : convexHull ℝ {(-1 : ℝ),1} = closedBall (0:ℝ) 1 := by
  rw [convexHull_pair,segment_eq_Icc (by norm_num : (-1:ℝ) ≤ 1),Real.closedBall_eq_Icc]
  simp
abbrev ClosedIntervalHull := p031_l50_corrected -- 31:49-50 In one dimension the closed unit ball is exactly the hull of the two unit vectors.

end Lebl.BasicAnalysis2.Chapter08
