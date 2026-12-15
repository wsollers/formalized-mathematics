import Zorich.MathematicalAnalysis1.Chapter08.Differential
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Asymptotics InnerProductGeometry
open scoped RealInnerProductSpace
variable {m n k : ℕ} {s : Set (Point m)} {x : Point m} {f g : Point m → Point n}
  {L M : Point m →L[ℝ] Point n} {u v : Point m → ℝ} {A B : Point m →L[ℝ] ℝ}

-- 458:57-459:15 Linear combinations of chosen relative differentials differentiate the corresponding combinations.
theorem theorem_8_3_1 (hf : HasFDerivWithinAt f L s x) (hg : HasFDerivWithinAt g M s x) (a b : ℝ) :
    HasFDerivWithinAt (a • f + b • g) (a • L + b • M) s x := (hf.const_smul a).add (hg.const_smul b)

-- 459:17-20 The printed subtraction of constants need not vanish.
theorem p459_l17_obstruction : (1:ℝ)*1+0*0-(1*0+0*0) ≠ 1*(1-1)+0*(0-0) := by norm_num

-- 459:17-54 Subtract both correct base values before distributing the increment.
theorem p459_l17_corrected (h : Point m) (a b : ℝ) : p452_l29 (a • f + b • g) x h =
    a • p452_l29 f x h + b • p452_l29 g x h := by simp [p452_l29,smul_sub]; abel

-- 459:58-62 Scalar product rule on an arbitrary domain.
theorem theorem_8_3_2_a (hu : HasFDerivWithinAt u A s x) (hv : HasFDerivWithinAt v B s x) :
    HasFDerivWithinAt (u*v) (v x • A + u x • B) s x := by rw [add_comm]; exact hu.mul hv

-- 459:63-76 Divide at a nonzero denominator, using the reciprocal derivative.
theorem theorem_8_3_2_b (hu : HasFDerivWithinAt u A s x) (hv : HasFDerivWithinAt v B s x) (h : v x ≠ 0) :
    HasFDerivWithinAt (u/v) ((1/(v x)^2) • (v x • A - u x • B)) s x := by
  rw [div_eq_mul_inv]
  convert! hu.mul ((hasDerivAt_inv h).comp_hasFDerivWithinAt x hv) using 1
  ext z; simp [Function.comp_def]; field_simp <;> ring

-- 460:40-58 Each Jacobian entry combines with the same weights.
theorem p460_l40 (hf : HasFDerivAt f L x) (hg : HasFDerivAt g M x) (a b : ℝ) (j : Fin n) (i : Fin m) :
    definition_8_2_3 (a • f + b • g) x j i = a * definition_8_2_3 f x j i + b * definition_8_2_3 g x j i := by
  have row {q : Point m → Point n} {D : Point m →L[ℝ] Point n} (h : HasFDerivAt q D x) :
      definition_8_2_3 q x j i = D (p447_l32 i) j :=
    (((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (q x) j).comp x h).hasLineDerivAt (p447_l32 i)).lineDeriv
  rw [row ((hf.const_smul a).add (hg.const_smul b)),row hf,row hg]; rfl

-- 460:59-104 Product and quotient rules evaluated on a coordinate direction.
theorem p460_l59 (hu : HasFDerivAt u A x) (hv : HasFDerivAt v B x) (i : Fin m) :
    definition_8_2_2 (u*v) x i = v x * definition_8_2_2 u x i + u x * definition_8_2_2 v x i ∧
    (v x ≠ 0 → definition_8_2_2 (u/v) x i = 1/(v x)^2 *
      (v x * definition_8_2_2 u x i - u x * definition_8_2_2 v x i)) := by
  unfold definition_8_2_2
  rw [(hu.hasLineDerivAt _).lineDeriv,(hv.hasLineDerivAt _).lineDeriv]
  refine ⟨by simpa [add_comm] using ((hu.mul hv).hasLineDerivAt (p447_l32 i)).lineDeriv, fun h => ?_⟩
  exact (((theorem_8_3_2_b (s := univ) hu.hasFDerivWithinAt hv.hasFDerivWithinAt h).hasFDerivAt
    univ_mem).hasLineDerivAt (p447_l32 i)).lineDeriv

-- 461:9-11 Differentiate one factor at a time, including zero factors.
theorem p461_l09 (q : Fin k → Point m → ℝ) (D : Fin k → Point m →L[ℝ] ℝ)
    (h : ∀ i, HasFDerivWithinAt (q i) (D i) s x) : HasFDerivWithinAt (fun z => ∏ i, q i z)
      (∑ i, (∏ j ∈ Finset.univ.erase i, q j x) • D i) s x :=
  HasFDerivWithinAt.finsetProd fun i _ => h i

-- 461:14-26 Composition takes mapped domains and composes the two tangent maps.
theorem theorem_8_3_3 {q : Point n → Point k} {D : Point n →L[ℝ] Point k} {t : Set (Point n)}
    (h : MapsTo f s t) (hf : HasFDerivWithinAt f L s x) (hq : HasFDerivWithinAt q D t (f x)) :
    HasFDerivWithinAt (q ∘ f) (D.comp L) s x := hq.comp x hf h

-- 461:31-462:27 A bounded linear image of a small remainder plus an outer error small relative to a bounded-order increment is small.
theorem p461_l31 {r t : Point m → Point n} {e : Point m → Point k} (D : Point n →L[ℝ] Point k)
    (hr : r =o[𝓝 0] id) (ht : t =O[𝓝 0] id) (he : e =o[𝓝 0] t) :
    (fun h => D (r h) + e h) =o[𝓝 0] id := by
  have hd : (fun h => D (r h)) =O[𝓝 0] r := IsBigO.of_bound ‖D‖ (Eventually.of_forall fun _ => D.le_opNorm _)
  exact (hd.trans_isLittleO hr).add (he.trans_isBigO ht)

-- 462:29-134 Matrix multiplication contracts the middle index over exactly the intermediate dimension.
theorem p462_l29 {q : Point n → Point k} {D : Point n →L[ℝ] Point k} (hf : HasFDerivAt f L x)
    (hq : HasFDerivAt q D (f x)) : definition_8_2_3 (q ∘ f) x = definition_8_2_3 q (f x) * definition_8_2_3 f x := by
  have row {a b : ℕ} {y : Point a} {u : Point a → Point b} {T : Point a →L[ℝ] Point b}
      (h : HasFDerivAt u T y) (j i) : definition_8_2_3 u y j i = T (p447_l32 i) j :=
    (((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (u y) j).comp y h).hasLineDerivAt (p447_l32 i)).lineDeriv
  ext j i
  rw [row (hq.comp x hf),Matrix.mul_apply]
  simpa [row hf,Matrix.mulVec,dotProduct] using congrFun
    ((proposition_8_2_3 (s := univ) univ_mem hq.hasFDerivWithinAt).2 (L (p447_l32 i))) j

-- 463:9-43 Single output: take the dot product of the outer row and the inner column.
theorem p463_l09 {q : Point n → ℝ} {D : Point n →L[ℝ] ℝ} (hf : HasFDerivAt f L x)
    (hq : HasFDerivAt q D (f x)) (i : Fin m) : definition_8_2_2 (q ∘ f) x i =
      ∑ j, definition_8_2_2 q (f x) j * definition_8_2_3 f x j i := by
  have e (j) : definition_8_2_3 f x j i = L (p447_l32 i) j :=
    (((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (f x) j).comp x hf).hasLineDerivAt (p447_l32 i)).lineDeriv
  simp_rw [e]
  exact ((hq.comp x hf).hasLineDerivAt (p447_l32 i)).lineDeriv.trans
    ((proposition_8_2_2 (s := univ) univ_mem hq.hasFDerivWithinAt).2 _)

-- 463:46-464:20 Stationary pressure sampled on a differentiable trajectory has rate dP(v), the sum of partials times velocity components.
theorem p463_l46 {c : ℝ → Point m} {v : Point m} {t : ℝ} (hc : HasDerivAt c v t) (hu : HasFDerivAt u A (c t)) :
    HasDerivAt (u ∘ c) (A v) t ∧ A v = ∑ i, definition_8_2_2 u (c t) i * v i :=
  ⟨hu.comp_hasDerivAt t hc,(proposition_8_2_2 (s := univ) univ_mem hu.hasFDerivWithinAt).2 _⟩

-- 464:37-46 Vector derivative uses a two-sided quotient without normalizing the vector.
theorem definition_8_3_1 (v : Point m) (a : ℝ) : HasLineDerivAt ℝ u a x v ↔
    Tendsto (fun t : ℝ => (u (x+t • v)-u x)/t) (𝓝[≠] 0) (𝓝 a) := by
  simp [hasLineDerivAt_iff_tendsto_slope_zero,div_eq_inv_mul]

-- 464:21-465:13 Every trajectory with the same initial position and velocity gives the straight-line derivative, specializing to partials on axes.
theorem p464_l21 {c : ℝ → Point m} {v : Point m} (hc : HasDerivAt c v 0) (hu : HasFDerivAt u A (c 0)) :
    HasLineDerivAt ℝ u (A v) (c 0) v ∧ HasDerivAt (u ∘ c) (A v) 0 ∧
    lineDeriv ℝ u (c 0) v = ∑ i, definition_8_2_2 u (c 0) i * v i :=
  ⟨hu.hasLineDerivAt _,(p463_l46 hc hu).1,(hu.hasLineDerivAt _).lineDeriv.trans (p463_l46 hc hu).2⟩

-- 465:14-21 At a differentiability point vector derivatives are linear in direction.
theorem p465_l14 (hu : HasFDerivAt u A x) (v w : Point m) (a b : ℝ) : HasLineDerivAt ℝ u
    (a * lineDeriv ℝ u x v + b * lineDeriv ℝ u x w) x (a • v + b • w) := by
  simpa [(hu.hasLineDerivAt v).lineDeriv,(hu.hasLineDerivAt w).lineDeriv] using hu.hasLineDerivAt (a • v + b • w)

-- 465:22-38 The gradient is the Riesz representative of the differential.
theorem definition_8_3_2 (hu : HasFDerivAt u A x) (v : Point m) : A v = ⟪gradient u x,v⟫ := by rw [inner_gradient_left,hu.fderiv]

-- 465:39-50 The Cartesian gradient has the partial derivatives as coordinates.
theorem p465_l39 (hu : HasFDerivAt u A x) (i : Fin m) : gradient u x i = definition_8_2_2 u x i := by
  rw [definition_8_2_2,(hu.hasLineDerivAt _).lineDeriv,definition_8_3_2 hu,real_inner_comm]
  exact (EuclideanSpace.basisFun_inner _ _ _ _).symm

-- 465:51-58 Unit direction derivative equals gradient length times the angle cosine.
theorem p465_l51 (hu : HasFDerivAt u A x) {e : Point m} (he : ‖e‖ = 1) :
    lineDeriv ℝ u x e = ‖gradient u x‖ * Real.cos (angle (gradient u x) e) := by
  rw [(hu.hasLineDerivAt _).lineDeriv,definition_8_3_2 hu,(p452_l11 _ _).2,he,mul_one]

-- 465:59-466:8 For nonzero gradient the unique maximizing unit vector is its normalization, the opposite minimizes, and normal directions give zero.
theorem p465_l59 (hu : HasFDerivAt u A x) (hg : gradient u x ≠ 0) {e : Point m} (he : ‖e‖ = 1) :
    |A e| ≤ ‖gradient u x‖ ∧ (A e = ‖gradient u x‖ ↔ e = ‖gradient u x‖⁻¹ • gradient u x) ∧
    (A e = -‖gradient u x‖ ↔ e = -(‖gradient u x‖⁻¹ • gradient u x)) ∧
    (A e = 0 ↔ p451_l28 (gradient u x) e) := by
  let y := gradient u x
  have h : 0 < ‖y‖ := norm_pos_iff.mpr hg
  have eq (w : Point m) (hw : ‖w‖ = 1) : A w = ‖y‖ ↔ w = ‖y‖⁻¹ • y := by
    rw [definition_8_3_2 hu]
    change ⟪y,w⟫ = ‖y‖ ↔ _
    constructor
    · intro hw'
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      have q := norm_sub_sq_real w (‖y‖⁻¹ • y)
      rw [hw,show ‖‖y‖⁻¹ • y‖ = 1 by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ h.ne'],real_inner_smul_right,real_inner_comm,hw',inv_mul_cancel₀ h.ne'] at q
      nlinarith
    · rintro rfl; rw [real_inner_smul_right,p452_l04]; field_simp
  refine ⟨by rw [definition_8_3_2 hu]; simpa [he] using abs_real_inner_le_norm (gradient u x) e,
    eq e he,?_,by rw [definition_8_3_2 hu]⟩
  simpa [neg_eq_iff_eq_neg] using eq (-e) (by simp [he])

-- 466:9-19 Contraction with the cosines of the angles to all coordinate axes.
theorem p466_l09 (hu : HasFDerivAt u A x) {e : Point m} (he : ‖e‖ = 1) :
    A e = ∑ i, definition_8_2_2 u x i * Real.cos (angle (p447_l32 i) e) := by
  rw [(proposition_8_2_2 (s := univ) univ_mem hu.hasFDerivWithinAt).2]
  apply Finset.sum_congr rfl; intro i _; congr 1
  have h : ⟪p447_l32 i,e⟫ = e i := EuclideanSpace.basisFun_inner _ _ _ _
  rw [← h,(p452_l11 _ _).2,he]; simp [p447_l32]

-- 466:28-35 Pointwise ideal pressure-force law, solved for acceleration at positive density.
theorem p466_l28 (ρ : ℝ) (h : 0 < ρ) (a : Point m) : ρ • a = -gradient u x ↔ a = ρ⁻¹ • (-gradient u x) := by
  constructor <;> intro e
  · rw [← e,inv_smul_smul₀ h.ne']
  · rw [e,smul_inv_smul₀ h.ne']

-- 466:39-467:14 Local inverse continuous at the image has derivative the inverse linear equivalence; only the right inverse germ is needed there.
theorem theorem_8_3_4 {q : Point n → Point m} (T : Point m ≃L[ℝ] Point n) (hq : ContinuousAt q (f x))
    (left : q (f x) = x) (right : ∀ᶠ y in 𝓝 (f x), f (q y) = y) (hf : HasFDerivAt f (T : _ →L[ℝ] _) x) :
    HasFDerivAt q (T.symm : _ →L[ℝ] _) (f x) :=
  HasFDerivAt.of_local_left_inverse hq (by simpa only [left] using hf) right

-- 467:15-468:22 The reverse increment is bounded order and the inverse linearized image controls half the input length locally.
theorem p467_l15 {q : Point n → Point m} (T : Point m ≃L[ℝ] Point n) (hq : ContinuousAt q (f x))
    (left : q (f x) = x) (right : ∀ᶠ y in 𝓝 (f x), f (q y) = y) (hf : HasFDerivAt f (T : _ →L[ℝ] _) x) :
    ((fun y => q y - x) =O[𝓝 (f x)] (fun y => y - f x)) ∧
    ∀ᶠ h in 𝓝 (0 : Point m), ‖h‖/2 ≤ ‖T.symm (f (x+h)-f x)‖ := by
  refine ⟨by simpa [left] using (theorem_8_3_4 T hq left right hf).isBigO_sub,?_⟩
  have t := (T.symm.toContinuousLinearMap.hasFDerivAt.comp x hf)
  filter_upwards [(hasFDerivAt_iff_isLittleO_nhds_zero.mp t).bound (show (0:ℝ) < 1/2 by norm_num)] with h hh
  simp [Function.comp_def,← map_sub] at hh
  linarith [norm_sub_norm_le h (T.symm (f (x+h)-f x)), norm_sub_rev h (T.symm (f (x+h)-f x))]

-- 468:23-27 Matrices of inverse tangent maps multiply to the identity.
theorem p468_l23 (T : Point m ≃L[ℝ] Point m) (b : Module.Basis (Fin m) ℝ (Point m)) :
    LinearMap.toMatrix b b T.symm.toLinearEquiv.toLinearMap * LinearMap.toMatrix b b T.toLinearEquiv.toLinearMap = 1 := by
  rw [← LinearMap.toMatrix_comp]
  have e : T.symm.toLinearEquiv.toLinearMap.comp T.toLinearEquiv.toLinearMap = LinearMap.id := by ext; simp
  rw [e,LinearMap.toMatrix_id]

abbrev DifferentialLinearity := @theorem_8_3_1
abbrev ConstantBaseMismatch := @p459_l17_obstruction
abbrev LinearIncrement := @p459_l17_corrected
abbrev DifferentialProduct := @theorem_8_3_2_a
abbrev DifferentialQuotient := @theorem_8_3_2_b
abbrev PartialLinearRule := @p460_l40
abbrev PartialArithmetic := @p460_l59
abbrev ManyFactorRule := @p461_l09
abbrev RelativeChainRule := @theorem_8_3_3
abbrev ComposedError := @p461_l31
abbrev JacobianChain := @p462_l29
abbrev ScalarOuterChain := @p463_l09
abbrev PressureAlongMotion := @p463_l46
abbrev VectorDerivative := @definition_8_3_1
abbrev SameVelocity := @p464_l21
abbrev LinearInDirection := @p465_l14
abbrev GradientPairing := @definition_8_3_2
abbrev GradientEntries := @p465_l39
abbrev DirectionalCosine := @p465_l51
abbrev SteepestDirections := @p465_l59
abbrev AxisCosines := @p466_l09
abbrev EulerFluidLaw := @p466_l28
abbrev InverseDifferential := @theorem_8_3_4
abbrev InverseGrowth := @p467_l15
abbrev InverseMatrices := @p468_l23

end
end Zorich.MathematicalAnalysis1.Chapter08
