import Zorich.MathematicalAnalysis1.Chapter08.Rules
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace Zorich.MathematicalAnalysis1.Midterms
noncomputable section
open Chapter07 Chapter08 Real InnerProductGeometry Filter Topology
open scoped Matrix RealInnerProductSpace

-- 571:12-14 In finite dimensions the first argument gives an isomorphism onto the dual.
theorem midterm_4_7_corrected {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V) (k : B.Nondegenerate)
    (g : Module.Dual ℝ V) : ∃! x, ∀ y, g y = B x y := by
  refine ⟨(B.toDual k).symm g,fun y => ?_,fun x hx => ?_⟩
  · exact DFunLike.congr_fun ((B.toDual k).apply_symm_apply g).symm y
  apply (B.toDual k).injective
  rw [LinearEquiv.apply_symm_apply]
  exact LinearMap.ext fun y => (hx y).symm
abbrev FiniteDualRepresentative := @midterm_4_7_corrected

private abbrev Sparse := ℕ →₀ ℝ

private def sparseDot : LinearMap.BilinForm ℝ Sparse :=
  Finsupp.linearCombination ℝ (fun i => Finsupp.lapply i)

private lemma testAxis (x : Sparse) (i : ℕ) : sparseDot x (Finsupp.single i 1) = x i := by
  simp only [sparseDot,Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,
    LinearMap.smul_apply,Finsupp.lapply_apply,smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [Finsupp.single_apply,Ne.symm h,h]
  · intro h; simp [Finsupp.notMem_support_iff.mp h]

-- 571:12-14 Finite-support dot product separates both variables, but summation has no representative.
theorem midterm_4_7_obstruction : sparseDot.Nondegenerate ∧
    ¬ ∃ x, ∀ y, Finsupp.linearCombination ℝ (fun _ : ℕ => (1:ℝ)) y = sparseDot x y := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x h; ext i
    exact (testAxis x i).symm.trans (h _)
  · intro x h; ext i
    simpa [sparseDot] using h (Finsupp.single i 1)
  rintro ⟨x,h⟩
  obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset x.support
  have e := h (Finsupp.single i 1)
  simpa [testAxis,Finsupp.notMem_support_iff.mp hi] using e
abbrev SparsePairingObstruction := @midterm_4_7_obstruction

-- 571:15-16 The printed repeated x cannot represent a bilinear form, already for the unit matrix in dimension one.
theorem midterm_4_7_a_obstruction : ¬ ∃ B : LinearMap.BilinForm ℝ ℝ, ∀ x y, B x y = x*x := by
  rintro ⟨B,h⟩; simpa using h 1 0
abbrev RepeatedArgumentObstruction := @midterm_4_7_a_obstruction

-- 571:15-16 For xᵀBy the required coordinates are the row product g* B⁻¹.
theorem midterm_4_7_a_corrected {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (h : B.det ≠ 0) (g x : Fin n → ℝ) :
    (∀ v, g ⬝ᵥ v = (x ᵥ* B) ⬝ᵥ v) ↔ x = g ᵥ* B⁻¹ := by
  have u := isUnit_iff_ne_zero.mpr h
  constructor
  · intro e
    have a : g = x ᵥ* B := by funext i; simpa using e (Pi.single i 1)
    rw [a,Matrix.vecMul_vecMul,Matrix.mul_nonsing_inv _ u,Matrix.vecMul_one]
  rintro rfl v
  rw [Matrix.vecMul_vecMul,Matrix.nonsing_inv_mul _ u,Matrix.vecMul_one]
abbrev InverseRowRepresentative := @midterm_4_7_a_corrected

def signedArea (x y : ℝ × ℝ) := x.1*y.2-x.2*y.1

-- 571:17-27 Dot pairing is symmetric, oriented parallelogram area skew-symmetric.
theorem midterm_4_7_forms (x y : ℝ × ℝ) :
    x.1*y.1+x.2*y.2 = y.1*x.1+y.2*x.2 ∧ signedArea x y = -signedArea y x := by
  unfold signedArea; constructor <;> ring
abbrev SymmetricAndSkewPlaneForms := @midterm_4_7_forms

-- 571:20-30 Even the coordinate functional v₂ has no equal-component representative.
theorem midterm_4_7_b_obstruction : ¬ ∃ u, ∀ v, signedArea (u,u) v = v.2 := by
  rintro ⟨u,h⟩; have a := h (1,0); have b := h (0,1)
  simp [signedArea] at a b; linarith
abbrev RepeatedCoordinateObstruction := @midterm_4_7_b_obstruction

-- 571:20-30 The area representative of (a,b) is (b,−a).
theorem midterm_4_7_b_corrected (a b : ℝ) (x : ℝ × ℝ) :
    (∀ v, signedArea x v = a*v.1+b*v.2) ↔ x = (b,-a) := by
  constructor
  · intro h
    have p := h (1,0); have q := h (0,1)
    simp [signedArea] at p q
    exact Prod.ext q (by dsimp; linarith)
  rintro rfl v; simp [signedArea]; ring
abbrev AreaRepresentative := @midterm_4_7_b_corrected

variable {n : ℕ} {f : Point n → ℝ} {x : Point n} {A : Point n →L[ℝ] ℝ}

-- 571:31-34 The gradient represents the differential by the Euclidean pairing.
abbrev midterm_4_7_c := @definition_8_3_2
abbrev GradientRepresentationRevisited := @midterm_4_7_c

-- 571:35-44 Coordinate sum and angle formula for arbitrary displacement, including zero.
theorem midterm_4_7_c_angle (h : HasFDerivAt f A x) (v : Point n) :
    A v = ∑ i, definition_8_2_2 f x i*v i ∧
    A v = ‖gradient f x‖*‖v‖*cos (angle (gradient f x) v) :=
  ⟨(proposition_8_2_2 (s := Set.univ) univ_mem h.hasFDerivWithinAt).2 v,
    (definition_8_3_2 h v).trans (p452_l11 _ _).2⟩
abbrev GradientAngleContraction := @midterm_4_7_c_angle

-- 571:45-48 Cartesian components are exactly the coordinate partials.
abbrev midterm_4_7_c1 := @p465_l39
abbrev CartesianPartialsRevisited := @midterm_4_7_c1

-- 571:49-53 For nonzero gradient only its positive unit direction maximizes the rate.
abbrev midterm_4_7_c2 := @p465_l59
abbrev MaximalUnitRateRevisited := @midterm_4_7_c2

-- 571:49-53 Orthogonality gives zero instantaneous rate; along an everywhere orthogonal motion the value is constant.
theorem midterm_4_7_c2_path (z v : ℝ → Point n) (k : ∀ t, HasDerivAt z (v t) t)
    (d : ∀ t, DifferentiableAt ℝ f (z t)) :
    (∀ t, gradient f (z t) = 0 ∨ ⟪gradient f (z t),v t⟫ = 0 →
      HasDerivAt (f ∘ z) 0 t) ∧
    ((∀ t, ⟪gradient f (z t),v t⟫ = 0) → ∀ s t, f (z s) = f (z t)) := by
  have l (t) (h : gradient f (z t) = 0 ∨ ⟪gradient f (z t),v t⟫ = 0) :
      HasDerivAt (f ∘ z) 0 t := by
    have m := (d t).hasFDerivAt.comp_hasDerivAt t (k t)
    rw [definition_8_3_2 (d t).hasFDerivAt,h.elim (fun e => by simp [e]) id] at m
    exact m
  refine ⟨l,fun h => is_const_of_deriv_eq_zero
    (fun t => (l t (.inr (h t))).differentiableAt) (fun t => (l t (.inr (h t))).deriv)⟩
abbrev OrthogonalMotionRate := @midterm_4_7_c2_path

-- 571:54-56 Components divide by the respective nonzero scale; directional evaluations multiply by it.
theorem midterm_4_7_c3 {f : Point 2 → ℝ} {x : Point 2} {A : Point 2 →L[ℝ] ℝ}
    (d : HasFDerivAt f A x) (k : Fin 2 → ℝ) (p : ∀ i, k i ≠ 0) :
    gradient f x = ∑ i, (definition_8_2_2 f x i/k i) • (k i • p447_l32 i) ∧
    ∀ i, A (k i • p447_l32 i) = k i * definition_8_2_2 f x i := by
  constructor
  · conv_lhs => rw [← p447_l39 (gradient f x)]
    apply Finset.sum_congr rfl
    intro i _; rw [smul_smul,div_mul_cancel₀ _ (p i),p465_l39 d]
  intro i; rw [map_smul,smul_eq_mul,definition_8_2_2,(d.hasLineDerivAt _).lineDeriv]
abbrev RescaledGradientComponents := @midterm_4_7_c3

def radial (t : ℝ) : Point 2 := cos t • p447_l32 0 + sin t • p447_l32 1
def angular (t : ℝ) : Point 2 := -sin t • p447_l32 0 + cos t • p447_l32 1

-- 571:57-61 At r>0 the rotating orthonormal components are the radial derivative and angular derivative divided by r.
theorem midterm_4_7_c4 (f : Point 2 → ℝ) (r t : ℝ) (p : 0 < r)
    (d : DifferentiableAt ℝ f (r • radial t)) :
    let g := gradient f (r • radial t)
    ⟪g,radial t⟫ = deriv (fun s : ℝ => f (s • radial t)) r ∧
    ⟪g,angular t⟫ = deriv (fun s : ℝ => f (r • radial s)) t/r ∧
    g = ⟪g,radial t⟫ • radial t + ⟪g,angular t⟫ • angular t := by
  intro g
  have a : HasDerivAt (fun s : ℝ => s • radial t) (radial t) r := by
    simpa using (hasDerivAt_id' r).smul_const (radial t)
  have b : HasDerivAt radial (angular t) t :=
    ((hasDerivAt_cos t).smul_const _).add ((hasDerivAt_sin t).smul_const _)
  refine ⟨?_,?_,?_⟩
  · exact ((definition_8_3_2 d.hasFDerivAt _).symm.trans
      (d.hasFDerivAt.comp_hasDerivAt r a).deriv.symm)
  · have e := (d.hasFDerivAt.comp_hasDerivAt t (b.const_smul r)).deriv
    rw [map_smul,smul_eq_mul,definition_8_3_2 d.hasFDerivAt] at e
    rw [show deriv (fun s => f (r • radial s)) t = r*⟪g,angular t⟫ from e]
    field_simp
  ext i
  fin_cases i <;> simp [radial,angular,p447_l32,PiLp.inner_apply,Fin.sum_univ_two,
    EuclideanSpace.basisFun_apply,PiLp.single_apply]
  · linear_combination -(g 0)*sin_sq_add_cos_sq t
  · linear_combination -(g 1)*sin_sq_add_cos_sq t
abbrev PolarGradientComponents := @midterm_4_7_c4

-- 572:4-9 The ordinary and skew gradients in Cartesian coordinates differ by a clockwise quarter turn.
theorem midterm_4_7_d {f : Point 2 → ℝ} {x : Point 2} {A : Point 2 →L[ℝ] ℝ}
    (d : HasFDerivAt f A x) (s : ℝ × ℝ) :
    (∀ v : ℝ × ℝ, signedArea s v = A (WithLp.toLp 2 ![v.1,v.2])) ↔
      s = (gradient f x 1,-gradient f x 0) := by
  rw [← midterm_4_7_b_corrected]
  set_option backward.isDefEq.respectTransparency false in
    simp only [definition_8_3_2 d,PiLp.inner_apply,Fin.sum_univ_two]
    simp [mul_comm]
abbrev CartesianSkewRotation := @midterm_4_7_d

end
end Zorich.MathematicalAnalysis1.Midterms
