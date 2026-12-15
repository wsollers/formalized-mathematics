import Zorich.MathematicalAnalysis1.Midterms.Representatives
import Zorich.MathematicalAnalysis1.Chapter08.Legendre
import Mathlib.LinearAlgebra.Matrix.BilinearForm

namespace Zorich.MathematicalAnalysis1.Midterms
noncomputable section
open Chapter07 Chapter08 Set Filter Topology
open scoped Matrix RealInnerProductSpace
variable {n : ℕ}

-- 572:10-12 An odd skew matrix has determinant equal to its own negative.
theorem midterm_4_8_a (A : Matrix (Fin (2*n+1)) (Fin (2*n+1)) ℝ)
    (h : Aᵀ = -A) : ¬ A.toBilin'.Nondegenerate := by
  have e := Matrix.det_transpose A
  rw [h,Matrix.det_neg,Fintype.card_fin,pow_add,pow_mul] at e
  norm_num at e
  rw [LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero,not_not]
  linarith
abbrev NoOddSymplecticForm := @midterm_4_8_a

abbrev Phase (n : ℕ) := Point n × Point n

def canonicalArea : LinearMap.BilinForm ℝ (Phase n) where
  toFun u :=
    { toFun := fun v => ⟪u.1,v.2⟫-⟪u.2,v.1⟫
      map_add' := by intros; simp [inner_add_right]; ring
      map_smul' := by intros; simp [real_inner_smul_right]; ring }
  map_add' := by intro a b; apply LinearMap.ext; intro w; simp [inner_add_left]; ring
  map_smul' := by intro r a; apply LinearMap.ext; intro w; simp [real_inner_smul_left]; ring

def rotate (g : Phase n) : Phase n := (g.2,-g.1)
def euclideanPair (g v : Phase n) := ⟪g.1,v.1⟫+⟪g.2,v.2⟫

private lemma skewSwap (u v : Phase n) : canonicalArea u v = -canonicalArea v u := by
  change ⟪u.1,v.2⟫-⟪u.2,v.1⟫ = -(⟪v.1,u.2⟫-⟪v.2,u.1⟫)
  rw [real_inner_comm v.1,real_inner_comm v.2]; ring

private lemma separates (u : Phase n) (h : ∀ v, canonicalArea u v = 0) : u = 0 := by
  have e : ⟪u.1,u.1⟫-⟪u.2,-u.2⟫ = 0 := h (-u.2,u.1)
  rw [inner_neg_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at e
  exact Prod.ext (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖u.2‖]))
    (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖u.1‖]))

-- 572:13-44 The sum of projected oriented areas is a nondegenerate skew bilinear form.
theorem midterm_4_8_b :
    (canonicalArea (n := n)).Nondegenerate ∧
    ∀ u v : Phase n, canonicalArea u v = -canonicalArea v u ∧
    canonicalArea u v = ∑ i, signedArea (u.1 i,u.2 i) (v.1 i,v.2 i) := by
  refine ⟨⟨separates,fun u h => separates u fun v => by rw [skewSwap,h,neg_zero]⟩,
    fun u v => ⟨skewSwap _ _,?_⟩⟩
  change ⟪u.1,v.2⟫-⟪u.2,v.1⟫ = _
  simp [signedArea,PiLp.inner_apply,Finset.sum_sub_distrib,mul_comm]
abbrev CanonicalProjectedAreas := @midterm_4_8_b

-- 572:45-47 With the vector in the first slot the representing vector is (gq,−gp).
theorem midterm_4_8_b1 (g w : Phase n) :
    (∀ v, canonicalArea w v = euclideanPair g v) ↔ w = rotate g := by
  have e (v) : canonicalArea (rotate g) v = euclideanPair g v := by
    change ⟪g.2,v.2⟫-⟪-g.1,v.1⟫ = _
    simp [euclideanPair,add_comm]
  constructor
  · intro h
    apply sub_eq_zero.mp
    apply separates
    intro v; rw [map_sub,LinearMap.sub_apply,e,h,sub_self]
  rintro rfl; exact e
abbrev SymplecticRepresentative := @midterm_4_8_b1

def phaseGrad (H : Phase n → ℝ) (z : Phase n) : Phase n :=
  (gradient (fun p => H (p,z.2)) z.1,gradient (fun q => H (z.1,q)) z.2)

private lemma blockPair {H : Phase n → ℝ} {z : Phase n}
    (d : DifferentiableAt ℝ H z) (v : Phase n) :
    fderiv ℝ H z v = euclideanPair (phaseGrad H z) v := by
  rcases z with ⟨p,q⟩
  let z : Phase n := (p,q)
  have a := d.hasFDerivAt.comp z.1 ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) z.2 z.1))
  have b := d.hasFDerivAt.comp z.2 ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2))
  unfold euclideanPair phaseGrad
  rw [inner_gradient_left,inner_gradient_left]
  change _ = fderiv ℝ (H ∘ (fun p => (p,z.2))) z.1 v.1 +
    fderiv ℝ (H ∘ (fun q => (z.1,q))) z.2 v.2
  simp only [id_eq,Function.comp_def] at a b ⊢
  rw [a.fderiv,b.fderiv]
  simp [← map_add]

-- 572:48-51 In Cartesian blocks the skew gradient is (∇q H,−∇p H).
theorem midterm_4_8_b2 {H : Phase n → ℝ} {z : Phase n} (d : DifferentiableAt ℝ H z)
    (w : Phase n) : (∀ v, canonicalArea w v = fderiv ℝ H z v) ↔
      w = (gradient (fun q => H (z.1,q)) z.2,-gradient (fun p => H (p,z.2)) z.1) := by
  simp_rw [blockPair d]
  exact midterm_4_8_b1 (phaseGrad H z) w
abbrev CanonicalSkewDifferential := @midterm_4_8_b2

-- 572:52-52 The two gradients are perpendicular, even at a critical point.
theorem midterm_4_8_b3 (g : Phase n) : euclideanPair g (rotate g) = 0 := by
  simp [rotate,euclideanPair,real_inner_comm g.2 g.1]
abbrev SkewGradientOrthogonality := @midterm_4_8_b3

-- 572:53-54 The skew direction lies in the kernel defining the tangent space at a regular level.
theorem midterm_4_8_b4 {H : Phase n → ℝ} {z : Phase n} (d : DifferentiableAt ℝ H z) :
    fderiv ℝ H z (rotate (phaseGrad H z)) = 0 := by rw [blockPair d,midterm_4_8_b3]
abbrev TangentSkewGradient := @midterm_4_8_b4

-- 572:55-56 The chain rule gives conservation on each time interval.
theorem midterm_4_8_b5 (H : Phase n → ℝ) (z : ℝ → Phase n) (I : Set ℝ)
    (c : Convex ℝ I) (d : ∀ t ∈ I, DifferentiableAt ℝ H (z t))
    (v : ∀ t ∈ I, HasDerivAt z (rotate (phaseGrad H (z t))) t)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) : H (z a) = H (z b) := by
  have k (t) (ht : t ∈ I) : HasDerivAt (H ∘ z) 0 t := by
    have e := (d t ht).hasFDerivAt.comp_hasDerivAt t (v t ht)
    rw [midterm_4_8_b4 (d t ht)] at e
    exact e
  refine c.is_const_of_fderivWithin_eq_zero
    (fun t ht => (k t ht).differentiableAt.differentiableWithinAt) ?_ ha hb
  intro t ht
  by_cases u : UniqueDiffWithinAt ℝ I t
  · simpa using (k t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin u
  exact fderivWithin_zero_of_not_uniqueDiffWithinAt u
abbrev SkewFlowConservation := @midterm_4_8_b5

-- 572:57-60 First-slot equations in the printed (p,q) order.
theorem midterm_4_8_b6_coordinates (H : Phase n → ℝ) (z w : Phase n) :
    w = rotate (phaseGrad H z) ↔
    ∀ i, w.1 i = (phaseGrad H z).2 i ∧ w.2 i = -(phaseGrad H z).1 i := by
  constructor
  · rintro rfl i; exact ⟨rfl,rfl⟩
  intro h
  exact Prod.ext (PiLp.ext fun i => (h i).1) (PiLp.ext fun i => (h i).2)
abbrev FirstSlotCanonicalSigns := @midterm_4_8_b6_coordinates

-- 572:57-573:37 The covector dp already gives opposite velocities for the two conventions.
theorem midterm_4_8_b6_obstruction :
    (∀ v, signedArea (0,-1) v = v.1) ∧ (∀ v, signedArea v (0,1) = v.1) ∧
    ((0,-1):ℝ × ℝ) ≠ (0,1) := by norm_num [signedArea]
abbrev HamiltonSignObstruction := @midterm_4_8_b6_obstruction

-- 572:57-573:37 Putting velocity in the second slot gives ṗ=−Hq and q̇=Hp, as in problem 9.
theorem midterm_4_8_b6_corrected {H : Phase n → ℝ} {z : Phase n}
    (d : DifferentiableAt ℝ H z) (w : Phase n) :
    (∀ v, canonicalArea v w = fderiv ℝ H z v) ↔
      w = (-(phaseGrad H z).2,(phaseGrad H z).1) := by
  have k (v) : canonicalArea v w = canonicalArea (-w) v := by
    rw [skewSwap,map_neg,LinearMap.neg_apply]
  simp_rw [k,blockPair d]
  rw [midterm_4_8_b1,neg_eq_iff_eq_neg]
  simp [rotate,Prod.ext_iff]
abbrev SecondSlotHamiltonEquations := @midterm_4_8_b6_corrected

-- 572:61-573:23 Differentiate momentum along (t,x(t),v(t)); the three terms are Lᵥₜ, Lᵥₓv and Lᵥᵥv̇.
abbrev midterm_4_9_a := @exercise_8_5_3_a
abbrev MomentumChainRevisited := @midterm_4_9_a

-- 573:24-33 Local inversion at an invertible velocity Hessian, with time held fixed.
abbrev midterm_4_9_b_inverse := @p516_l32
abbrev RegularMomentumVariables := @midterm_4_9_b_inverse

-- 573:24-37 The partial Legendre transform cancels the induced velocity variation.
abbrev midterm_4_9_b_variation := @p516_l37
abbrev HamiltonVariationRevisited := @midterm_4_9_b_variation

-- 573:24-37 In one coordinate the coefficients of dH are −Lₓ and v, giving Hamilton's equations.
abbrev midterm_4_9_b := @exercise_8_5_3_b
abbrev SingleHamiltonPair := @midterm_4_9_b

-- 573:38-58 The coordinate cancellations give dH=−ṗ·dq+q̇·dp for m degrees of freedom.
abbrev midterm_4_9_c := @exercise_8_5_3_c
abbrev MultipleHamiltonPairs := @midterm_4_9_c

end
end Zorich.MathematicalAnalysis1.Midterms
