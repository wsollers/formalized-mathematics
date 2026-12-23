import Zorich.MathematicalAnalysis1.Chapter08.Systems
import Zorich.MathematicalAnalysis1.Chapter05.Convexity
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff
variable {m n : ℕ}

-- 514:5-8 Tangent displacements at a regular plane level are multiples of (Fᵧ,−Fₓ), including vertical tangents.
theorem exercise_8_5_1_a (A B x y : ℝ) (h : A≠0 ∨ B≠0) : A*x+B*y=0 ↔ ∃ t, x=t*B ∧ y= -t*A := by
  constructor
  · intro e; rcases h with h|h
    · refine ⟨-y/A,?_,?_⟩ <;> field_simp <;> nlinarith
    · refine ⟨x/B,?_,?_⟩ <;> field_simp <;> nlinarith
  · rintro ⟨t,rfl,rfl⟩; ring

private lemma turn {u : ℝ → ℝ} {a t b : ℝ} (k : a < t) (l : t < b) (c : ContinuousAt u t)
    (p : MonotoneOn u (Ioo a t)) (q : AntitoneOn u (Ioo t b)) : IsLocalMax u t := by
  filter_upwards [Ioo_mem_nhds k l] with y hy
  rcases lt_trichotomy y t with h|rfl|h
  · apply ge_of_tendsto (c.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[<] t ≤ 𝓝 t))
    filter_upwards [Ioo_mem_nhdsLT h] with z hz
    exact p ⟨hy.1,h⟩ ⟨hy.1.trans hz.1,hz.2⟩ hz.1.le
  · exact le_rfl
  apply ge_of_tendsto (c.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] t ≤ 𝓝 t))
  filter_upwards [Ioo_mem_nhdsGT h] with z hz
  exact q ⟨hz.1,hz.2.trans hy.2⟩ ⟨h,hy.2⟩ hz.2.le

-- 514:9-21 Opposite convexities give an extremum of the graph derivative. Use (8.84′) in the nonvertical chart, swapping axes when needed.
theorem exercise_8_5_1_b (g : ℝ → ℝ) (t : ℝ) (i : Chapter05.definition_5_4_3 g t)
    (A B : ℝ → ℝ) (P Q R : ℝ) (h : B t≠0) (s : deriv g =ᶠ[𝓝 t] fun r => -(A r/B r))
    (u : HasDerivAt A (P+Q*deriv g t) t) (v : HasDerivAt B (Q+R*deriv g t) t) :
    P*(B t)^2-2*Q*A t*B t+R*(A t)^2=0 := by
  have d := (p505_l34 A B t P Q R (deriv g t) u v h).congr_of_eventuallyEq s
  obtain ⟨a,b,⟨l,r⟩,j,k⟩ := i
  have L (y) (hy : y ∈ Ioo a t) := (j y ⟨hy.1,hy.2.trans r⟩).differentiableAt (Ioo_mem_nhds hy.1 (hy.2.trans r))
  have H (y) (hy : y ∈ Ioo t b) := (j y ⟨l.trans hy.1,hy.2⟩).differentiableAt (Ioo_mem_nhds (l.trans hy.1) hy.2)
  have e : IsLocalExtr (deriv g) t := by
    rcases k with ⟨m,n⟩|⟨m,n⟩
    · exact .inr (turn l r d.continuousAt (m.monotoneOn_deriv L) (n.antitoneOn_deriv H))
    have z := turn l r d.continuousAt.neg (m.antitoneOn_deriv L).neg (n.monotoneOn_deriv H).neg
    left; filter_upwards [z] with y hy; exact neg_le_neg_iff.mp hy
  have eq := e.hasDerivAt_eq_zero d
  rw [s.self_of_nhds] at eq
  field_simp at eq; nlinarith

-- 514:22-22 Unsigned graph curvature reduces to the absolute quadratic contraction divided by the cubed gradient length.
theorem exercise_8_5_1_c (A B P Q R : ℝ) (h : B≠0) :
    |-(P*B^2-2*Q*A*B+R*A^2)/B^3| / (√(1+(-A/B)^2))^3 =
    |P*B^2-2*Q*A*B+R*A^2| / (√(A^2+B^2))^3 := by
  rw [show (1+(-A/B)^2)=(A^2+B^2)/B^2 by field_simp;ring,Real.sqrt_div (by positivity),Real.sqrt_sq_eq_abs,
    abs_div,abs_neg,abs_pow,div_pow]; have hp : 0<A^2+B^2 := by positivity
  field_simp

-- 514:23-42 At a point x map to slope ξ=∇f(x) and negative tangent intercept ξ·x−f(x).
def p514_l23 (f : Point m → ℝ) (x : Point m) := (gradient f x,⟪gradient f x,x⟫ - f x)

-- 514:43-46 Dual parameters are the slope and negative intercept of the tangent hyperplane.
theorem exercise_8_5_2_a (f : Point m → ℝ) (x y : Point m) :
    f x + ⟪gradient f x,y-x⟫ = ⟪(p514_l23 f x).1,y⟫ - (p514_l23 f x).2 := by
  simp only [p514_l23,inner_sub_right]; ring

-- 514:47-50 Nonsingularity of the gradient differential (Hessian) at a C² point gives a locally reversible slope coordinate.
theorem exercise_8_5_2_b (f : Point m → ℝ) (x : Point m) (c : ContDiffAt ℝ 2 f x)
    (h : (fderiv ℝ (gradient f) x).IsInvertible) : ∃ g : Point m → Point m,
    (∀ᶠ u in 𝓝 x, g (gradient f u) = u) ∧ ∀ᶠ v in 𝓝 (gradient f x), gradient f (g v) = v := by
  have d : ContDiffAt ℝ 1 (gradient f) x := by
    unfold gradient; exact (InnerProductSpace.toDual ℝ (Point m)).symm.contDiff.contDiffAt.comp x (c.fderiv_right (by norm_num))
  obtain ⟨e,k⟩ := h
  have a : HasStrictFDerivAt (gradient f) (e : Point m →L[ℝ] Point m) x := by rw [k]; exact d.hasStrictFDerivAt one_ne_zero
  exact ⟨a.localInverse _ _ _,a.eventually_left_inverse,a.eventually_right_inverse⟩

-- 514:51-53 On a convex slope domain, the supporting planes of f exhibit each transformed value as a maximum of affine functions. This gives convexity.
theorem exercise_8_5_2_c (f g : Point m → ℝ) (S : Set (Point m)) (G : Set (Point m)) (c : Convex ℝ S)
    (h : ConvexOn ℝ G f) (data : ∀ u ∈ S, ∃ x ∈ G, HasGradientAt f u x ∧ g u=⟪u,x⟫-f x) : ConvexOn ℝ S g := by
  have k (u) (hu : u ∈ S) : IsGreatest ((fun x => ⟪u,x⟫-f x) '' G) (g u) := by
    obtain ⟨x,hx,d,e⟩ := data u hu
    refine ⟨⟨x,hx,e.symm⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    have support : ⟪u,y-x⟫ ≤ f y-f x := by
      apply le_of_tendsto (d.hasFDerivAt.hasLineDerivAt (y-x)).tendsto_slope_zero_right
      filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
      rw [smul_eq_mul,inv_mul_le_iff₀ ht.1]
      have l := h.2 hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      rw [show (1-t) • x+t • y = x+t • (y-x) by module,smul_eq_mul,smul_eq_mul] at l
      linarith
    rw [inner_sub_right] at support
    dsimp; rw [e];linarith
  refine ⟨c,?_⟩
  intro u hu v hv a b ha hb h
  obtain ⟨x,hx,e⟩ := (k _ (c hu hv ha hb h)).1
  have d := (k u hu).2 ⟨x,hx,rfl⟩; have l := (k v hv).2 ⟨x,hx,rfl⟩
  rw [← e]; dsimp only; rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,smul_eq_mul,smul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left d ha,mul_le_mul_of_nonneg_left l hb,congrArg (fun t => t*f x) h]

-- 514:54-71 Along a differentiable dual path, cancel the velocity of the base using ξ=∇f. Subtracting the transformed height twice recovers f.
theorem exercise_8_5_2_d (f : Point m → ℝ) (x ξ : ℝ → Point m) (t : ℝ) (v w : Point m) (u : HasDerivAt x v t)
    (d : HasDerivAt ξ w t) (k : DifferentiableAt ℝ f (x t)) (e : gradient f (x t)=ξ t) :
    HasDerivAt (fun s => ⟪ξ s,x s⟫ - f (x s)) ⟪w,x t⟫ t ∧
    ⟪x t,ξ t⟫-(⟪ξ t,x t⟫-f (x t))=f (x t) := by
  refine ⟨?_,by rw [real_inner_comm];ring⟩
  convert! (d.inner ℝ u).sub (k.hasFDerivAt.comp_hasDerivAt t u) using 1
  rw [← e,inner_gradient_left]; ring

-- 514:72-515:50 Conjugate points with reciprocal gradients make the duality relation symmetric.
theorem exercise_8_5_2_e (f g : Point m → ℝ) (x y : Point m) :
    (p514_l23 f x = (y,g y) ∧ gradient g y=x) ↔
    (p514_l23 g y = (x,f x) ∧ gradient f x=y) := by
  simp only [p514_l23,Prod.mk.injEq]; constructor <;> rintro ⟨⟨a,b⟩,c⟩ <;> rw [a] at b <;>
    refine ⟨⟨c,?_⟩,a⟩ <;> rw [c,real_inner_comm] <;> linarith

-- 515:37-45 An unrelated first component cannot recover the differential of the dual function.
theorem p515_l39_obstruction : deriv (fun _ : ℝ => (0:ℝ)) 0 ≠ deriv (fun t : ℝ => t) 0 := by simp

-- 515:51-53 Hessian in the order of the Cartesian partials, distinguished from its determinant.
def p515_l51 (f : Point m → ℝ) (x : Point m) : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j => p477_l45 f i j x

-- 515:54-103 The rightmost differentiation acts first, so the coordinate Hessian is the transposed gradient Jacobian.
theorem p515_l54 (f g : Point m → ℝ) (x : Point m)
    (df : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (dg : ∀ᶠ y in 𝓝 (gradient f x), DifferentiableAt ℝ g y)
    (a : DifferentiableAt ℝ (gradient f) x) (b : DifferentiableAt ℝ (gradient g) (gradient f x))
    (r : gradient g ∘ gradient f =ᶠ[𝓝 x] id) : p515_l51 f x * p515_l51 g (gradient f x) = 1 := by
  have eq (u : Point m → ℝ) (z) (d : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ u y) :
      p515_l51 u z = (definition_8_2_3 (gradient u) z).transpose := by
    ext i j
    have e : (fun y => gradient u y j) =ᶠ[𝓝 z] partialAt u j := d.mono fun _ l => p465_l39 l.hasFDerivAt j
    exact (e.lineDeriv_eq (𝕜 := ℝ) (v := p447_l32 i)).symm
  rw [eq f x df,eq g _ dg,← Matrix.transpose_mul,← p462_l29 a.hasFDerivAt b.hasFDerivAt]
  have k : definition_8_2_3 (gradient g ∘ gradient f) x = 1 := by
    ext i j
    have e : (fun y => (gradient g ∘ gradient f) y i) =ᶠ[𝓝 x] (fun y : Point m => y i) := r.mono fun _ l => by dsimp only; rw [l]; rfl
    exact (e.lineDeriv_eq (𝕜 := ℝ) (v := p447_l32 j)).trans (by
      simpa [p447_l32,Matrix.one_apply,eq_comm] using ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i).hasLineDerivAt (p447_l32 j)).lineDeriv)
  rw [k,Matrix.transpose_one]

-- 515:54-103 For the Hessian product obtained by differentiating reciprocal gradients, determinants are reciprocal and entries are transposed cofactors divided by the determinant.
theorem exercise_8_5_2_f (A B : Matrix (Fin m) (Fin m) ℝ) (h : A*B=1) : A.det*B.det=1 ∧
    (∀ i j, B i j = A.adjugate i j / A.det) ∧ (∀ i j, A i j = B.adjugate i j/B.det) := by
  have d : A.det*B.det=1 := by rw [← Matrix.det_mul,h,Matrix.det_one]
  have r (M N : Matrix (Fin m) (Fin m) ℝ) (e : M*N=1) (k : M.det ≠ 0) (i j) : N i j=M.adjugate i j/M.det := by
    have t : M.det • N=M.adjugate := by
      calc
        _ = (M.det • (1 : Matrix (Fin m) (Fin m) ℝ))*N := by simp
        _ = _ := by rw [← Matrix.adjugate_mul,Matrix.mul_assoc,e,Matrix.mul_one]
    rw [eq_div_iff k,mul_comm]; exact congrArg (fun Q => Q i j) t
  exact ⟨d,r _ _ h (left_ne_zero_of_mul (d.trans_ne one_ne_zero)),r _ _ (mul_eq_one_comm.mp h) (right_ne_zero_of_mul (d.trans_ne one_ne_zero))⟩

-- The ij entry is the second differential on the two coordinate directions.
theorem cartesianHessianEntry {f : Point m → ℝ} {x : Point m} (smooth : ContDiffAt ℝ 2 f x)
    (i j : Fin m) : p515_l51 f x i j = fderiv ℝ (fderiv ℝ f) x (p447_l32 i) (p447_l32 j) := by
  have partialEq : partialAt f j =ᶠ[𝓝 x] fun y => fderiv ℝ f y (p447_l32 j) := by
    filter_upwards [smooth.eventually (by simp)] with y hy
    exact ((hy.differentiableAt (by norm_num)).hasFDerivAt.hasLineDerivAt _).lineDeriv
  have second := (smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have derivative := second.hasFDerivAt.clm_apply (hasFDerivAt_const (p447_l32 j) x)
  have value := (partialEq.lineDeriv_eq (𝕜 := ℝ) (v := p447_l32 i)).trans
    (derivative.hasLineDerivAt _).lineDeriv
  simpa [p515_l51, p477_l45, partialAt, definition_8_2_2] using value

-- Relate the Cartesian matrix of §8.5 to the bilinear second derivative.
theorem singularHessian_iff {k : ℕ} {x : Point k} {d : Point k → ℝ} (smooth : ContDiffAt ℝ 2 d x) :
    (p515_l51 d x).det = 0 ↔
      ∃ v : Point k, v ≠ 0 ∧ ∀ w, fderiv ℝ (fderiv ℝ d) x v w = 0 := by
  let H := fderiv ℝ (fderiv ℝ d) x
  let M := p515_l51 d x
  have entry (i j) : M i j = H (p447_l32 i) (p447_l32 j) := cartesianHessianEntry smooth i j
  let read := EuclideanSpace.equiv (Fin k) ℝ
  have row (v : Point k) (j) : Matrix.vecMul (read v) M j = H v (p447_l32 j) := by
    calc
      _ = ∑ i, v i * H (p447_l32 i) (p447_l32 j) := by
        simp only [Matrix.vecMul, dotProduct, entry]
        rfl
      _ = H (∑ i, v i • p447_l32 i) (p447_l32 j) := by simp
      _ = _ := by rw [p447_l39]
  rw [← Matrix.exists_vecMul_eq_zero_iff]
  constructor
  · rintro ⟨u, nonzero, kernel⟩
    obtain ⟨v, rfl⟩ := read.surjective u
    refine ⟨v, fun zero => nonzero (by rw [zero, map_zero]), ?_⟩
    intro w
    have basis (j) : H v (p447_l32 j) = 0 := (row v j).symm.trans (congrFun kernel j)
    change H v w = 0
    rw [← p447_l39 w, map_sum]
    simp only [map_smul, basis, smul_zero, Finset.sum_const_zero]
  · rintro ⟨v, nonzero, kernel⟩
    refine ⟨read v, fun zero => nonzero (read.injective (zero.trans read.map_zero.symm)), ?_⟩
    funext j
    exact (row v j).trans (kernel _)

-- §8.5 Exercise 2(g), 515:104–122. A compactly supported vertical
-- variation leaves the graph unchanged outside its support.
section GraphArea
open MeasureTheory

def graphSlope (f : Point 2 → ℝ) (i : Fin 2) (x : Point 2) :=
  fderiv ℝ f x (p447_l32 i)

def areaDensity (a b : ℝ) := Real.sqrt (1 + a^2 + b^2)

def graphArea (f : Point 2 → ℝ) (K : Set (Point 2)) :=
  ∫ x in K, areaDensity (graphSlope f 0 x) (graphSlope f 1 x)

def minimizesGraphArea (f : Point 2 → ℝ) (G : Set (Point 2)) :=
  ∀ η : Point 2 → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ G →
    IsLocalMin (fun t : ℝ => graphArea (f + t • η) (tsupport η)) 0

private theorem densityPositive (a b : ℝ) : 0 < areaDensity a b :=
  Real.sqrt_pos.mpr (by positivity)

private theorem densityDerivative (a b u v t : ℝ) :
    HasDerivAt (fun s : ℝ => areaDensity (a + s*u) (b + s*v))
      ((a + t*u) / areaDensity (a + t*u) (b + t*v) * u +
       (b + t*v) / areaDensity (a + t*u) (b + t*v) * v) t := by
  have left := (((hasDerivAt_id' t).mul_const u).const_add a).pow 2
  have right := (((hasDerivAt_id' t).mul_const v).const_add b).pow 2
  have derivative := ((left.const_add 1).add right).sqrt (by dsimp; positivity)
  convert! derivative using 1
  simp only [areaDensity, Pi.add_apply, Pi.pow_apply]
  ring

-- On a compact patch both slopes and their variations are bounded.
-- Continuity on the patch times a compact parameter interval supplies
-- one integrable bound for the derivative under the area integral.
private theorem areaDerivative {a b u v : Point 2 → ℝ} {K : Set (Point 2)}
    (compact : IsCompact K) (ha : ContinuousOn a K) (hb : ContinuousOn b K)
    (hu : ContinuousOn u K) (hv : ContinuousOn v K) :
    HasDerivAt (fun t : ℝ => ∫ z in K, areaDensity (a z + t*u z) (b z + t*v z))
      (∫ z in K, a z / areaDensity (a z) (b z) * u z +
        b z / areaDensity (a z) (b z) * v z) 0 := by
  let I := Icc (-1 : ℝ) 1
  let first := fun (t : ℝ) z => a z + t*u z
  let second := fun (t : ℝ) z => b z + t*v z
  let F := fun t z => areaDensity (first t z) (second t z)
  let D := fun t z => first t z / F t z * u z + second t z / F t z * v z
  have derivative (t z) : HasDerivAt (fun s => F s z) (D t z) t :=
    densityDerivative (a z) (b z) (u z) (v z) t
  have continuousF (t) : ContinuousOn (F t) K :=
    ((continuousOn_const.add ((ha.add (continuousOn_const.mul hu)).pow 2)).add
      ((hb.add (continuousOn_const.mul hv)).pow 2)).sqrt
  have nonzero (t z) : F t z ≠ 0 := (densityPositive _ _).ne'
  have continuousD : ContinuousOn (fun y : ℝ × Point 2 => D y.1 y.2) (I ×ˢ K) := by
    have project : MapsTo Prod.snd (I ×ˢ K) K := fun _ h => h.2
    have du := hu.comp continuousOn_snd project
    have dv := hv.comp continuousOn_snd project
    have da := (ha.comp continuousOn_snd project).add (continuousOn_fst.mul du)
    have db := (hb.comp continuousOn_snd project).add (continuousOn_fst.mul dv)
    have density : ContinuousOn (fun y : ℝ × Point 2 => F y.1 y.2) (I ×ˢ K) :=
      ((continuousOn_const.add (da.pow 2)).add (db.pow 2)).sqrt
    exact ((da.div density (fun _ _ => nonzero _ _)).mul du).add
      ((db.div density (fun _ _ => nonzero _ _)).mul dv)
  obtain ⟨bound, bounded⟩ := (isCompact_Icc.prod compact).exists_bound_of_continuousOn continuousD
  have base : ContinuousOn (D 0) K := continuousD.comp (continuousOn_const.prodMk continuousOn_id)
    (fun z hz => ⟨show (0 : ℝ) ∈ I by norm_num [I], hz⟩)
  have near : I ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have inside : ∀ᵐ z ∂volume.restrict K, z ∈ K := ae_restrict_mem compact.measurableSet
  have result := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict K) (F := F) (F' := D) (bound := fun _ => bound)
    near (Eventually.of_forall fun t => (continuousF t).aestronglyMeasurable compact.measurableSet)
    ((continuousF 0).integrableOn_compact compact) (base.aestronglyMeasurable compact.measurableSet)
    (inside.mono fun z hz t ht => bounded (t,z) ⟨ht,hz⟩)
    (integrableOn_const compact.measure_lt_top.ne)
    (Eventually.of_forall fun z t _ => derivative t z)
  simpa only [D, F, first, second, zero_mul, add_zero] using result.2

variable {f η : Point 2 → ℝ} {G : Set (Point 2)}

private def graphFlux (f : Point 2 → ℝ) (i : Fin 2) (x : Point 2) :=
  graphSlope f i x / areaDensity (graphSlope f 0 x) (graphSlope f 1 x)

private theorem slopeSmooth {x : Point 2} (smooth : ContDiffAt ℝ 2 f x) (i : Fin 2) :
    ContDiffAt ℝ 1 (graphSlope f i) x :=
  (smooth.fderiv_right (by norm_num)).clm_apply contDiffAt_const

private theorem fluxSmooth {x : Point 2} (smooth : ContDiffAt ℝ 2 f x) (i : Fin 2) :
    ContDiffAt ℝ 1 (graphFlux f i) x := by
  have density : ContDiffAt ℝ 1
      (fun z => areaDensity (graphSlope f 0 z) (graphSlope f 1 z)) x := by
    apply ((contDiffAt_const.add ((slopeSmooth smooth 0).pow 2)).add
      ((slopeSmooth smooth 1).pow 2)).sqrt
    dsimp
    positivity
  exact (slopeSmooth smooth i).div density (densityPositive _ _).ne'

private theorem firstVariation (openG : IsOpen G) (smooth : ContDiffOn ℝ 2 f G)
    (least : minimizesGraphArea f G) (test : ContDiff ℝ ∞ η)
    (compact : HasCompactSupport η) (inside : tsupport η ⊆ G) :
    (∫ z in tsupport η, graphFlux f 0 z * graphSlope η 0 z +
      graphFlux f 1 z * graphSlope η 1 z) = 0 := by
  have regular (z) (hz : z ∈ tsupport η) := smooth.contDiffAt (openG.mem_nhds (inside hz))
  have testSmooth : ContDiff ℝ 2 η := contDiff_infty.mp test 2
  have slopes (i) : ContinuousOn (graphSlope f i) (tsupport η) :=
    fun z hz => (slopeSmooth (regular z hz) i).continuousAt.continuousWithinAt
  have variations (i) : ContinuousOn (graphSlope η i) (tsupport η) :=
    fun _ _ => (slopeSmooth testSmooth.contDiffAt i).continuousAt.continuousWithinAt
  have derivative := areaDerivative compact (slopes 0) (slopes 1) (variations 0) (variations 1)
  apply (least η test compact inside).hasDerivAt_eq_zero
  apply derivative.congr_of_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  apply setIntegral_congr_fun (isClosed_tsupport η).measurableSet
  intro z hz
  have sum := ((regular z hz).differentiableAt (by norm_num)).hasFDerivAt.add
    ((test.differentiable (by simp) z).hasFDerivAt.const_smul t)
  dsimp only [graphSlope]
  rw [sum.fderiv]
  rfl

-- The integrands in integration by parts vanish off the compact support.
-- Only the slopes on that compact set need to be continuous.
private theorem compactProduct {a b : Point 2 → ℝ} {K : Set (Point 2)}
    (compact : IsCompact K) (ha : ContinuousOn a K) (hb : ContinuousOn b K)
    (support : tsupport b ⊆ K) : Integrable (fun z => a z * b z) := by
  apply (integrableOn_iff_integrable_of_support_subset
    (show Function.support (fun z => a z * b z) ⊆ K from
      fun z hz => support (subset_tsupport b (right_ne_zero_of_mul hz)))).mp
  exact (ha.mul hb).integrableOn_compact compact

private theorem fluxByParts (openG : IsOpen G) (smooth : ContDiffOn ℝ 2 f G)
    (test : ContDiff ℝ ∞ η) (compact : HasCompactSupport η) (inside : tsupport η ⊆ G)
    (i : Fin 2) :
    Integrable (fun z => graphFlux f i z * graphSlope η i z) ∧
    Integrable (fun z => graphSlope (graphFlux f i) i z * η z) ∧
    (∫ z, graphFlux f i z * graphSlope η i z) =
      - ∫ z, graphSlope (graphFlux f i) i z * η z := by
  have flux (z) (hz : z ∈ tsupport η) :=
    fluxSmooth (smooth.contDiffAt (openG.mem_nhds (inside hz))) i
  have continuousFlux : ContinuousOn (graphFlux f i) (tsupport η) :=
    fun z hz => (flux z hz).continuousAt.continuousWithinAt
  have continuousSlope : ContinuousOn (graphSlope (graphFlux f i) i) (tsupport η) :=
    fun z hz => (((flux z hz).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  have continuousTest : ContinuousOn (graphSlope η i) (tsupport η) :=
    fun _ _ => (slopeSmooth (contDiff_infty.mp test 2).contDiffAt i).continuousAt.continuousWithinAt
  have left := compactProduct compact continuousFlux continuousTest
    (tsupport_fderiv_apply_subset ℝ (p447_l32 i))
  have right := compactProduct compact continuousSlope test.continuous.continuousOn Subset.rfl
  have pair := compactProduct compact continuousFlux test.continuous.continuousOn Subset.rfl
  exact ⟨left, right, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (v := p447_l32 i) right left pair (fun z hz => (flux z hz).differentiableAt one_ne_zero)
    (fun z _ => test.differentiable (by simp) z)⟩

private theorem zeroDivergence (openG : IsOpen G) (smooth : ContDiffOn ℝ 2 f G)
    (least : minimizesGraphArea f G) (x : Point 2) (inside : x ∈ G) :
    graphSlope (graphFlux f 0) 0 x + graphSlope (graphFlux f 1) 1 x = 0 := by
  let divergence := fun z => graphSlope (graphFlux f 0) 0 z + graphSlope (graphFlux f 1) 1 z
  have component (i) : ContinuousOn (graphSlope (graphFlux f i) i) G := by
    intro z hz
    have flux := fluxSmooth (smooth.contDiffAt (openG.mem_nhds hz)) i
    exact ((flux.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).continuousWithinAt
  have continuous : ContinuousOn divergence G := (component 0).add (component 1)
  have almost : ∀ᵐ z ∂volume, z ∈ G → divergence z = 0 := by
    apply openG.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (continuous.locallyIntegrableOn openG.measurableSet)
    intro η test compact supported
    have variation := firstVariation openG smooth least test compact supported
    obtain ⟨leftX, rightX, partsX⟩ := fluxByParts openG smooth test compact supported 0
    obtain ⟨leftY, rightY, partsY⟩ := fluxByParts openG smooth test compact supported 1
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_add leftX leftY, partsX,
      partsY, ← neg_add, neg_eq_zero, ← integral_add rightX rightY] at variation
    · simpa only [divergence, smul_eq_mul, mul_comm (η _), add_mul] using variation
    · intro z outside
      simp [graphSlope, fderiv_of_notMem_tsupport ℝ outside]
  exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' openG.measurableSet).mpr almost)
    openG continuous continuousOn_const inside

-- Compute one diagonal derivative of the flux in terms of the slopes and
-- their directional derivatives. The common denominator is the cube of
-- the positive graph area density.
private theorem fluxDerivative {x : Point 2} (smooth : ContDiffAt ℝ 2 f x) (i : Fin 2) :
    let a := graphSlope f 0 x
    let b := graphSlope f 1 x
    let H := fderiv ℝ (fderiv ℝ f) x
    let e := p447_l32 (m := 2) i
    graphSlope (graphFlux f i) i x * areaDensity a b ^ 3 =
      H e e * (1 + a^2 + b^2) -
        graphSlope f i x * (a * H e (p447_l32 0) + b * H e (p447_l32 1)) := by
  intro a b H e
  let r := areaDensity a b
  have positive : 0 < r := densityPositive a b
  have second := (smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have slope (j) : HasDerivAt (fun t : ℝ => graphSlope f j (x + t • e))
      (H e (p447_l32 j)) 0 := by
    have derivative := second.hasFDerivAt.clm_apply (hasFDerivAt_const (p447_l32 j) x)
    have line := (derivative.hasLineDerivAt e)
    simpa [graphSlope, HasLineDerivAt, H] using line
  have density : HasDerivAt (fun t : ℝ => areaDensity (graphSlope f 0 (x + t • e))
      (graphSlope f 1 (x + t • e)))
      ((a * H e (p447_l32 0) + b * H e (p447_l32 1)) / r) 0 := by
    have sum := ((slope 0).pow 2).const_add 1 |>.add ((slope 1).pow 2)
    have derivative := sum.sqrt (by simp only [Pi.add_apply, Pi.pow_apply]; positivity)
    convert! derivative using 1
    simp [a, b, r, areaDensity]
    ring
  have line : HasLineDerivAt ℝ (graphFlux f i)
      ((H e e * r - graphSlope f i x *
        ((a * H e (p447_l32 0) + b * H e (p447_l32 1)) / r)) / r^2) x e := by
    have derivative := (slope i).div density
      (by simp only [zero_smul, add_zero]; exact positive.ne')
    simpa only [zero_smul, add_zero] using! derivative
  have derivative := (fluxSmooth smooth i).differentiableAt one_ne_zero
  have value := (derivative.hasFDerivAt.hasLineDerivAt e).lineDeriv.symm.trans line.lineDeriv
  have square : r^2 = 1 + a^2 + b^2 := Real.sq_sqrt (by positivity)
  change fderiv ℝ (graphFlux f i) x e * r ^ 3 = _
  rw [value, ← square]
  field_simp

-- Supplied derivation of the minimal surface equation used in part (g).
-- The two mixed partials coincide for a C² graph.
theorem p515_l104 (openG : IsOpen G) (smooth : ContDiffOn ℝ 2 f G)
    (least : minimizesGraphArea f G) (x : Point 2) (inside : x ∈ G) :
    let a := graphSlope f 0 x
    let b := graphSlope f 1 x
    let H := p515_l51 f x
    (1 + b^2) * H 0 0 - 2*a*b*H 0 1 + (1 + a^2) * H 1 1 = 0 := by
  intro a b H
  have atX := smooth.contDiffAt (openG.mem_nhds inside)
  have entry (i j) : H i j = fderiv ℝ (fderiv ℝ f) x (p447_l32 i) (p447_l32 j) :=
    cartesianHessianEntry atX i j
  have mixed : H 1 0 = H 0 1 := by
    rw [entry, entry]
    exact atX.isSymmSndFDerivAt (by simp) _ _
  have horizontal := fluxDerivative atX 0
  have vertical := fluxDerivative atX 1
  dsimp only at horizontal vertical
  rw [← entry, ← entry] at horizontal
  rw [← entry, ← entry, mixed] at vertical
  have divergence := zeroDivergence openG smooth least x inside
  have cleared := congrArg (fun q => q * areaDensity a b ^ 3) divergence
  dsimp only [a, b] at cleared
  rw [add_mul, horizontal, vertical, zero_mul] at cleared
  unfold a b
  linarith

abbrev MinimalGraphEquation := @p515_l104

end GraphArea

-- 515:123-136 For nonzero AC−B², the inverse Hessian converts the nonlinear equation to the stated linear equation in slope variables.
theorem exercise_8_5_2_g (x y A B C : ℝ) (h : A*C-B^2≠0) : let d := A*C-B^2
    (1+y^2)*A-2*x*y*B+(1+x^2)*C = 0 ↔ (1+y^2)*(A/d)+2*x*y*(-B/d)+(1+x^2)*(C/d)=0 := by
  intro d; unfold d; field_simp; constructor <;> intro <;> linarith

-- 516:4-31 Expanding the time derivative of momentum along (t,x,v) yields Lᵥₜ+Lᵥₓv+Lᵥᵥa.
theorem exercise_8_5_3_a (P : ℝ × ℝ × ℝ → ℝ) (x v : ℝ → ℝ) (t a : ℝ) (h : HasDerivAt x (v t) t) (k : HasDerivAt v a t)
    (d : DifferentiableAt ℝ P (t,x t,v t)) : let D := fderiv ℝ P (t,x t,v t)
    HasDerivAt (fun u => P (u,x u,v u)) (D (1,0,0)+D (0,1,0)*v t+D (0,0,1)*a) t := by
  intro D; convert! d.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (h.prodMk k)) using 1
  rw [mul_comm _ (v t),mul_comm _ a,← smul_eq_mul,← smul_eq_mul,← map_smul,← map_smul,← map_add,← map_add];simp [D]

-- 516:32-517:11 With time fixed, solve the momentum equation for the velocity at a regular Legendre point.
theorem p516_l32 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : E × E → E) (x v : E) (c : ContDiffAt ℝ 1 P (x,v)) (k : (dy P (x,v)).IsInvertible) :
    ∃ V : E × E → E, V (x,P (x,v))=v ∧ ContDiffAt ℝ 1 V (x,P (x,v)) ∧
      ∀ᶠ z in 𝓝 (x,P (x,v)), P (z.1,V z)=z.2 := by
  let F := fun z : (E × E) × E => P (z.1.1,z.2)-z.1.2
  let z := ((x,P (x,v)),v)
  have u : ContDiffAt ℝ 1 F z := (c.comp z (contDiffAt_fst.fst.prodMk contDiffAt_snd)).sub contDiffAt_fst.snd
  have e : dy F z=dy P (x,v) := by
    have d := ((c.differentiableAt one_ne_zero).hasFDerivAt.comp z
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).fst.prodMk hasFDerivAt_snd)).sub (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).snd
    have fd : HasFDerivAt F _ z := d
    unfold dy;rw [fd.fderiv];apply ContinuousLinearMap.ext; intro y; simp [z]
  have i : (dy F z).IsInvertible := by rw [e]; exact k
  refine ⟨_,u.implicitFunction_apply_self one_ne_zero i,u.contDiffAt_implicitFunction one_ne_zero i,?_⟩
  filter_upwards [u.eventually_apply_implicitFunction one_ne_zero i] with y hy
  simpa [F,z,sub_eq_zero] using hy

-- 516:37-517:11 Differentiate the transformed height along arbitrary variations of position and momentum, including the induced velocity variation.
theorem p516_l37 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : E × E → ℝ) (x p v : ℝ → E) (X P V A : E) (t : ℝ)
    (u : HasDerivAt x X t) (d : HasDerivAt p P t) (w : HasDerivAt v V t)
    (h : DifferentiableAt ℝ L (x t,v t))
    (r : ∀ a b, fderiv ℝ L (x t,v t) (a,b) = ⟪A,a⟫ + ⟪p t,b⟫) :
    HasDerivAt (fun s => ⟪p s,v s⟫ - L (x s,v s)) (-⟪A,X⟫+⟪v t,P⟫) t := by
  convert! (d.inner ℝ w).sub (h.hasFDerivAt.comp_hasDerivAt t (u.prodMk w)) using 1
  rw [r,real_inner_comm P];ring

-- 516:32-47 At fixed time, the coefficients of dH are −Lₓ and v since p=Lᵥ. Thus the Euler equations and Hamilton equations coincide.
theorem exercise_8_5_3_b (p v Lx Lv X P V : ℝ) (e : p=Lv) :
    v*P+p*V-(Lx*X+Lv*V)= -Lx*X+v*P ∧ ∀ x' p' : ℝ, (p'=Lx ∧ x'=v ↔ p'= -(-Lx) ∧ x'=v) := by
  subst p; exact ⟨by ring,by simp⟩

-- 516:48-517:11 The velocity terms cancel in every coordinate of the partial Legendre transform, giving dH=−ṗ·dx+ẋ·dp.
theorem exercise_8_5_3_c (p v Lx Lv X P V x' p' : Fin m → ℝ) (e : p=Lv) (a : x'=v) (b : p'=Lx) :
    (∑ i, (v i*P i+p i*V i))-(∑ i, (Lx i*X i+Lv i*V i)) = ∑ i, (-p' i*X i+x' i*P i) := by
  rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intros; rw [a,b,e]; ring

abbrev ImplicitTangent := @exercise_8_5_1_a
abbrev InflectionCondition := @exercise_8_5_1_b
abbrev LevelCurvature := @exercise_8_5_1_c
abbrev DualHeight := @p514_l23
abbrev DualTangent := @exercise_8_5_2_a
abbrev LocalDualCoordinates := @exercise_8_5_2_b
abbrev DualConvexity := @exercise_8_5_2_c
abbrev DualDifferential := @exercise_8_5_2_d
abbrev SymmetricLegendrePair := @exercise_8_5_2_e
abbrev MismatchedDualEntry := @p515_l39_obstruction
abbrev HessianMatrix := @p515_l51
abbrev HessianProductIdentity := @p515_l54
abbrev ReciprocalHessians := @exercise_8_5_2_f
abbrev MinimalSurfaceDual := @exercise_8_5_2_g
abbrev EulerLagrangeExpansion := @exercise_8_5_3_a
abbrev LocalMomentumInverse := @p516_l32
abbrev PartialDualVariations := @p516_l37
abbrev ScalarHamilton := @exercise_8_5_3_b
abbrev VectorHamilton := @exercise_8_5_3_c

end
end Zorich.MathematicalAnalysis1.Chapter08
