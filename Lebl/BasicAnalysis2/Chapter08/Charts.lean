import Lebl.BasicAnalysis2.Chapter08.Inverse
import Lebl.BasicAnalysis2.Chapter08.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter08
open Set Filter Function Real Metric
open scoped Topology Matrix ContDiff
variable {n : ℕ}

theorem planeEta (z : E 2) : plane (z 0) (z 1) = z := by
  ext i; fin_cases i <;> simp [plane]

theorem opRegular (A : Mat n n) (h : A.det ≠ 0) : (op A).IsInvertible := by
  have hu : IsUnit A.toEuclideanLin.det := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin]
    exact isUnit_iff_ne_zero.mpr h
  refine ⟨(LinearMap.equivOfIsUnitDet hu).toContinuousLinearEquiv,?_⟩
  ext x : 1
  exact LinearMap.equivOfIsUnitDet_apply hu x

theorem p051_l11 (A : E n →L[ℝ] E n) : A.IsInvertible ↔ A.det ≠ 0 := by
  constructor
  · rintro ⟨B,rfl⟩
    exact B.toLinearEquiv.isUnit_det'.ne_zero
  intro h
  have e : IsUnit A.toLinearMap.det := isUnit_iff_ne_zero.mpr h
  refine ⟨(LinearMap.equivOfIsUnitDet e).toContinuousLinearEquiv,?_⟩
  ext x : 1
  exact LinearMap.equivOfIsUnitDet_apply e x
abbrev JacobianCriterion := @p051_l11 -- 51:10-12 A square continuous linear map is invertible exactly when its determinant does not vanish.

theorem p057_l08 {m : ℕ} {f : E n × E m → E m} {p : E n} {q : E m}
    (h : DifferentiableAt ℝ f (p,q)) :
    (fderiv ℝ f (p,q) ∘L .inr ℝ (E n) (E m)).IsInvertible ↔
      (Matrix.of fun i j => part (fun y => f (p,y) i) q j).det ≠ 0 := by
  have d : HasFDerivAt (fun y => f (p,y))
      (fderiv ℝ f (p,q) ∘L .inr ℝ (E n) (E m)) q :=
    h.hasFDerivAt.comp q (hasFDerivAt_prodMk_right p q)
  have e := (p042_l74 d.differentiableAt).trans d.fderiv
  rw [← e, p051_l11]
  change (Matrix.toEuclideanLin (Matrix.of fun i j => part (fun y => f (p,y) i) q j)).det ≠ 0 ↔ _
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
abbrev ImplicitPartialMatrix := @p057_l08 -- 57:8-42 Holding the parameters fixed identifies the unknown block with the matrix of component partials.

def pinch (z : E 2) := plane (z 0) (z 0*z 1)
theorem example_8_5_3 : range pinch = {y : E 2 | y 0 = 0 → y 1 = 0} ∧
    (∀ z, pinch z = 0 ↔ z 0 = 0) ∧ InjOn pinch {x | x 0 ≠ 0} ∧
    ¬ IsOpen (range pinch) ∧ ¬ IsClosed (range pinch) ∧
    ∀ z : E 2, HasFDerivAt pinch (op !![1,0;z 1,z 0]) z ∧
      ((op !![1,0;z 1,z 0]).IsInvertible ↔ z 0 ≠ 0) := by
  have e : range pinch = {y : E 2 | y 0 = 0 → y 1 = 0} := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩; simp [pinch,plane]; tauto
    intro h
    refine ⟨plane (y 0) (y 1/y 0),?_⟩
    by_cases hy : y 0 = 0
    · ext i; fin_cases i <;> simp [pinch,plane,hy,h hy]
    · ext i; fin_cases i <;> simp [pinch,plane,hy] <;> field_simp
  refine ⟨e,?_,?_,?_,?_,?_⟩
  · intro z
    exact ⟨fun h => congrArg (fun u : E 2 => u 0) h,fun h => by ext i; fin_cases i <;> simp [pinch,plane,h]⟩
  · intro z hz w _ h
    have a := congrArg (fun u : E 2 => u 0) h
    change z 0 = w 0 at a
    have b : z 0*z 1 = w 0*w 1 := by exact congrArg (fun u : E 2 => u 1) h
    rw [← a] at b
    ext i; fin_cases i; exact a; exact mul_left_cancel₀ hz b
  · intro ho
    rw [e] at ho
    have c : Continuous (fun t : ℝ => plane 0 t) := continuousPlane continuous_const continuous_id
    have q := (c.tendsto 0).eventually (ho.mem_nhds (show plane 0 0 ∈ _ by simp [plane]))
    obtain ⟨t,ht,h⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and (q.filter_mono (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ)))).exists
    exact ht (h rfl)
  · intro hc
    rw [e] at hc
    have c : Continuous (fun t : ℝ => plane t 1) := continuousPlane continuous_id continuous_const
    have q := hc.mem_of_tendsto ((c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ)))
      (by filter_upwards [self_mem_nhdsWithin] with t ht; exact fun h => False.elim (ht h))
    exact one_ne_zero (q rfl)
  · intro z
    constructor
    · apply vectorDerivative.mpr
      intro i
      have x : HasFDerivAt (fun u : E 2 => u 0) (coord 0) z := (coord 0).hasFDerivAt
      have y : HasFDerivAt (fun u : E 2 => u 1) (coord 1) z := (coord 1).hasFDerivAt
      fin_cases i
      · convert! x using 1; ext v; simp [p025_l44,coord,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail]
      · convert! x.mul y using 1; ext v; simp [p025_l44,coord,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail]; ring
    · rw [p051_l11]
      change (Matrix.toEuclideanLin !![1,0;z 1,z 0]).det ≠ 0 ↔ z 0 ≠ 0
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin]
      simp [Matrix.det_fin_two]
abbrev PinchedPlane := example_8_5_3 -- 54:13-25 Collapsing the vertical axis destroys openness and closedness; elsewhere the map is injective with regular derivative.

private theorem cubeOnto : Surjective (fun t : ℝ => t^3) := by
  intro y
  let r := |y|+1
  have h : 1 ≤ r := by unfold r; linarith [abs_nonneg y]
  have e := pow_le_pow_right₀ h (show 1 ≤ 3 by decide)
  rw [pow_one] at e
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (show -r ≤ r by linarith)
    (show ContinuousOn (fun x : ℝ => x^3) (Icc (-r) r) by fun_prop)
    (show y ∈ Icc ((-r)^3) (r^3) by
      rw [show (-r)^3 = -(r^3) by ring]
      constructor <;> unfold r at * <;> linarith [le_abs_self y,neg_le_abs y])
  exact ⟨x,hx⟩

theorem p054_l41 : ∃ e : ℝ ≃ₜ ℝ, (∀ t, e t = t^3) ∧ HasDerivAt e 0 0 ∧
    IsOpenMap e ∧ ¬DifferentiableAt ℝ e.symm 0 := by
  let e := (StrictMono.orderIsoOfSurjective _ (show StrictMono (fun t : ℝ => t^3) from
    (show Odd 3 by decide).strictMono_pow) cubeOnto).toHomeomorph
  have d : HasDerivAt e 0 0 := by
    change HasDerivAt (fun t : ℝ => t^3) 0 0
    simpa using! (hasDerivAt_id' (0:ℝ)).pow 3
  refine ⟨e,fun _ => rfl,d,e.isOpenMap,?_⟩
  intro h
  have e0 : e 0 = 0 := by change (0:ℝ)^3 = 0; norm_num
  have k := (show DifferentiableAt ℝ e.symm (e 0) by rwa [e0]).hasDerivAt.comp 0 d
  rw [show e.symm ∘ e = id by ext; simp] at k
  simpa using k.unique (hasDerivAt_id (0:ℝ))
abbrev CubicHomeomorphism := p054_l41 -- 54:41-44 Cubing is a homeomorphism whose inverse cannot be differentiable at its critical value.

def p054_l45 (n : ℕ) : Prop :=
  ∀ F : E n → E n, (∀ i, ∃ (m : ℕ) (a : Fin m → ℝ) (k : Fin m → Fin n → ℕ),
      ∀ x, F x i = polynomialValue a k x) →
    (∃ c : ℝ, c ≠ 0 ∧ ∀ x, Jacobian F x = c) →
    ∃ G : E n → E n, LeftInverse G F ∧ RightInverse G F ∧
      ∀ i, ∃ (m : ℕ) (a : Fin m → ℝ) (k : Fin m → Fin n → ℕ), ∀ x, G x i = polynomialValue a k x
abbrev PolynomialInverseQuestion := p054_l45 -- 54:45-49 Formulate the global polynomial inverse conjecture as a proposition, not a theorem.

theorem p054_l48 (F : E n → E n) (p : E n)
    (h : ∀ i, ∃ (m : ℕ) (a : Fin m → ℝ) (k : Fin m → Fin n → ℕ),
      ∀ x, F x i = polynomialValue a k x) (d : Jacobian F p ≠ 0) :
    ∃ (V W : Set (E n)) (G : E n → E n), IsOpen V ∧ IsOpen W ∧ p ∈ V ∧
      F '' V = W ∧ LeftInvOn G F V ∧ RightInvOn G F W ∧ ContDiffOn ℝ 1 G W := by
  have c : ContDiff ℝ 1 F := by
    rw [contDiff_piLp]
    intro i
    obtain ⟨m,a,k,e⟩ := h i
    simp_rw [e]
    exact corollary_8_4_7 a k
  obtain ⟨A,hA⟩ := (p051_l11 (fderiv ℝ F p)).mpr d
  have der : HasFDerivAt F A.toContinuousLinearMap p := by
    rw [hA]; exact (c.differentiable one_ne_zero p).hasFDerivAt
  obtain ⟨V,W,G,v,w,pv,_,i,_,l,r,s,_⟩ :=
    theorem_8_5_1 isOpen_univ (mem_univ p) c.contDiffOn A der
  exact ⟨V,W,G,v,w,pv,i,l,r,s⟩
abbrev LocalPolynomialInverse := @p054_l48 -- 54:46-49 Nonsingularity at one point guarantees a local smooth inverse, not a polynomial global inverse.

theorem exercise_8_5_1_a {x y : ℝ} (hx : |x| < 1) (hy : 0 < y) :
    x^2+y^2 = 1 ↔ y = √(1-x^2) := by
  have e : 0 < 1-x^2 := by nlinarith [sq_abs x,abs_nonneg x]
  constructor
  · intro h; rw [show 1-x^2 = y^2 by linarith,sqrt_sq hy.le]
  · intro h; rw [h,sq_sqrt e.le]; ring
abbrev NorthernBranch := @exercise_8_5_1_a -- 58:5-11 Solve on the positive-height neighborhood of the north pole.
theorem exercise_8_5_1_b {x y : ℝ} (hx : |x| < 1) (hy : y < 0) :
    x^2+y^2 = 1 ↔ y = -√(1-x^2) := by
  simpa [neg_eq_iff_eq_neg] using exercise_8_5_1_a hx (neg_pos.mpr hy)
abbrev SouthernBranch := @exercise_8_5_1_b -- 58:12-12 Select the negative square root on the lower arc.
theorem exercise_8_5_1_c {x y : ℝ} (hy : |y| < 1) (hx : x < 0) :
    x^2+y^2 = 1 ↔ x = -√(1-y^2) := by rw [add_comm]; exact exercise_8_5_1_b hy hx
abbrev WesternBranch := @exercise_8_5_1_c -- 58:13-13 Solve instead for the negative horizontal coordinate.

theorem p055_l03 (x y : ℝ) (h : x^2+y^2 = 1) (hy : y ≠ 0) :
    HasDerivAt (fun t : ℝ => x^2+t^2-1) (2*y) y ∧
    ∃ g : ℝ → ℝ, ContDiffAt ℝ 1 g x ∧ g x = y ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 (x,y), z.1^2+z.2^2 = 1 ↔ z.2 = g z.1 := by
  have hx : |x| < 1 := by nlinarith [sq_abs x,sq_pos_of_ne_zero hy,abs_nonneg x]
  have s : ContDiffAt ℝ 1 (fun t : ℝ => √(1-t^2)) x :=
    (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (by simp only [id_eq]; nlinarith [sq_pos_of_ne_zero hy])
  have a : ∀ᶠ z : ℝ × ℝ in 𝓝 (x,y), |z.1| < 1 :=
    (continuous_fst.abs.tendsto (x,y)).eventually (gt_mem_nhds hx)
  refine ⟨by simpa using (((hasDerivAt_id' y).pow 2).const_add (x^2)).sub_const 1,?_⟩
  rcases lt_or_gt_of_ne hy with l|l
  · refine ⟨_,s.neg,((exercise_8_5_1_b hx l).mp h).symm,?_⟩
    filter_upwards [a,(continuous_snd.tendsto (x,y)).eventually (gt_mem_nhds l)] with z hz hy'
    exact exercise_8_5_1_b hz hy'
  · refine ⟨_,s,((exercise_8_5_1_a hx l).mp h).symm,?_⟩
    filter_upwards [a,(continuous_snd.tendsto (x,y)).eventually (lt_mem_nhds l)] with z hz hy'
    exact exercise_8_5_1_a hz hy'
abbrev NonverticalCircleGraph := p055_l03 -- 55:3-6 Away from vertical tangencies the sign of the second coordinate selects a smooth local graph.

theorem exercise_8_5_2_a (φ : ℝ → ℝ) : Bijective (shear φ) := by
  have l (ψ : ℝ → ℝ) : LeftInverse (shear (-ψ)) (shear ψ) := by
    intro z; ext i; fin_cases i <;> simp [shear,plane]
  exact ⟨(l φ).injective,by simpa using (l (-φ)).surjective⟩
abbrev ShearBijection := exercise_8_5_2_a -- 58:14-16 Subtracting the shift is an inverse with no regularity assumption.
theorem exercise_8_5_2_b (φ : ℝ → ℝ) (c : ContDiff ℝ 1 φ) (z : E 2) :
    HasFDerivAt (shear φ) (op !![1,0;deriv φ (z 0),1]) z :=
  exercise_8_3_13 φ (c.differentiable one_ne_zero) z
abbrev SmoothShearMatrix := exercise_8_5_2_b -- 58:17-17 Use the coordinate formula from the earlier shear calculation.
theorem exercise_8_5_2_c (a : ℝ) :
    LeftInverse (op !![1,0;-a,1]) (op !![1,0;a,1]) ∧ RightInverse (op !![1,0;-a,1]) (op !![1,0;a,1]) := by
  constructor <;> intro v <;> ext i <;> fin_cases i <;> simp [p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail] <;> ring
abbrev InverseShearMatrix := exercise_8_5_2_c -- 58:18-18 Negate the variable lower-left entry for a two-sided inverse.

def cubes (x : E n) : E n := WithLp.toLp 2 fun i => (x i)^3
theorem exercise_8_5_4 (n : ℕ) : Bijective (cubes (n := n)) ∧ ContDiff ℝ 1 (cubes (n := n)) ∧
    HasFDerivAt (cubes (n := n)) (0 : E n →L[ℝ] E n) 0 := by
  refine ⟨⟨?_,?_⟩,(contDiff_piLp 2).mpr (fun i => (coord i).contDiff.pow 3),vectorDerivative.mpr ?_⟩
  · intro x y h
    ext i
    exact (show Odd 3 by decide).pow_injective (congrArg (fun z : E n => z i) h)
  · intro y
    choose g hg using cubeOnto
    refine ⟨WithLp.toLp 2 (fun i => g (y i)),?_⟩
    ext i; exact hg _
  · intro i
    simpa [cubes] using ((coord i).hasFDerivAt (x := (0:E n))).pow 3
abbrev CoordinateCubes := exercise_8_5_4 -- 58:35-36 Cube every coordinate independently to obtain a smooth bijection with zero derivative at zero.

def disc (p : E 2) := p 0 ^ 2-4*p 1
def rootPlus (p : E 2) := (-p 0+√(disc p))/2
def rootMinus (p : E 2) := (-p 0-√(disc p))/2
theorem exercise_8_5_5 (p : E 2) (h : disc p ≠ 0) (k : ∃ z, z^2+p 0*z+p 1 = 0) :
    p ∈ {q | 0 < disc q} ∧ IsOpen {q | 0 < disc q} ∧
    ContDiffOn ℝ 1 rootPlus {q | 0 < disc q} ∧ ContDiffOn ℝ 1 rootMinus {q | 0 < disc q} ∧
    ∀ q : E 2, 0 < disc q → rootMinus q < rootPlus q ∧
      ∀ z, z^2+q 0*z+q 1 = 0 ↔ z = rootMinus q ∨ z = rootPlus q := by
  obtain ⟨z,hz⟩ := k
  have c : ContDiff ℝ 1 disc := by unfold disc; fun_prop
  have cs : ContDiffOn ℝ 1 (fun q => √(disc q)) {q | 0 < disc q} :=
    c.contDiffOn.sqrt fun _ hq => ne_of_gt hq
  refine ⟨lt_of_le_of_ne (by unfold disc; nlinarith [sq_nonneg (2*z+p 0)]) h.symm,
    isOpen_lt continuous_const c.continuous,?_,?_,fun q hq => ?_⟩
  · unfold rootPlus; exact ((coord 0).contDiff.contDiffOn.neg.add cs).div_const _
  · unfold rootMinus; exact ((coord 0).contDiff.contDiffOn.neg.sub cs).div_const _
  constructor
  · unfold rootMinus rootPlus; linarith [sqrt_pos.mpr hq]
  intro r
  have e : r^2+q 0*r+q 1 = (r-rootMinus q)*(r-rootPlus q) := by
    have a := sq_sqrt hq.le
    unfold rootMinus rootPlus disc at *
    nlinarith
  rw [e,mul_eq_zero,sub_eq_zero,sub_eq_zero]
abbrev QuadraticDiscriminant := exercise_8_5_5 -- 58:37-40 Existence of a root and nonzero discriminant force the open two-branch regime.

theorem p058_l39 {p : E 2} (h : disc p ≠ 0) (g : E 2 → ℝ) (c : ContinuousAt g p)
    (s : ∀ᶠ q in 𝓝 p, g q ^ 2 + q 0 * g q + q 1 = 0) :
    g =ᶠ[𝓝 p] rootMinus ∨ g =ᶠ[𝓝 p] rootPlus := by
  obtain ⟨hp,o,a,b,k⟩ := exercise_8_5_5 p h ⟨g p,s.self_of_nhds⟩
  have v := o.mem_nhds hp
  have u := (k p hp).1
  rcases ((k p hp).2 _).mp s.self_of_nhds with e|e
  · left
    have t := (c.eventually_lt (a.continuousOn.continuousAt v) (e.symm ▸ u))
    filter_upwards [s,v,t] with q eq hq lt
    exact (((k q hq).2 _).mp eq).resolve_right lt.ne
  · right
    have t := (b.continuousOn.continuousAt v).eventually_lt c (e.symm ▸ u)
    filter_upwards [s,v,t] with q eq hq lt
    exact (((k q hq).2 _).mp eq).resolve_left lt.ne'
abbrev OnlyTwoRootGerms := @p058_l39 -- 58:38-40 A continuous solution cannot switch branches locally where the roots are separated.

def joint (p : ℝ × E 2) := plane (p.1^2+p.2 0^2-(p.2 1+1)^3+1)
    (exp p.1+exp (p.2 0)+exp (p.2 1)-3)

theorem p057_l46 (p h : ℝ × E 2) : fderiv ℝ joint p h =
    plane (2*p.1*h.1+2*p.2 0*h.2 0-3*(p.2 1+1)^2*h.2 1)
      (exp p.1*h.1+exp (p.2 0)*h.2 0+exp (p.2 1)*h.2 1) := by
  have x := (ContinuousLinearMap.fst ℝ ℝ (E 2)).hasFDerivAt (x := p)
  have t := (ContinuousLinearMap.snd ℝ ℝ (E 2)).hasFDerivAt (x := p)
  have y := (coord 0).hasFDerivAt.comp p t
  have z := (coord 1).hasFDerivAt.comp p t
  have d : DifferentiableAt ℝ joint p := by
    have c : ContDiff ℝ 1 joint := by
      rw [contDiff_piLp]; intro i; fin_cases i <;> simp [joint,plane] <;> fun_prop
    exact c.differentiable one_ne_zero p
  have a := (((x.pow 2).add (y.pow 2)).sub ((z.add_const 1).pow 3)).add_const 1
  have b := ((x.exp.add y.exp).add z.exp).sub_const 3
  ext i; fin_cases i
  · have e := congrArg (fun L : (ℝ × E 2) →L[ℝ] ℝ => L h) ((vectorDerivative.mp d.hasFDerivAt 0).unique a)
    simpa [coord,plane,mul_assoc,mul_comm,mul_left_comm] using e
  · have e := congrArg (fun L : (ℝ × E 2) →L[ℝ] ℝ => L h) ((vectorDerivative.mp d.hasFDerivAt 1).unique b)
    simpa [coord,plane,mul_comm] using e
abbrev JointDifferential := p057_l46 -- 57:43-57 Differentiate the polynomial and exponential constraints in the three coordinate directions.

theorem example_8_5_7 :
    ∃ g : ℝ → E 2, g 0 = 0 ∧ ContDiffAt ℝ 1 g 0 ∧
      ∀ᶠ p : ℝ × E 2 in 𝓝 (0,0), joint p = 0 ↔ g p.1 = p.2 := by
  have c : ContDiff ℝ 1 joint := by
    rw [contDiff_piLp]; intro i; fin_cases i <;> simp [joint,plane] <;> fun_prop
  have e : joint (0,0) = 0 := by ext i; fin_cases i <;> norm_num [joint,plane]
  have j : fderiv ℝ joint (0,0) ∘L .inr ℝ ℝ (E 2) = op !![0,-3;1,1] := by
    ext v i; fin_cases i <;> simp [p057_l46,plane,p025_l44,Fin.sum_univ_two,Matrix.vecHead,Matrix.vecTail] <;> ring
  have b := opRegular (!![0,-3;1,1] : Mat 2 2) (by norm_num [Matrix.det_fin_two])
  rw [← j] at b
  have h := c.contDiffAt (x := ((0:ℝ),(0:E 2)))
  refine ⟨h.implicitFunction one_ne_zero b,h.implicitFunction_apply_self one_ne_zero b,
    h.contDiffAt_implicitFunction one_ne_zero b,?_⟩
  simpa only [e] using h.eventually_apply_eq_iff_implicitFunction one_ne_zero b
abbrev SmoothConstraintCurve := example_8_5_7 -- 57:43-78 The last two columns have determinant three, giving the unique local curve over the first input.

end Lebl.BasicAnalysis2.Chapter08
