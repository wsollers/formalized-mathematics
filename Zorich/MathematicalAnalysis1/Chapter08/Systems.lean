import Zorich.MathematicalAnalysis1.Chapter08.Implicit

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Metric ContinuousLinearMap
open scoped RealInnerProductSpace ContDiff
variable {m n p : ℕ} {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace E] [CompleteSpace V]

-- 506:50-507:64 Scalar dependent variable with m parameters; the differential formula in every direction includes each coordinate partial. Use the sup norm on the parameter tuple for boxes.
theorem proposition_8_5_2 {H : E × ℝ → ℝ} {q : E × ℝ} {S : Set (E × ℝ)} (h : S ∈ 𝓝 q) (c : ContDiffAt ℝ p H q)
    (hp : (p : ℕ∞ω) ≠ 0) (hz : H q=0) (hy : dy H q 1 ≠ 0) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ ball q.1 a ×ˢ ball q.2 b ⊆ S ∧ ∃ g : E → ℝ,
      MapsTo g (ball q.1 a) (ball q.2 b) ∧ ContDiffOn ℝ p g (ball q.1 a) ∧
      (∀ x ∈ ball q.1 a, ∀ y ∈ ball q.2 b, H (x,y) = 0 ↔ y = g x) ∧
      ∀ x ∈ ball q.1 a, ∀ v, fderiv ℝ g x v = -(dx H (x,g x) v)/dy H (x,g x) 1 := by
  obtain ⟨a,b,u,v,j,g,t,s,k,d⟩ := localBranch h c hp hz (scalarUnit _ hy)
  refine ⟨a,b,u,v,j,g,t,s,k,fun x hx w => ?_⟩
  obtain ⟨i,l⟩ := d x hx
  have n : dy H (x,g x) 1 ≠ 0 := fun e => one_ne_zero (i.injective (e.trans (map_zero _).symm))
  rw [l.fderiv,comp_apply,neg_apply,neg_div,neg_inj]; change (dy H (x,g x)).inverse (dx H (x,g x) w) = _; rw [i.inverse_apply_eq]
  conv_rhs => rw [← mul_one (_/_),← smul_eq_mul,map_smul,smul_eq_mul]
  field_simp <;> rfl

-- 507:65-508:5 At a regular coordinate, after permutation, the zero locus is a C¹ graph of codimension one, in particular a surface over two parameters in space.
theorem example_8_5_2 (H : E × ℝ → ℝ) (q : E × ℝ) (h : ContDiffAt ℝ 1 H q) (z : H q = 0) (u : dy H q 1 ≠ 0) :
    ∃ g : E → ℝ, g q.1=q.2 ∧ ContDiffAt ℝ 1 g q.1 ∧ ∀ᶠ t in 𝓝 q, H t = 0 ↔ t.2=g t.1 := by
  have i := scalarUnit _ u
  refine ⟨h.implicitFunction one_ne_zero i,h.implicitFunction_apply_self one_ne_zero i,
    h.contDiffAt_implicitFunction one_ne_zero i,?_⟩
  filter_upwards [h.eventually_apply_eq_iff_implicitFunction one_ne_zero i] with t ht
  exact (iff_of_eq (congrArg (H t = ·) z.symm)).trans (ht.trans eq_comm)

-- 508:6-42 Multiplying the tangent graph equation by the nonzero axial derivative gives the symmetric tangent equation in any dimension.
theorem p508_l06 (A B w : ℝ) (b : B ≠ 0) : w = -A/B ↔ A+B*w = 0 := by rw [eq_div_iff b]; constructor <;> intro <;> nlinarith

-- 508:43-54 Gradient annihilates every velocity of a curve in a fixed level.
theorem p508_l43 (H : Point m → ℝ) (c : ℝ → Point m) (v : Point m) (r : ℝ) (h : DifferentiableAt ℝ H (c 0))
    (d : HasDerivAt c v 0) (k : ∀ᶠ t in 𝓝 0, H (c t)=r) : ⟪gradient H (c 0),v⟫ = 0 := by
  rw [inner_gradient_left]
  exact (h.hasFDerivAt.comp_hasDerivAt 0 d).unique ((hasDerivAt_const (0:ℝ) r).congr_of_eventuallyEq k)

-- 508:55-509:4 For nonzero semiaxes the quadratic form is nonnegative and has only the origin on its zero level.
theorem p508_l55 (a b c x y z : ℝ) (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    0 ≤ x^2/a^2+y^2/b^2+z^2/c^2 ∧ (x^2/a^2+y^2/b^2+z^2/c^2 = 0 ↔ x=0 ∧ y=0 ∧ z=0) := by
  simp only [← div_pow]; refine ⟨by positivity,?_⟩
  constructor
  · intro h; have t : x/a=0 ∧ y/b=0 ∧ z/c=0 := by refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg (x/a),sq_nonneg (y/b),sq_nonneg (z/c)]
    simpa [div_eq_zero_iff,ha,hb,hc] using t
  · rintro ⟨rfl,rfl,rfl⟩; simp

-- 509:4-28 Differentiate the quadratic form on an arbitrary line and simplify its tangent kernel on the r-ellipsoid.
theorem p509_l04 (a b c x y z u v w r : ℝ) (h : x^2/a^2+y^2/b^2+z^2/c^2=r) :
    HasDerivAt (fun t : ℝ => (x+t*(u-x))^2/a^2+(y+t*(v-y))^2/b^2+(z+t*(w-z))^2/c^2)
      (2*(x*u/a^2+y*v/b^2+z*w/c^2-r)) 0 := by
  have d (s t k : ℝ) := ((((hasDerivAt_id' (0:ℝ)).mul_const (t-s)).const_add s).pow 2).div_const (k^2)
  convert! ((d x u a).add (d y v b)).add (d z w c) using 1; rw [← h]; ring

-- 509:30-59 Equivalent system on a product neighborhood, including the requirement that all selected roots lie in the dependent block.
def p509_l30 (F : E × V → V) (g : E → V) (A : Set E) (B : Set V) :=
  MapsTo g A B ∧ ∀ x ∈ A, ∀ y ∈ B, F (x,y)=0 ↔ y=g x

-- 509:60-86 Coordinatewise strict comparison against a vector of positive radii.
def p509_l60 (x r : Fin m → ℝ) := {y : Fin m → ℝ | ∀ i, |y i-x i| < r i}

-- 510:4-63 The graph derivative and two column blocks of the equation differential in output-row order.
def p510_l04 (F : E × V → V) (g : E → V) (x : E) := (fderiv ℝ g x,dx F (x,g x),dy F (x,g x))

-- 510:64-72 A square partial Jacobian over the reals is invertible precisely for nonzero determinant.
theorem p510_l64 (A : Matrix (Fin n) (Fin n) ℝ) : IsUnit A ↔ A.det ≠ 0 := by rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]

-- 510:74-116 Simultaneous system: centered product balls (boxes for finite sup-norm tuples) with Cᵖ solution, pointwise uniqueness and differential −Fᵧ⁻¹Fₓ throughout.
theorem theorem_8_5_1 {F : E × V → V} {q : E × V} {U : Set (E × V)} (h : U ∈ 𝓝 q) (c : ContDiffAt ℝ p F q)
    (hp : (p : ℕ∞ω) ≠ 0) (z : F q=0) (u : (dy F q).IsInvertible) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ ball q.1 a ×ˢ ball q.2 b ⊆ U ∧ ∃ g : E → V,
      p509_l30 F g (ball q.1 a) (ball q.2 b) ∧ ContDiffOn ℝ p g (ball q.1 a) ∧
      ∀ x ∈ ball q.1 a, (dy F (x,g x)).IsInvertible ∧ HasFDerivAt g (-(dy F (x,g x)).inverse ∘L dx F (x,g x)) x := by
  obtain ⟨a,b,s,t,i,g,l,k,d,r⟩ := localBranch h c hp z u; exact ⟨a,b,s,t,i,g,⟨l,d⟩,k,r⟩

-- 510:117-511:8 A nonsingular square matrix has an available pivot in every designated row.
theorem p510_l117 (A : Matrix (Fin n) (Fin n) ℝ) (h : A.det ≠ 0) (i : Fin n) : ∃ j, A i j ≠ 0 := by
  by_contra! e; exact h (Matrix.det_eq_zero_of_row_eq_zero i e)

-- 511:9-112 Eliminate one variable; every substituted row differentiates by adding its dependent column times the scalar solution derivative.
theorem p511_l09 (H : E × ℝ → V) (g : E → ℝ) (x : E) (u : DifferentiableAt ℝ H (x,g x)) (v : DifferentiableAt ℝ g x) (w : E) :
    fderiv ℝ (fun t => H (t,g t)) x w = fderiv ℝ H (x,g x) (w,0) + fderiv ℝ H (x,g x) (0,fderiv ℝ g x w) := by
  change fderiv ℝ (H ∘ fun t => (id t,g t)) x w = _
  rw [(u.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk v.hasFDerivAt)).fderiv,← map_add]; simp

-- 512:4-96 After elimination of the last variable, the Schur complement determinant remains nonzero.
theorem p512_l04 (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ) (C : Matrix (Fin 1) (Fin n) ℝ)
    (D : Matrix (Fin 1) (Fin 1) ℝ) [Invertible D] (h : (Matrix.fromBlocks A B C D).det ≠ 0) :
    (A-B*⅟D*C).det ≠ 0 := by rw [Matrix.det_fromBlocks₂₂] at h; exact right_ne_zero_of_mul h

-- 512:97-513:52 Reinsert the eliminated scalar root after solving the reduced system; equivalence is pointwise in the restricted blocks.
theorem p512_l97 (R : V → ℝ → Prop) (Q : V → ℝ → Prop) (g : V → ℝ) (y a : V) (t : ℝ)
    (q : Q y t ↔ t=g y) (r : R y (g y) ↔ y=a) : R y t ∧ Q y t ↔ y=a ∧ t=g a := by
  rw [q]; constructor
  · rintro ⟨b,rfl⟩; have e := r.mp b; exact ⟨e,congrArg g e⟩
  · rintro ⟨e,k⟩; subst a; subst t; exact ⟨r.mpr rfl,rfl⟩

-- 513:53-111 Differentiating a local solution gives Fₓ+Fᵧ Dg=0, equivalently the family of coordinate equations.
theorem p513_l53 (F : E × V → V) (g : E → V) (x : E) (h : DifferentiableAt ℝ F (x,g x)) (d : DifferentiableAt ℝ g x)
    (r : ∀ᶠ u in 𝓝 x, F (u,g u)=0) : dx F (x,g x) + dy F (x,g x) ∘L fderiv ℝ g x = 0 := by
  have a := h.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk d.hasFDerivAt)
  have b := a.unique ((hasFDerivAt_const (𝕜 := ℝ) (0:V) x).congr_of_eventuallyEq r)
  ext w; simpa [dx,dy,← map_add] using DFunLike.congr_fun b w

abbrev ImplicitHypersurface := @proposition_8_5_2
abbrev RegularScalarLevel := @example_8_5_2
abbrev SymmetricPlane := @p508_l06
abbrev LevelNormal := @p508_l43
abbrev EllipsoidLevels := @p508_l55
abbrev EllipsoidPlane := @p509_l04
abbrev SolvedSystem := @p509_l30
abbrev OpenCoordinateBlock := @p509_l60
abbrev JacobianBlocks := @p510_l04
abbrev DeterminantTest := @p510_l64
abbrev ImplicitSystem := @theorem_8_5_1
abbrev LastRowPivot := @p510_l117
abbrev SubstituteDerivative := @p511_l09
abbrev ReducedJacobian := @p512_l04
abbrev ReassembleRoots := @p512_l97
abbrev SystemChainIdentity := @p513_l53

end
end Zorich.MathematicalAnalysis1.Chapter08
