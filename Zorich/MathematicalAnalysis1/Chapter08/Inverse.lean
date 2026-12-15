import Zorich.MathematicalAnalysis1.Chapter08.ImplicitProblems
import Mathlib.Analysis.SpecialFunctions.PolarCoord

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Metric Real
open scoped ContDiff
variable {m n p : ℕ} {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace E] [CompleteSpace V]

-- 518:41-45 Open source and target with specified mutually inverse maps of the prescribed regularity.
def definition_8_6_1 (k : ℕ∞ω) (A : Set E) (B : Set V) (f : E → V) (g : V → E) :=
  IsOpen A ∧ IsOpen B ∧ MapsTo f A B ∧ MapsTo g B A ∧ LeftInvOn g f A ∧ LeftInvOn f g B ∧
    ContDiffOn ℝ k f A ∧ ContDiffOn ℝ k g B

-- 518:46-48 At order zero the differentiability conditions reduce to continuity.
theorem p518_l46 (A : Set E) (B : Set V) (f : E → V) (g : V → E) : definition_8_6_1 0 A B f g ↔
    IsOpen A ∧ IsOpen B ∧ MapsTo f A B ∧ MapsTo g B A ∧ LeftInvOn g f A ∧ LeftInvOn f g B ∧
    ContinuousOn f A ∧ ContinuousOn g B := by simp [definition_8_6_1,contDiffOn_zero]

-- 519:4-16 A Cᵖ map with invertible differential is a Cᵖ diffeomorphism between smaller neighborhoods; the inverse differential is specified at every image point.
theorem theorem_8_6_1 {f : E → E} {x : E} {G : Set E} (u : G ∈ 𝓝 x) (c : ContDiffAt ℝ p f x) (hp : (p : ℕ∞ω) ≠ 0)
    (d : (fderiv ℝ f x).IsInvertible) : ∃ A B : Set E, ∃ g : E → E,
    x ∈ A ∧ f x ∈ B ∧ A ⊆ G ∧ definition_8_6_1 p A B f g ∧
    ∀ y ∈ A, (fderiv ℝ f y).IsInvertible ∧ HasFDerivAt g (fderiv ℝ f y).inverse (f y) := by
  have i := nearbyUnits (c.continuousAt_fderiv hp) d
  obtain ⟨L,hL⟩ := d
  have k : HasFDerivAt f (L : E →L[ℝ] E) x := by rw [hL]; exact (c.differentiableAt hp).hasFDerivAt
  let e := c.toOpenPartialHomeomorph f k hp
  have b : e.source ∈ 𝓝 x := e.open_source.mem_nhds (c.mem_toOpenPartialHomeomorph_source k hp)
  obtain ⟨A,hA,o,hx⟩ := _root_.mem_nhds_iff.mp (inter_mem (inter_mem b u) (inter_mem i (c.eventually (by simp))))
  have s : A ⊆ e.source := fun _ h => (hA h).1.1
  have l (y) (hy : y ∈ A) : e.symm (f y)=y := e.left_inv (s hy)
  have r (y) (hy : y ∈ A) : ContDiffAt ℝ p e.symm (f y) ∧ HasFDerivAt e.symm (fderiv ℝ f y).inverse (f y) := by
    have t : ContDiffAt ℝ p f y := (hA hy).2.2
    obtain ⟨D,hD⟩ := (show (fderiv ℝ f y).IsInvertible from (hA hy).2.1)
    have m : HasFDerivAt e (D : E →L[ℝ] E) (e.symm (f y)) := by rw [l y hy,hD]; exact (t.differentiableAt hp).hasFDerivAt
    have v : f y ∈ e.target := e.map_source (s hy)
    rw [← hD,ContinuousLinearMap.inverse_equiv]
    exact ⟨e.contDiffAt_symm v m (by rw [l y hy]; exact t),e.hasFDerivAt_symm v m⟩
  refine ⟨A,f '' A,e.symm,hx,⟨x,hx,rfl⟩,fun _ h => (hA h).1.2,
    ⟨o,e.isOpen_image_of_subset_source o s,mapsTo_image _ _,?_,l,?_,?_,?_⟩,fun y h => ⟨(hA h).2.1,(r y h).2⟩⟩
  · rintro _ ⟨y,h,rfl⟩; rwa [l y h]
  · rintro _ ⟨y,h,rfl⟩; rw [l y h]
  · exact fun y h => (show ContDiffAt ℝ p f y from (hA h).2.2).contDiffWithinAt
  · rintro _ ⟨y,h,rfl⟩; exact (r y h).1.contDiffWithinAt

-- 519:17-56 Rewriting f(x)=y as a zero problem gives the two derivative blocks Df and −I.
theorem p519_l17 (f : E → E) (x y : E) (h : DifferentiableAt ℝ f x) :
    HasFDerivAt (fun z : E × E => f z.1-z.2) ((fderiv ℝ f x).comp (.fst ℝ E E) - .snd ℝ E E) (x,y) :=
  (h.hasFDerivAt.comp (x,y) hasFDerivAt_fst).sub hasFDerivAt_snd

-- 519:57-520:15 A regular interior point maps to an interior point of the image; surjectivity alone suffices.
theorem p519_l57 {f : E → V} {x : E} {G : Set E} (u : G ∈ 𝓝 x) (c : ContDiffAt ℝ p f x) (hp : (p : ℕ∞ω) ≠ 0)
    (d : (fderiv ℝ f x).range=⊤) : f '' G ∈ 𝓝 (f x) := by
  rw [← (c.hasStrictFDerivAt hp).map_nhds_eq_of_surj d]; exact image_mem_map u

-- 520:17-65 Global coordinate changes use mutually inverse matrices iff the determinant is nonzero.
theorem p520_l17 (A : Matrix (Fin m) (Fin m) ℝ) : (∃ B, A*B=1 ∧ B*A=1) ↔ A.det≠0 := by
  rw [← p510_l64]; exact ⟨fun ⟨B,h,k⟩ => ⟨⟨A,B,h,k⟩,rfl⟩,fun ⟨e,h⟩ => by subst A; exact ⟨_,e.val_inv,e.inv_val⟩⟩

-- 520:66-73 Polar parameter map with the nonnegative-radius restriction specified separately from the continuous ambient extension.
def example_8_6_1 (r θ : ℝ) := polarCoord.symm (r,θ)

-- 520:4-4 Radial edges are rays and constant-radius edges lie on circles.
theorem figure_8_5 (r t a : ℝ) : (example_8_6_1 r t).1^2+(example_8_6_1 r t).2^2=r^2 ∧
    example_8_6_1 (a*r) t = a • example_8_6_1 r t := by
  simp [example_8_6_1,polarCoord_symm_apply,mul_pow,← mul_add,mul_assoc]

-- 521:5-9 The polar Jacobian is r, hence is nonzero throughout the positive-radius region.
theorem p521_l05 (z : ℝ × ℝ) (h : 0<z.1) : (fderiv ℝ polarCoord.symm z).det=z.1 ∧ (fderiv ℝ polarCoord.symm z).det≠0 := by
  rw [(hasFDerivAt_polarCoord_symm z).fderiv,det_fderivPolarCoordSymm]; exact ⟨rfl,h.ne'⟩

-- 521:10-16 The angular period obstructs global injectivity even at fixed positive radius.
theorem p521_l10 (r t : ℝ) : example_8_6_1 r (t+2*π)=example_8_6_1 r t ∧ t+2*π≠t := by
  exact ⟨by simp [example_8_6_1,polarCoord_symm_apply],by linarith [Real.pi_pos]⟩

-- 521:4-23 Spherical coordinates in Cartesian output order x,y,z with inclination measured from the positive vertical axis.
def figure_8_6 (r ψ φ : ℝ) := (r*sin ψ*cos φ,r*sin ψ*sin φ,r*cos ψ)

-- 521:24-26 In column order r,ψ,φ the determinant of the three tangent columns is r² sin ψ.
theorem p521_l24 (r u v : ℝ) : Matrix.det !![sin u*cos v,r*cos u*cos v,-r*sin u*sin v;
    sin u*sin v,r*cos u*sin v,r*sin u*cos v;cos u,-r*sin u,0] = r^2*sin u := by
  rw [Matrix.det_fin_three]; norm_num [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.vecHead,Matrix.vecTail]; linear_combination r^2*sin u*(sin u^2+cos u^2)*(sin_sq_add_cos_sq v) + r^2*sin u*(sin_sq_add_cos_sq u)

-- 521:27-35 Coordinate slices satisfy the sphere, azimuth-plane and cone equations. On 0≤ψ≤π the radial projection is nonnegative along the chosen ray.
theorem p521_l27 (r u v : ℝ) (hr : 0≤r) (h : u ∈ Icc 0 π) : let z := figure_8_6 r u v
    z.1^2+z.2.1^2+z.2.2^2=r^2 ∧ z.1*sin v=z.2.1*cos v ∧
    z.1*cos v+z.2.1*sin v ≥ 0 ∧ z.2.2=r*cos u := by
  dsimp [figure_8_6]; refine ⟨?_,by ring,?_,rfl⟩
  · linear_combination r^2*sin u^2*(sin_sq_add_cos_sq v)+r^2*(sin_sq_add_cos_sq u)
  · have k := mul_nonneg hr (sin_nonneg_of_mem_Icc h)
    nlinarith [congrArg (fun a => r*sin u*a) (sin_sq_add_cos_sq v)]

-- 522:4-10 m angles give m+1 Cartesian entries; the final entry uses all sines and no terminal cosine.
def p522_l04 (r : ℝ) (θ : Fin m → ℝ) (i : Fin (m+1)) :=
  r*(∏ j : Fin m with j.val < i.val, sin (θ j))*(if h : i.val<m then cos (θ ⟨i.val,h⟩) else 1)

-- 522:16-523:4 Fig. 8.7: in coordinates (x−x₀,F) the curve is the horizontal axis and the triangular derivative has nonzero determinant Fᵧ.
theorem example_8_6_2 (F : ℝ × ℝ → ℝ) (x : ℝ) (p : ℝ × ℝ) (h : dy F p 1 ≠ 0) :
    ((p.1-x,F p).2 = 0 ↔ F p = 0) ∧ (Matrix.det !![(1:ℝ),0;dx F p 1,dy F p 1]) ≠ 0 :=
  ⟨Iff.rfl,by simpa [Matrix.det_fin_two] using h⟩

abbrev Diffeomorphism := @definition_8_6_1
abbrev OpenHomeomorphism := @p518_l46
abbrev LocalInverseTheorem := @theorem_8_6_1
abbrev InverseAsLevel := @p519_l17
abbrev InteriorImage := @p519_l57
abbrev LinearCoordinates := @p520_l17
abbrev PolarMap := @example_8_6_1
abbrev AnnularSector := @figure_8_5
abbrev PolarJacobian := @p521_l05
abbrev PeriodicPolar := @p521_l10
abbrev SphericalMap := @figure_8_6
abbrev SphericalJacobian := @p521_l24
abbrev SphericalLevels := @p521_l27
abbrev PolarTuple := @p522_l04
abbrev StraightenCurve := @example_8_6_2

end
end Zorich.MathematicalAnalysis1.Chapter08
