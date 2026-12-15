import Zorich.MathematicalAnalysis1.Chapter08.Linear
import Zorich.MathematicalAnalysis1.Chapter07.Iterated
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Asymptotics
open scoped Matrix
variable {m n : ℕ} {s : Set (Point m)} {x : Point m} {f : Point m → Point n}
  {L : Point m →L[ℝ] Point n} {g : Point m → ℝ} {D : Point m →L[ℝ] ℝ}

-- 452:23-28 Differentiability on a set at a member which is an accumulation point; (8.21) uses Euclidean norms.
def definition_8_2_1 (s : Set (Point m)) (f : Point m → Point n) (x : Point m) :=
  x ∈ s ∧ AccPt x (𝓟 s) ∧ DifferentiableWithinAt ℝ f s x

-- 452:29-453:6 Argument and function increments are differences of endpoint values.
def p452_l29 {E F : Type*} [AddCommGroup E] [AddCommGroup F] (f : E → F) (x h : E) := f (x+h) - f x

-- 453:7-14 With h = y − x, the differential condition is exactly smallness of the residual along the set.
theorem p453_l07 : HasFDerivWithinAt f L s x ↔
    (fun y => p452_l29 f x (y-x) - L (y-x)) =o[𝓝[s] x] (fun y => y-x) := by
  simp only [p452_l29, add_sub_cancel, add_sub_cancel_left, add_sub_cancel_right,
    show ∀ y : Point m, x + (y-x) = y by intro; abel, hasFDerivWithinAt_iff_isLittleO]

-- 453:15-23 Attach an ambient displacement space at each base point.
abbrev p453_l15 (_ : Point m) := Point m

-- 453:24-36 The differential sends attached displacements linearly to displacements at the image.
abbrev p453_l24 (f : Point m → Point n) (x : Point m) (L : p453_l15 x →L[ℝ] p453_l15 (f x))
    (s : Set (Point m)) := HasFDerivWithinAt f L s x

-- 453:39-46 One relative derivative is equivalent to the corresponding derivatives of every row.
theorem p453_l39 : HasFDerivWithinAt f L s x ↔ ∀ j,
    HasFDerivWithinAt (fun y => f y j) ((PiLp.proj 2 _ j).comp L) s x := hasFDerivWithinAt_piLp 2

-- 454:4-10 At a domain accumulation point total differentiability is equivalent to differentiability of all output components.
theorem proposition_8_2_1 (hx : x ∈ s) (ha : AccPt x (𝓟 s)) : definition_8_2_1 s f x ↔
    ∀ j, DifferentiableWithinAt ℝ (fun y => f y j) s x := by
  simp only [definition_8_2_1,hx,ha,true_and,differentiableWithinAt_piLp]

-- 454:11-16 At an interior point all sufficiently small increments stay in the set.
theorem p454_l11 (hx : x ∈ interior s) : ∀ᶠ h in 𝓝 (0 : Point m), x+h ∈ s := by
  exact (show Tendsto (fun h => x+h) (𝓝 0) (𝓝 x) by
    simpa using (show Continuous (fun h : Point m => x+h) by fun_prop).continuousAt (x := 0) |>.tendsto)
    (mem_interior_iff_mem_nhds.mp hx)

-- 454:17-34 The coefficients of the first-order expansion are values of the linear map on axes.
theorem p454_l17 (hg : HasFDerivAt g D x) :
    (fun h => g (x+h) - g x - ∑ i, D (p447_l32 i) * h i) =o[𝓝 0] (fun h => h) := by
  have eq (h : Point m) : (∑ i, D (p447_l32 i) * h i) = D h := by
    conv_rhs => rw [← p447_l39 h, map_sum]
    simp [map_smul,mul_comm]
  simpa only [eq] using hasFDerivAt_iff_isLittleO_nhds_zero.mp hg

-- 454:35-61 Along the ith unit direction the scalar derivative exists and the deleted quotient tends to the corresponding coefficient.
theorem p454_l35 (hg : HasFDerivAt g D x) (i : Fin m) :
    (∀ t : ℝ, ‖t • p447_l32 i‖ = |t|) ∧ HasLineDerivAt ℝ g (D (p447_l32 i)) x (p447_l32 i) ∧
    Tendsto (fun t : ℝ => (g (x + t • p447_l32 i) - g x) / t) (𝓝[≠] 0) (𝓝 (D (p447_l32 i))) := by
  have e := hg.hasLineDerivAt (p447_l32 i)
  exact ⟨by simp [norm_smul,p447_l32,Real.norm_eq_abs],e,
    by simpa [div_eq_inv_mul] using e.tendsto_slope_zero⟩

-- 455:4-12 Partial derivative value along an axis; existence is always stated separately.
abbrev definition_8_2_2 (g : Point m → ℝ) (x : Point m) (i : Fin m) := lineDeriv ℝ g x (p447_l32 i)

-- 455:13-17 Freeze the other variable to differentiate the cubic plus the sine term.
theorem example_8_2_1 (u v : ℝ) : HasDerivAt (fun t => t^3 + v^2 * Real.sin t) (3*u^2 + v^2 * Real.cos u) u ∧
    HasDerivAt (fun t => u^3 + t^2 * Real.sin u) (2*v * Real.sin u) v := by
  constructor
  · simpa [Pi.add_def,Pi.pow_def] using ((hasDerivAt_id' u).pow 3).add ((Real.hasDerivAt_sin u).const_mul (v^2))
  · simpa using (((hasDerivAt_id' v).pow 2).mul_const (Real.sin u)).const_add (u^3)

-- 455:18-28 Three scalar slices of the arctangent and exponential sum.
theorem example_8_2_2 (x y z : ℝ) : HasDerivAt (fun t => Real.arctan (t*y^2) + Real.exp z) (y^2/(1+x^2*y^4)) x ∧
    HasDerivAt (fun t => Real.arctan (x*t^2) + Real.exp z) (2*x*y/(1+x^2*y^4)) y ∧
    HasDerivAt (fun t => Real.arctan (x*y^2) + Real.exp t) (Real.exp z) z := by
  refine ⟨?_,?_,(Real.hasDerivAt_exp z).const_add _⟩
  · convert! (((hasDerivAt_id' x).mul_const (y^2)).arctan.add_const (Real.exp z)) using 1 <;> simp [Pi.pow_apply] <;> ring
  · convert! ((((hasDerivAt_id' y).pow 2).const_mul x).arctan.add_const (Real.exp z)) using 1 <;> simp [Pi.pow_apply] <;> ring

-- 455:30-41 At an interior point all partials exist and uniquely determine the total derivative by contraction.
theorem proposition_8_2_2 (hx : s ∈ 𝓝 x) (hg : HasFDerivWithinAt g D s x) :
    (∀ i, HasLineDerivAt ℝ g (definition_8_2_2 g x i) x (p447_l32 i)) ∧
    ∀ h, D h = ∑ i, definition_8_2_2 g x i * h i := by
  have e := fun i => (hg.hasFDerivAt hx).hasLineDerivAt (p447_l32 i)
  have d (i) : definition_8_2_2 g x i = D (p447_l32 i) := (e i).lineDeriv
  constructor
  · intro i; rw [d]; exact e i
  · intro h
    conv_lhs => rw [← p447_l39 h,map_sum]
    simp [d,map_smul,mul_comm]

-- 455:42-456:10 At (0,1,0) the linear term is h₁+h₃ with constant 1 and a little-o error.
theorem example_8_2_3 : (fun h : Point 3 => Real.arctan (h 0 * (1+h 1)^2) + Real.exp (h 2) - 1 - (h 0+h 2))
    =o[𝓝 0] (fun h => h) := by
  have d := fun i : Fin 3 => PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (0 : Point 3) i
  have t := ((d 0).mul (((d 1).const_add 1).pow 2)).arctan.add (d 2).exp
  simpa [PiLp.proj_apply] using hasFDerivAt_iff_isLittleO_nhds_zero.mp t

-- 456:11-24 Projection has its own increment as differential independently of the base.
theorem example_8_2_4 (i : Fin m) (h : Point m) : p452_l29 (fun y => y i) x h = h i ∧
    HasFDerivAt (fun y : Point m => y i) (PiLp.proj 2 _ i : Point m →L[ℝ] ℝ) x :=
  ⟨by simp [p452_l29], PiLp.hasFDerivAt_apply 2 x i⟩

-- 456:25-34 Expand a scalar differential in coordinate one-forms.
theorem p456_l25 (hg : HasFDerivAt g D x) :
    D = ∑ i, definition_8_2_2 g x i • (PiLp.proj 2 _ i : Point m →L[ℝ] ℝ) := by
  ext h
  simpa using (proposition_8_2_2 (s := univ) univ_mem hg.hasFDerivWithinAt).2 h

-- 457:4-6 Output rows and input columns of the partial derivative array.
def definition_8_2_3 (f : Point m → Point n) (x : Point m) : Matrix (Fin n) (Fin m) ℝ :=
  fun j i => definition_8_2_2 (fun y => f y j) x i

-- 456:37-457:17 At an interior point the differential is unique and acts by (8.30), including a single row or column.
theorem proposition_8_2_3 (hx : s ∈ 𝓝 x) (hf : HasFDerivWithinAt f L s x) :
    (∀ M, HasFDerivWithinAt f M s x → L = M) ∧
    ∀ h, ⇑(L h) = definition_8_2_3 f x *ᵥ (⇑h) := by
  refine ⟨fun M hm => (hf.hasFDerivAt hx).unique (hm.hasFDerivAt hx), fun h => ?_⟩
  funext j
  exact (proposition_8_2_2 hx (p453_l39.mp hf j)).2 h

-- 457:24-29 A relative differential implies relative continuity.
theorem p457_l24 (h : definition_8_2_1 s f x) : ContinuousWithinAt f s x := h.2.2.continuousWithinAt

-- 457:43-43 The same name sometimes denotes the determinant in equal dimensions.
abbrev p457_l43 (f : Point m → Point m) (x : Point m) := (definition_8_2_3 f x).det

def offAxes (x y : ℝ) : ℝ := if x*y = 0 then 0 else 1

-- 458:4-35 The off-axis indicator has zero derivatives in both slices at zero but is neither continuous nor differentiable there.
theorem example_8_2_5 : HasDerivAt (offAxes 0) 0 0 ∧ HasDerivAt (fun t => offAxes t 0) 0 0 ∧
    ¬ ContinuousAt (plane offAxes) 0 ∧ ¬ DifferentiableAt ℝ (plane offAxes) 0 := by
  have bad : ¬ ContinuousAt (plane offAxes) 0 := by
    intro h
    have u := alongPlane (g := offAxes) (h.tendsto.mono_left nhdsWithin_le_nhds)
      punctureId punctureId (fun _ ht => .inl ht)
    have v : Tendsto (fun t => offAxes t t) puncture (𝓝 1) := tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp [offAxes,show t ≠ 0 from ht])
    have := tendsto_nhds_unique u v
    norm_num [plane,offAxes] at this
  exact ⟨by change HasDerivAt (fun t => offAxes 0 t) 0 0; simpa [offAxes] using hasDerivAt_const (0 : ℝ) (0 : ℝ),
    by simpa [offAxes] using hasDerivAt_const (0 : ℝ) (0 : ℝ),bad,fun h => bad h.continuousAt⟩

-- 458:36-37 At every other point of either axis the transverse partial fails.
theorem p458_l36 (a : ℝ) (ha : a ≠ 0) : ¬ DifferentiableAt ℝ (offAxes a) 0 ∧
    ¬ DifferentiableAt ℝ (fun t => offAxes t a) 0 := by
  have bad : ¬ DifferentiableAt ℝ (offAxes a) 0 := by
    intro h
    have t : Tendsto (offAxes a) puncture (𝓝 1) := tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp [offAxes,ha,show x ≠ 0 from hx])
    have := tendsto_nhds_unique t (h.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    norm_num [offAxes] at this
  change ¬ DifferentiableAt ℝ (fun t => offAxes a t) 0 at bad
  exact ⟨bad,by simpa [offAxes,mul_comm,ha] using bad⟩

-- 458:37-50 The mixed quotient has both partials everywhere but no continuity or differential at the origin.
theorem p458_l37 : (∀ a, Differentiable ℝ (mixed a) ∧ Differentiable ℝ (fun t => mixed t a)) ∧
    ¬ ContinuousAt (plane mixed) 0 ∧ ¬ DifferentiableAt ℝ (plane mixed) 0 := by
  have bad : ¬ ContinuousAt (plane mixed) 0 := fun h =>
    example_7_2_2.2.2 ⟨_,h.tendsto.mono_left nhdsWithin_le_nhds⟩
  refine ⟨fun a => ?_,bad,fun h => bad h.continuousAt⟩
  by_cases ha : a = 0
  · subst a; change Differentiable ℝ (fun t => mixed 0 t) ∧ _; simp [mixed,differentiable_const]
  · constructor <;> intro t <;> unfold mixed <;> apply DifferentiableAt.div <;> first | fun_prop | positivity

abbrev RelativeDifferentiability := @definition_8_2_1
abbrev DisplacementIncrement := @p452_l29
abbrev RelativeRemainder := @p453_l07
abbrev AttachedSpace := @p453_l15
abbrev TangentMapping := @p453_l24
abbrev DifferentialRows := @p453_l39
abbrev DifferentiabilityByRows := @proposition_8_2_1
abbrev AdmissibleDisplacement := @p454_l11
abbrev LinearPartByAxes := @p454_l17
abbrev AxisLimit := @p454_l35
abbrev AxisPartial := @definition_8_2_2
abbrev PolynomialSinePartials := @example_8_2_1
abbrev ArctangentPartials := @example_8_2_2
abbrev ScalarDifferential := @proposition_8_2_2
abbrev ArctangentFirstJet := @example_8_2_3
abbrev CoordinateDifferential := @example_8_2_4
abbrev CoordinateOneForms := @p456_l25
abbrev JacobiMatrix := @definition_8_2_3
abbrev UniqueJacobian := @proposition_8_2_3
abbrev DifferentialImpliesContinuity := @p457_l24
abbrev SquareJacobian := @p457_l43
abbrev DiscontinuousWithPartials := @example_8_2_5
abbrev MissingTransversePartial := @p458_l36
abbrev EverywherePartials := @p458_l37

end
end Zorich.MathematicalAnalysis1.Chapter08
