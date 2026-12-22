import Laures.ABasicCourseInTopology.Chapter08.Operations
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Set Topology

theorem example_8_1_9_product :
    Covering (Prod.map Real.expOrderIso Circle.exp : ℝ × ℝ → Ioi (0 : ℝ) × Circle) :=
  remark_8_1_7_prod (example_8_1_3_homeo Real.expOrderIso.toHomeomorph) Circle.isCoveringMap_exp
abbrev ExponentialFactors := example_8_1_9_product

abbrev NonzeroPlane := {z : ℂ // z ≠ 0}
def p166_l10 : Ioi (0 : ℝ) × Circle ≃ₜ NonzeroPlane where
  toFun z := ⟨(z.1.val : ℂ) * z.2,mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (ne_of_gt z.1.property)) (Circle.coe_ne_zero _)⟩
  invFun z := (⟨‖z.val‖,norm_pos_iff.mpr z.property⟩,
    ⟨z.val / ‖z.val‖,by
      change z.val / (‖z.val‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [Metric.mem_sphere_zero_iff_norm,norm_div,Complex.norm_real,Real.norm_eq_abs,
        abs_norm,div_self (norm_ne_zero_iff.mpr z.property)]⟩)
  left_inv := by
    rintro ⟨⟨r,radiusInRay⟩,z⟩
    have positiveRadius : 0 < r := radiusInRay
    have normFormula : ‖(r : ℂ) * z‖ = r := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos positiveRadius,Circle.norm_coe,mul_one]
    exact Prod.ext (Subtype.ext normFormula) (Subtype.ext (show (r : ℂ) * z / ‖(r : ℂ) * z‖ = z by
      rw [normFormula,mul_comm,mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr positiveRadius.ne')]))
  right_inv z := Subtype.ext (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr z.property)))
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine (continuous_subtype_val.norm.subtype_mk _).prodMk (Continuous.subtype_mk ?_ _)
    exact continuous_subtype_val.div (by fun_prop)
      (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.property))
abbrev PositivePolarCoordinates := p166_l10

theorem p166_l12 (x y : ℝ) :
    (p166_l10 (Real.expOrderIso x,Circle.exp y)).val = Complex.exp (x + y * Complex.I) := by
  simp [p166_l10,Circle.coe_exp,Complex.exp_add]
abbrev ComplexExponentialProduct := p166_l12

abbrev exponential (z : ℂ) : NonzeroPlane := ⟨Complex.exp z,Complex.exp_ne_zero _⟩
theorem example_8_1_9 : Covering exponential := Complex.isCoveringMap_exp
abbrev ExponentialCoversPuncturedPlane := example_8_1_9

theorem figure_8_4 (t : ℝ) : (exponential t).val = Real.exp t ∧
    (exponential (t * Complex.I)).val = (Circle.exp t : ℂ) := ⟨(Complex.ofReal_exp t).symm,rfl⟩
abbrev ImagesOfAxes := figure_8_4

def p166_l16 (w : ℂ) : OpenPartialHomeomorph NonzeroPlane ℂ :=
  example_8_1_9.isLocalHomeomorph.localInverseAt w
abbrev LogBranch := p166_l16

theorem p166_l17 (w : ℂ) : exponential w ∈ (p166_l16 w).source ∧
    p166_l16 w (exponential w) = w ∧
    ∀ z ∈ (p166_l16 w).source, exponential (p166_l16 w z) = z :=
  ⟨example_8_1_9.isLocalHomeomorph.apply_self_mem_localInverseAt_source,
   example_8_1_9.isLocalHomeomorph.localInverseAt_apply_self,
   fun _ inChart => example_8_1_9.isLocalHomeomorph.apply_localInverseAt_of_mem inChart⟩
abbrev LocalLogEquations := p166_l17

abbrev p168_l05 (r : ℂ → ℂ → ℂ) := {z : ℂ × ℂ // r z.1 z.2 = 0}
abbrev Curve := p168_l05
def p168_l06 (r : ℂ → ℂ → ℂ) : C(Curve r,ℂ) × C(Curve r,ℂ) :=
  (⟨fun z => z.val.1,continuous_subtype_val.fst⟩,⟨fun z => z.val.2,continuous_subtype_val.snd⟩)
abbrev CurveProjections := p168_l06

theorem p167_l31 (x y : ℂ) : x - y^2 = 0 ↔ y^2 = x := sub_eq_zero.trans eq_comm
abbrev SquareRootRelation := p167_l31

theorem p167_l32 (x y : ℂ) : x^3 - x - y^2 = 0 ↔ y^2 = x^3 - x :=
  sub_eq_zero.trans eq_comm
abbrev CubicRelation := p167_l32

theorem p168_l08 (p : Polynomial ℂ) (z : Curve (fun x y => y - p.eval x)) :
    p.eval z.val.1 = z.val.2 := (sub_eq_zero.mp z.property).symm
abbrev GraphFactors := p168_l08

theorem p168_l09 : ¬ ∃ f : ℂ → ℂ, ∀ z : Curve (fun x y => x - y^2), f z.val.1 = z.val.2 := by
  rintro ⟨f,factors⟩
  have positiveRoot : f 1 = 1 := factors ⟨(1,1),by norm_num⟩
  have negativeRoot : f 1 = -1 := factors ⟨(1,-1),by norm_num⟩
  have incompatibleRoots := positiveRoot.symm.trans negativeRoot
  norm_num at incompatibleRoots
abbrev RelationNeedNotBeGraph := p168_l09

def escapingRelation (x y : ℂ) := y * (x*y - 1)
abbrev escapingProjection : Curve escapingRelation → ℂ := fun z => z.val.1
theorem p168_l16_counterexample :
    Function.Surjective escapingProjection ∧
    (∀ point : Curve escapingRelation, deriv (escapingRelation point.val.1) point.val.2 ≠ 0) ∧
    ¬ Covering escapingProjection := by
  refine ⟨fun x => ⟨⟨(x,0),by simp [escapingRelation]⟩,rfl⟩,?_,?_⟩
  · rintro ⟨⟨x,y⟩,onCurve⟩
    have verticalDerivative : HasDerivAt (fun t => t * (x*t - 1))
        (1 * (x*y - 1) + y * (x*1)) y :=
      (hasDerivAt_id' y).mul (((hasDerivAt_id' y).const_mul x).sub_const 1)
    change deriv (fun t => t * (x*t - 1)) y ≠ 0
    rw [verticalDerivative.deriv]
    change y * (x*y - 1) = 0 at onCurve
    rcases mul_eq_zero.mp onCurve with rfl|onHyperbola
    · norm_num
    have productOne := sub_eq_zero.mp onHyperbola
    simp [productOne,mul_comm y x]
  intro assumedCovering
  have uniqueAtZero (u : Fiber escapingProjection 0) : u.val.val.2 = 0 := by
    have coordinateEquality : u.val.val.1 = 0 := u.property
    simpa [escapingRelation,coordinateEquality] using u.val.property
  let constantBranch : Fiber escapingProjection 1 := ⟨⟨(1,0),by norm_num [escapingRelation]⟩,rfl⟩
  let otherBranch : Fiber escapingProjection 1 := ⟨⟨(1,1),by norm_num [escapingRelation]⟩,rfl⟩
  let γ := Path.Homotopic.Quotient.mk (PathConnectedSpace.joined (1 : ℂ) 0).somePath
  have coordinateEquality : constantBranch = otherBranch := (assumedCovering.monodromy_bijective γ).1 (Subtype.ext (Subtype.ext
    (Prod.ext ((assumedCovering.monodromy γ constantBranch).property.trans (assumedCovering.monodromy γ otherBranch).property.symm)
      ((uniqueAtZero _).trans (uniqueAtZero _).symm))))
  exact zero_ne_one (congrArg (fun u : Fiber escapingProjection 1 => u.val.val.2) coordinateEquality : (0 : ℂ) = 1)
abbrev EscapingBranch := p168_l16_counterexample

theorem p168_l16_corrected (p : Polynomial ℂ) :
    IsCoveringMapOn p.eval (p.eval '' {z | p.derivative.eval z = 0})ᶜ := p.isCoveringMapOn_eval
abbrev RemoveCriticalValuesForPolynomial := p168_l16_corrected

end Laures.ABasicCourseInTopology.Chapter08
