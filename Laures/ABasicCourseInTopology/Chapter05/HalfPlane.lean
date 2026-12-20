import Laures.ABasicCourseInTopology.Chapter05.Proper
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter05
open Set Topology MulAction UpperHalfPlane Matrix
open scoped MatrixGroups

abbrev p107_l14 := UpperHalfPlane
abbrev UpperDomain := p107_l14

theorem example_5_3_7_action : ContinuousSMul SL(2, ℝ) ℍ ∧
    ∀ (g : SL(2, ℝ)) (z : ℍ), (↑(g • z) : ℂ) =
      (g 0 0 * (z : ℂ) + g 0 1) / (g 1 0 * (z : ℂ) + g 1 1) :=
  ⟨inferInstance, fun g z => by simpa using coe_specialLinearGroup_apply g z⟩
abbrev FractionalAction := example_5_3_7_action

def affinePoint (z : ℍ) : Projectivization ℂ (Fin 2 → ℂ) :=
  Projectivization.mk ℂ ![(z : ℂ),1] (fun h => one_ne_zero (congrFun h 1))

theorem p107_l23 (g : SL(2, ℝ)) (z : ℍ) :
    (SpecialLinearGroup.map (algebraMap ℝ ℂ) g).toGL • affinePoint z = affinePoint (g • z) := by
  let A := SpecialLinearGroup.map (algebraMap ℝ ℂ) g
  have hd : (g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ) ≠ 0 := by
    simpa [denom] using denom_ne_zero g z
  unfold affinePoint
  rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
  refine ⟨(g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ),?_⟩
  change _ = A.val *ᵥ ![(z : ℂ),1]
  funext i
  fin_cases i <;> simp [A,Matrix.mulVec,dotProduct,Fin.sum_univ_two,
    example_5_3_7_action.2,mul_div_cancel₀ _ hd]
abbrev ProjectiveHalfPlaneAction := p107_l23

theorem p107_l25 : Continuous toSL2R ∧ ∀ z : ℍ,
    z.toSL2R.val = !![Real.sqrt z.im,z.re / Real.sqrt z.im;0,1 / Real.sqrt z.im] ∧
      z.toSL2R • I = z :=
  ⟨continuous_toSL2R,fun z => ⟨coe_toSL2R z,toSL2R_smul_I z⟩⟩
abbrev ContinuousHalfPlaneSection := p107_l25

theorem example_5_3_7_transitive : Transitive SL(2, ℝ) ℍ :=
  ⟨⟨I⟩,inferInstance⟩
abbrev HalfPlaneTransitivity := example_5_3_7_transitive

abbrev rotations := stabilizer SL(2, ℝ) I

theorem example_5_3_7_rotations (g : SL(2, ℝ)) :
    g ∈ rotations ↔ ∃ a b : ℝ, a^2+b^2 = 1 ∧ g.val = !![a,-b;b,a] := by
  have hf : g ∈ rotations ↔ g 0 0 = g 1 1 ∧ g 0 1 = -g 1 0 := by
    change g • I = I ↔ _
    rw [MulAction.compHom_smul_def,gl_smul_I_eq_I_iff_of_pos (by simp)]
    simp [SpecialLinearGroup.mapGL_coe_matrix]
  rw [hf]
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨g 0 0,g 1 0,?_,?_⟩
    · have h := g.property
      rw [det_fin_two,← ha,hb] at h
      nlinarith
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [ha,hb]
  · rintro ⟨a,b,_,e⟩
    change g.val 0 0 = g.val 1 1 ∧ g.val 0 1 = -g.val 1 0
    simp [e]
abbrev RotationStabilizer := example_5_3_7_rotations

def example_5_3_7_chart : (SL(2, ℝ) ⧸ rotations) ≃ₜ ℍ where
  toFun := ofQuotientStabilizer SL(2, ℝ) I
  invFun z := coset rotations z.toSL2R
  left_inv q := by
    apply injective_ofQuotientStabilizer SL(2, ℝ) I
    exact toSL2R_smul_I _
  right_inv := toSL2R_smul_I
  continuous_toFun := (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
    (continuous_id.smul continuous_const)
  continuous_invFun := QuotientGroup.continuous_mk.comp continuous_toSL2R
abbrev HalfPlaneCosets := example_5_3_7_chart

theorem p107_l37 (g : SL(2, ℝ)) (q : SL(2, ℝ) ⧸ rotations) :
    HalfPlaneCosets (g • q) = g • HalfPlaneCosets q :=
  ofQuotientStabilizer_smul _ _ _ _
abbrev HalfPlaneEquivariance := p107_l37

theorem example_5_3_7_proper : ProperSMul SL(2, ℝ) ℍ := by infer_instance
abbrev ProperHalfPlane := example_5_3_7_proper

theorem p107_l39 : DiscreteTopology (SpecialLinearGroup.map (Int.castRingHom ℝ)
    (n := Fin 2)).range := by infer_instance
abbrev DiscreteModularSubgroup := p107_l39

theorem p107_l40 (H : Subgroup SL(2, ℝ)) [DiscreteTopology H] : ProperSMul H ℍ :=
  exercise_5_3_97 SL(2, ℝ) H Subgroup.isClosed_of_discrete
abbrev ProperDiscreteHalfPlaneActions := p107_l40

end Laures.ABasicCourseInTopology.Chapter05
