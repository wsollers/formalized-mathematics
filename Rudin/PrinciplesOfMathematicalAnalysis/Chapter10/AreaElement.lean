import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Green
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.BoxIntegral.Integrability
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.EuclideanSpaces

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ}
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "Q" => example_10_4_simplex

local notation "S" => definition_10_26_simplex
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral

open scoped Matrix
open Real
variable {Φ : (R 2) → R 3} {p : R 2}

def definition_10_46 (Φ : (R 2) → R 3) (p : R 2) : R 3 :=
  ![J ![1,2] Φ p,J ![2,0] Φ p,J ![0,1] Φ p]
noncomputable abbrev SurfaceNormal := @definition_10_46
local notation "N" => definition_10_46

def helper_length (x : R 3) := ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3))‖
noncomputable abbrev EuclideanThreeLength := @helper_length
local notation "len" => helper_length

def definition_10_46_integral (Φ : (R 2) → R 3) (D : Set (R 2)) (f : (R 3) → ℝ) :=
  ∫ p in D, f (Φ p) * len (N Φ p)
noncomputable abbrev AreaIntegral := @definition_10_46_integral

def definition_10_46_area (Φ : (R 2) → R 3) (D : Set (R 2)) :=
  definition_10_46_integral Φ D 1
noncomputable abbrev SurfaceArea := @definition_10_46_area

def definition_10_46_tangent (Φ : (R 2) → R 3) (p : R 2) (j : Fin 2) :=
  fderiv ℝ Φ p (vec j)
noncomputable abbrev TangentColumns := @definition_10_46_tangent
local notation "tanv" => definition_10_46_tangent

theorem helper_length_sq (v : R 3) : len v ^ 2 = v ⬝ᵥ v := by
  simp [helper_length,EuclideanSpace.norm_eq,dotProduct,pow_two]
  exact Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
noncomputable abbrev LengthSquaredDotProduct := @helper_length_sq

theorem definition_10_46_linear (Φ : (R 2) → R 3) (p u : R 2) :
    fderiv ℝ Φ p u = u 0 • tanv Φ p 0 + u 1 • tanv Φ p 1 := by
  unfold definition_10_46_tangent
  rw [← map_smul,← map_smul,← map_add]
  congr 1
  funext i; fin_cases i <;> simp [Pi.single_apply]
noncomputable abbrev TangentLinearMap := @definition_10_46_linear

def definition_10_46_plane (Φ : (R 2) → R 3) (p : R 2) :=
  range fun u => Φ p + fderiv ℝ Φ p u
noncomputable abbrev TangentPlane := @definition_10_46_plane

theorem definition_10_46_cross (h : DifferentiableAt ℝ Φ p) :
    N Φ p = (tanv Φ p 0) ⨯₃ (tanv Φ p 1) := by
  simp [definition_10_46,definition_10_11_matrix _ h,Matrix.det_fin_two,
    cross_apply,definition_10_46_tangent,mul_comm]
noncomputable abbrev NormalCrossProduct := @definition_10_46_cross

theorem definition_10_46_rank (h : DifferentiableAt ℝ Φ p) :
    N Φ p ≠ 0 ↔ LinearIndependent ℝ ![tanv Φ p 0,tanv Φ p 1] := by
  rw [definition_10_46_cross h,crossProduct_ne_zero_iff_linearIndependent]
noncomputable abbrev RegularNormal := @definition_10_46_rank

theorem definition_10_46_perp (h : DifferentiableAt ℝ Φ p)
    {x : R 3} (m : x ∈ definition_10_46_plane Φ p) :
    (x - Φ p) ⬝ᵥ N Φ p = 0 := by
  obtain ⟨u,rfl⟩ := m
  rw [add_sub_cancel_left,definition_10_46_cross h,definition_10_46_linear,
    add_dotProduct,smul_dotProduct,smul_dotProduct,dot_self_cross,dot_cross_self]
  simp
noncomputable abbrev NormalToPlane := @definition_10_46_perp

theorem definition_10_46_det (h : DifferentiableAt ℝ Φ p) :
    Matrix.det ![tanv Φ p 0,tanv Φ p 1,N Φ p] = len (N Φ p) ^ 2 := by
  rw [← triple_product_eq_det,← triple_product_permutation (N Φ p),helper_length_sq,
    ← definition_10_46_cross h]
noncomputable abbrev NormalDeterminant := @definition_10_46_det

theorem definition_10_46_positive (h : DifferentiableAt ℝ Φ p)
    (q : LinearIndependent ℝ ![tanv Φ p 0,tanv Φ p 1]) :
    0 < Matrix.det ![tanv Φ p 0,tanv Φ p 1,N Φ p] := by
  rw [definition_10_46_det h]
  exact sq_pos_of_pos (norm_pos_iff.mpr fun e => (definition_10_46_rank h).mpr q
    (congrArg WithLp.ofLp e))
noncomputable abbrev PositiveTangentFrame := @definition_10_46_positive

theorem definition_10_46_gram (h : DifferentiableAt ℝ Φ p) :
    let a := tanv Φ p 0
    let b := tanv Φ p 1
    √((a ⬝ᵥ a)*(b ⬝ᵥ b) - (a ⬝ᵥ b)^2) = len (N Φ p) := by
  intro a b
  have e : len (N Φ p)^2 = (a ⬝ᵥ a)*(b ⬝ᵥ b) - (a ⬝ᵥ b)^2 := by
    rw [helper_length_sq,definition_10_46_cross h,cross_dot_cross]
    simp [a,b,pow_two,dotProduct_comm]
  rw [← e,helper_length,Real.sqrt_sq (norm_nonneg _)]
noncomputable abbrev TangentParallelogram := @definition_10_46_gram

theorem definition_10_46_affine (D : Set (R 2)) (q : R 3) (L : (R 2) →L[ℝ] (R 3)) :
    definition_10_46_area (fun x => q + L x) D =
    len (N (fun x => q + L x) 0) * volume.real D := by
  have e (x : R 2) : HasFDerivAt (fun y => q + L y) L x := L.hasFDerivAt.const_add _
  have m (x : R 2) : N (fun y => q + L y) x = N (fun y => q + L y) 0 := by
    rw [definition_10_46_cross (e x).differentiableAt,definition_10_46_cross (e 0).differentiableAt]
    simp [definition_10_46_tangent,(e _).fderiv]
  simp [definition_10_46_area,definition_10_46_integral,m,mul_comm]
noncomputable abbrev AffineSurfaceArea := @definition_10_46_affine

theorem helper_length_cont : Continuous len := by
  unfold helper_length
  fun_prop
noncomputable abbrev ContinuousLength := @helper_length_cont

theorem helper_normal_cont {D : Set (R 2)} (h : ∀ p ∈ D, ContDiffAt ℝ 1 Φ p) :
    ContinuousOn (N Φ) D := by
  have a (I : Fin 2 → Fin 3) : ContinuousOn (J I Φ) D := by
    intro p hp
    have g : ContDiffAt ℝ 1 (fun u i => Φ u (I i)) p :=
      contDiffAt_pi.mpr fun i => contDiffAt_pi.mp (h p hp) _
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp
      (g.continuousAt_fderiv one_ne_zero)).continuousWithinAt
  apply continuousOn_pi.mpr
  intro i
  fin_cases i <;> simp [definition_10_46] <;> exact a _
noncomputable abbrev ContinuousNormal := @helper_normal_cont

open BoxIntegral in
theorem helper_box_approx (B : Box (Fin 2)) (g : (R 2) → ℝ) (c : ContinuousOn g B.Icc)
    (l : IntegrationParams) :
    HasIntegral B l g ((volume : Measure (R 2)).toBoxAdditive.toSMul (E := ℝ))
      (∫ x in B.Icc, g x) := by
  have w := ContinuousOn.hasBoxIntegral (I := B) volume c l
  rw [setIntegral_congr_set (Box.coe_ae_eq_Icc B)] at w
  exact w
noncomputable abbrev BoxApproximation := @helper_box_approx

open BoxIntegral in
theorem definition_10_46_approx (B : Box (Fin 2)) (h : ∀ p ∈ B.Icc, ContDiffAt ℝ 1 Φ p)
    {f : (R 3) → ℝ} (c : ContinuousOn f (Φ '' B.Icc)) (l : IntegrationParams) :
    HasIntegral B l (fun p => f (Φ p) * len (N Φ p))
      ((volume : Measure (R 2)).toBoxAdditive.toSMul (E := ℝ)) (definition_10_46_integral Φ B.Icc f) := by
  apply helper_box_approx
  apply ContinuousOn.mul
  · exact c.comp (fun p hp => (h p hp).continuousAt.continuousWithinAt) (mapsTo_image _ _)
  exact helper_length_cont.comp_continuousOn (helper_normal_cont h)
noncomputable abbrev SurfaceRiemannSums := @definition_10_46_approx

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
