import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.AreaElement
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Curl

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function MeasureTheory
local notation "R" n:max => Fin n → ℝ
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "d" => definition_10_18
local notation "eqf" => definition_10_13
local notation "valf" => helper_value
variable {E : Set (R 3)} {F G : (R 3) → R 3} {u : (R 3) → ℝ}


local notation "lf" => definition_10_42_line
local notation "ff" => definition_10_42_flux
local notation "grad" => definition_10_42_grad
local notation "curl" => definition_10_42_curl
local notation "divg" => definition_10_42_div
local notation "M" => helper_minor

open scoped Matrix
local notation "N" => definition_10_46
local notation "len" => helper_length
local notation "J" => definition_10_11_jacobian
local notation "IntF" => definition_10_11_integral
local notation "Q" => example_10_4_simplex
variable {γ : ℝ → R 3} {Φ : (R 2) → R 3} {D : Set (R 2)}

def definition_10_48 (γ : ℝ → R 3) := deriv γ
noncomputable abbrev CurveTangent := @definition_10_48

def definition_10_48_unit (x : R 3) : R 3 :=
  if x = 0 then vec 0 else (len x)⁻¹ • x
noncomputable abbrev ChosenDirection := @definition_10_48_unit
local notation "dir" => definition_10_48_unit

theorem helper_length_pos {x : R 3} (h : x ≠ 0) : 0 < len x :=
  norm_pos_iff.mpr fun e => h (congrArg WithLp.ofLp e)
noncomputable abbrev PositiveEuclideanLength := @helper_length_pos

theorem definition_10_48_length (x : R 3) : len (dir x) = 1 := by
  unfold definition_10_48_unit
  split
  · simp [helper_length,EuclideanSpace.norm_eq,Fin.sum_univ_three,Pi.single_apply]
  next h =>
    have a := helper_length_pos h
    rw [helper_length,WithLp.toLp_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr a),
      ← helper_length,inv_mul_cancel₀ a.ne']
noncomputable abbrev DirectionUnit := @definition_10_48_length

theorem definition_10_48_factor (x : R 3) : len x • dir x = x := by
  unfold definition_10_48_unit
  split
  next h => simp [h,helper_length]
  next h => exact smul_inv_smul₀ (helper_length_pos h).ne' _
noncomputable abbrev DirectionFactorization := @definition_10_48_factor

theorem definition_10_48_dot (F : (R 3) → R 3) (h : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ γ t) :
    IntF (lf F) ((fun u : R 1 => u 0) ⁻¹' Icc 0 1) (fun u => γ (u 0)) =
    ∫ t in (0:ℝ)..1, F (γ t) ⬝ᵥ definition_10_48 γ t := by
  rw [definition_10_11_line _ zero_le_one (fun t ht i => differentiableAt_pi.mp (h t ht) i)]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro t ht
  apply Finset.sum_congr rfl
  intro i _
  have e : deriv (fun s => γ s i) t = deriv γ t i :=
    (((ContinuousLinearMap.proj i : (R 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      (h t ht).hasDerivAt)).deriv
  rw [e]
  rfl
noncomputable abbrev CirculationDotProduct := @definition_10_48_dot

theorem helper_direction_dot (x y : R 3) : x ⬝ᵥ y = (x ⬝ᵥ dir y) * len y := by
  rw [mul_comm,← smul_eq_mul,← dotProduct_smul,definition_10_48_factor]
noncomputable abbrev UnitComponentDensity := @helper_direction_dot

theorem definition_10_48_integral (F : (R 3) → R 3)
    (h : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ γ t) :
    IntF (lf F) ((fun u : R 1 => u 0) ⁻¹' Icc 0 1) (fun u => γ (u 0)) =
    ∫ t in (0:ℝ)..1, (F (γ t) ⬝ᵥ dir (deriv γ t)) * len (deriv γ t) := by
  rw [definition_10_48_dot F h]
  exact intervalIntegral.integral_congr (fun t _ => helper_direction_dot _ _)
noncomputable abbrev TangentialIntegral := @definition_10_48_integral

theorem definition_10_48_image {X : Type*} {D : Set X} {g : X → R 3}
    (h : InjOn g D) (v : X → R 3) :
    ∃ t : (R 3) → R 3, ∀ x ∈ D, t (g x) = v x := by
  classical
  let f : D → R 3 := fun x => g x
  have j : Injective f := fun x y e => Subtype.ext (h x.property y.property e)
  exact ⟨extend f (fun x => v x) 0,fun x hx => j.extend_apply _ _ ⟨x,hx⟩⟩
noncomputable abbrev DirectionOnImage := @definition_10_48_image

theorem definition_10_49 (F : (R 3) → R 3) (m : MeasurableSet D)
    (h : ∀ p ∈ D, DifferentiableAt ℝ Φ p) :
    IntF (ff F) D Φ = ∫ p in D, F (Φ p) ⬝ᵥ N Φ p := by
  apply setIntegral_congr_fun m
  intro p hp
  have e := helper_axial_eval (B := ff F) (Φ p) (fun i => fderiv ℝ Φ p (vec i))
  rw [helper_axial_flux] at e
  simp only [definition_10_46,definition_10_11_matrix _ (h p hp),dotProduct,Fin.sum_univ_three,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  exact e
noncomputable abbrev FluxDotProduct := @definition_10_49

def definition_10_49_normal (Φ : (R 2) → R 3) (p : R 2) := dir (N Φ p)
noncomputable abbrev UnitNormal := @definition_10_49_normal

theorem definition_10_49_integral (F : (R 3) → R 3) (m : MeasurableSet D)
    (h : ∀ p ∈ D, DifferentiableAt ℝ Φ p) :
    IntF (ff F) D Φ =
      ∫ p in D, (F (Φ p) ⬝ᵥ definition_10_49_normal Φ p) * len (N Φ p) := by
  rw [definition_10_49 F m h]
  exact setIntegral_congr_fun m fun p _ => helper_direction_dot _ _
noncomputable abbrev NormalAreaIntegral := @definition_10_49_integral

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
