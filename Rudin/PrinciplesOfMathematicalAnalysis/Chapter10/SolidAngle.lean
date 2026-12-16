import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.FluxObstruction
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.VectorIntegral

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function Real
open scoped Matrix
local notation "R" n:max => Fin n → ℝ
local notation "v" i:max => (Pi.single i (1:ℝ))
local notation "N" => definition_10_46
local notation "ζ" => example_10_37
local notation "Z" => example_10_32
local notation "D" => Icc (0 : R 2) ![π,2*π]
local notation "F" => definition_10_11_integral
local notation "ρ" => helper_radius
variable {E : Set (R 2)} {Φ : (R 2) → R 3} {u : R 2}

theorem exercise_10_22 : definition_10_34_closed ({0}ᶜ : Set (R 3)) ζ :=
  example_10_37_closed
noncomputable abbrev SolidAngleClosedExercise := @exercise_10_22

theorem helper_radial_integral (m : MeasurableSet E) (h : ∀ p ∈ E, DifferentiableAt ℝ Φ p) :
    F ζ E Φ = ∫ p in E, (Φ p ⬝ᵥ N Φ p) / (ρ (Φ p) * √(ρ (Φ p))) := by
  have e : ζ = definition_10_42_flux (fun x j => helper_flux j x) := by
    funext I x; unfold example_10_37 definition_10_42_flux; split_ifs <;> rfl
  rw [e,definition_10_49 _ m h]
  apply setIntegral_congr_fun m
  intro p _
  simp [dotProduct,helper_flux,div_mul_eq_mul_div,Finset.sum_div]
noncomputable abbrev RadialFluxIntegral := @helper_radial_integral

theorem helper_sphere_normal (p : R 2) : N Z p = sin (p 0) • Z p := by
  rw [definition_10_46_cross (helper_sphere_smooth.differentiable (by simp) p)]
  obtain ⟨a,b⟩ := helper_sphere_partials p
  simp only [definition_10_46_tangent,a,b]
  funext i
  fin_cases i <;> simp [cross_apply,example_10_32] <;> try ring
  linear_combination cos (p 0) * sin (p 0) * sin_sq_add_cos_sq (p 1)
noncomputable abbrev SphereOrientedAreaVector := @helper_sphere_normal

theorem exercise_10_22_b (m : MeasurableSet E) (s : E ⊆ D) :
    F ζ E Z = (∫ p in E, sin (p 0)) ∧
    F ζ E Z = definition_10_46_area Z E := by
  have e : F ζ E Z = ∫ p in E, sin (p 0) :=
    setIntegral_congr_fun m fun p _ => example_10_37_density p
  refine ⟨e,e.trans ?_⟩
  apply setIntegral_congr_fun m
  intro p hp
  have a : 0 ≤ sin (p 0) := sin_nonneg_of_nonneg_of_le_pi ((s hp).1 0) ((s hp).2 0)
  have b : Z p ⬝ᵥ Z p = 1 := by
    simpa [helper_radius,dotProduct,Fin.sum_univ_three,sq,add_assoc] using helper_sphere_radius p
  have h : 0 ≤ helper_length (N Z p) := norm_nonneg _
  have k := helper_length_sq (N Z p)
  rw [helper_sphere_normal,smul_dotProduct,dotProduct_smul,b] at k
  simp only [smul_eq_mul,mul_one] at k
  simp only [Pi.one_apply,one_mul,helper_sphere_normal] at *
  nlinarith
noncomputable abbrev RestrictedSphereArea := @exercise_10_22_b

theorem helper_radial_scale {f : (R 2) → ℝ} (h : DifferentiableAt ℝ Φ u)
    (d : DifferentiableAt ℝ f u) :
    let T := fun y => f y • Φ y
    (T u ⬝ᵥ N T u) = f u ^ 3 * (Φ u ⬝ᵥ N Φ u) := by
  intro T
  have a := d.hasFDerivAt.smul h.hasFDerivAt
  change HasFDerivAt T _ u at a
  rw [definition_10_46_cross a.differentiableAt,definition_10_46_cross h]
  have b (i : Fin 2) : definition_10_46_tangent T u i =
      f u • definition_10_46_tangent Φ u i + fderiv ℝ f u (v i) • Φ u := by
    unfold definition_10_46_tangent
    rw [a.fderiv]
    rfl
  rw [b,b]
  simp [T,cross_apply,dotProduct,Fin.sum_univ_three]
  ring
noncomputable abbrev ScaledSurfaceTripleProduct := @helper_radial_scale

theorem exercise_10_22_d (m : MeasurableSet E) (s : E ⊆ D)
    {f : (R 2) → ℝ} (p : ∀ x ∈ E, 0 < f x) (c : ∀ x ∈ E, DifferentiableAt ℝ f x) :
    F ζ E (fun x => f x • Z x) = F ζ E Z := by
  have d := helper_sphere_smooth.differentiable (by simp)
  rw [helper_radial_integral (Φ := fun x => f x • Z x) m (fun x h => (c x h).smul (d x)),helper_radial_integral m (fun x _ => d x)]
  apply setIntegral_congr_fun m
  intro x hx
  have a : ρ (f x • Z x) = f x ^ 2 := by
    have e := helper_sphere_radius x
    simp [helper_radius,mul_pow] at e ⊢
    linear_combination (f x)^2 * e
  have b := helper_radial_scale (d x) (c x hx)
  dsimp only at b ⊢
  rw [b,a,Real.sqrt_sq (p x hx).le,helper_sphere_radius,Real.sqrt_one]
  have k := p x hx
  field_simp
noncomputable abbrev RadialProjectionFlux := @exercise_10_22_d

theorem exercise_10_22_c {g : ℝ → ℝ} {h : ℝ → R 3}
    (a : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ g t)
    (b : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ h t) :
    F ζ (Icc (0 : R 2) 1) (fun u => g (u 1) • h (u 0)) = 0 := by
  let Y := fun u : R 2 => h (u 0)
  let f := fun u : R 2 => g (u 1)
  have d (u : R 2) (p : u ∈ Icc 0 1) : DifferentiableAt ℝ f u :=
    (a _ ⟨p.1 1,p.2 1⟩).comp u (differentiableAt_apply _ _)
  have c (u : R 2) (p : u ∈ Icc 0 1) : DifferentiableAt ℝ Y u :=
    (b _ ⟨p.1 0,p.2 0⟩).comp u (differentiableAt_apply _ _)
  rw [helper_radial_integral (Φ := fun u => f u • Y u) measurableSet_Icc
    (fun u p => (d u p).smul (c u p))]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro u p
  have e : definition_10_46_tangent Y u 1 = 0 := by
    have l := (b _ ⟨p.1 0,p.2 0⟩).hasFDerivAt.comp u (hasFDerivAt_apply (𝕜 := ℝ) 0 u)
    change HasFDerivAt Y _ u at l
    rw [definition_10_46_tangent,l.fderiv]
    simp
  have w := helper_radial_scale (c u p) (d u p)
  dsimp only at w ⊢
  rw [w,definition_10_46_cross (c u p),e]
  simp
noncomputable abbrev ConeFluxZero := @exercise_10_22_c

theorem exercise_10_22_g : ¬definition_10_34 ({0}ᶜ : Set (R 3)) ζ :=
  example_10_37_nonexact
noncomputable abbrev SolidAngleNonexactExercise := @exercise_10_22_g

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
