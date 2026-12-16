import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.AnglePotential
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.ExactTransport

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

local notation "P" => helper_axis_radius
local notation "W" => (P ⁻¹' Ioi (0:ℝ))
local notation "A" => exercise_10_22_potential
local notation "B" => definition_10_42_line exercise_10_22_potential
local notation "pb" => definition_10_21
local notation "d" => definition_10_18

theorem helper_potential_scaling (x : R 3) {r : ℝ} (h : 0 < r) :
    A (r • x) = r⁻¹ • A x := by
  have a : P (r • x) = r^2 * P x := by simp [helper_axis_radius]; ring
  have b : ρ (r • x) = r^2 * ρ x := by simp [helper_radius]; ring
  funext i
  fin_cases i <;>
    simp [exercise_10_22_potential,helper_polar_factor,a,b,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq h.le,div_eq_mul_inv,mul_inv_rev]
    <;> field_simp <;> ring
noncomputable abbrev PotentialDegreeMinusOne := @helper_potential_scaling

theorem helper_pullback_dot (h : DifferentiableAt ℝ Φ u) (i : Fin 1 → Fin 2) :
    pb Φ B i u = A (Φ u) ⬝ᵥ fderiv ℝ Φ u (v (i 0)) := by
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun I => ?_
  rw [Fintype.prod_unique,definition_10_18_df]
  have e := hasFDerivAt_pi'.mp h.hasFDerivAt (I default)
  rw [e.fderiv]
  rfl
noncomputable abbrev PotentialPullbackEvaluation := @helper_pullback_dot

theorem helper_radial_pullback {f : (R 2) → ℝ} (c : DifferentiableAt ℝ f u)
    (p : 0 < f u) (i : Fin 1 → Fin 2) :
    pb (fun y => f y • Z y) B i u = pb Z B i u := by
  have z := helper_sphere_smooth.differentiable (by simp) u
  have a := c.hasFDerivAt.smul z.hasFDerivAt
  change HasFDerivAt (fun y => f y • Z y) _ u at a
  rw [helper_pullback_dot a.differentiableAt,helper_pullback_dot z,a.fderiv,helper_potential_scaling _ p]
  have e : A (Z u) ⬝ᵥ Z u = 0 := by
    simp [exercise_10_22_potential,dotProduct,Fin.sum_univ_three]; ring
  simp [smul_dotProduct,dotProduct_add,dotProduct_smul,e,p.ne']
noncomputable abbrev RadialPullbackInvariant := @helper_radial_pullback

theorem helper_flux_primitive (o : IsOpen E) (c : ContDiffOn ℝ 2 Φ E) (t : MapsTo Φ E W)
    (p : u ∈ E) :
    helper_value (pb Φ ζ) u (fun j => v j) = helper_value (d (pb Φ B)) u (fun j => v j) := by
  have b := helper_field_smooth helper_potential_smooth
  have a := helper_pullback_eq o t c exercise_10_22_e.2
  have w := theorem_10_22_c o helper_axis_open t c b
  have z := definition_10_18_continuous o (helper_pullback_regular o helper_axis_open t c b)
  have g := definition_10_21_continuous o (c.of_le (by simp)) t
    (fun I => (exercise_10_22.2.1 I).continuousOn.mono
      (show W ⊆ ({0}ᶜ : Set (R 3)) from fun x hx m => by
        have e := helper_axis_positive hx
        rw [show x = 0 from m] at e; simp [helper_radius] at e))
  exact helper_eq_values o g z (fun D₀ Y h m r => (a D₀ Y h m r).trans (w D₀ Y h m r).symm) p _
noncomputable abbrev PulledPrimitiveDensity := @helper_flux_primitive

theorem exercise_10_22_f {a b : R 2} (s : Icc a b ⊆ D)
    {f : (R 2) → ℝ} (p : ∀ x ∈ Icc a b, 0 < f x) (c : ∀ x ∈ Icc a b, ContDiffAt ℝ 2 f x) :
    F ζ (Icc a b) (fun x => f x • Z x) = F ζ (Icc a b) Z := by
  let T := fun x => f x • Z x
  let V := interior (Icc a b)
  have o : IsOpen V := isOpen_interior
  have r : V ⊆ Icc a b := interior_subset
  have g : ContDiffOn ℝ 2 T V :=
    fun x hx => ((c x (r hx)).smul helper_sphere_smooth.contDiffAt).contDiffWithinAt
  have z : MapsTo Z V W := by
    intro x hx
    have a := interior_mono s hx
    rw [show D = Set.univ.pi (fun i => Icc (0:ℝ) (![π,2*π] i)) by
      ext y; simp; intros; rfl,interior_pi_set (finite_univ)] at a
    have j : x 0 ∈ Ioo (0:ℝ) π := by simpa [interior_Icc] using a 0 (mem_univ _)
    change 0 < P (Z x)
    simp only [helper_axis_radius,example_10_32,Matrix.cons_val_zero,Matrix.cons_val_one,
      mul_pow,← mul_add,cos_sq_add_sin_sq,mul_one]
    exact pow_pos (sin_pos_of_pos_of_lt_pi j.1 j.2) _
  have t : MapsTo T V W := by
    intro x hx
    change 0 < P (f x • Z x)
    rw [show P (f x • Z x) = f x ^ 2 * P (Z x) by simp [helper_axis_radius]; ring]
    exact mul_pos (pow_pos (p x (r hx)) _) (z hx)
  have q : ∀ x ∈ Icc a b, DifferentiableAt ℝ T x :=
    fun x hx => ((c _ hx).differentiableAt (by simp)).smul
      (helper_sphere_smooth.differentiable (by simp) x)
  rw [theorem_10_24 q measurableSet_Icc,
    theorem_10_24 (fun x _ => helper_sphere_smooth.differentiable (by simp) x) measurableSet_Icc]
  apply integral_congr_ae
  have l := (convex_Icc (𝕜 := ℝ) a b).addHaar_frontier volume
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae
    (show ∀ᵐ x ∂volume, x ∉ frontier (Icc a b) by simpa [ae_iff] using l)] with x hx k
  have h : x ∈ V := Classical.byContradiction fun y => k ⟨subset_closure hx,y⟩
  have e (I : Fin 1 → Fin 2) : pb T B I =ᶠ[𝓝 x] pb Z B I := by
    filter_upwards [o.mem_nhds h] with y hy
    exact helper_radial_pullback ((c y (r hy)).differentiableAt (by simp)) (p y (r hy)) I
  simp only [definition_10_11_matrix _ differentiableAt_id,fderiv_id,
    ContinuousLinearMap.id_apply,id_eq]
  refine (helper_flux_primitive o g t h).trans (Eq.trans ?_
    (helper_flux_primitive o helper_sphere_smooth.contDiffOn z h).symm)
  simp only [helper_value,definition_10_18,fun I => (e I).fderiv_eq (𝕜 := ℝ)]
noncomputable abbrev SolidAngleBoundaryProof := @exercise_10_22_f

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
