import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.SolidTorus
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.BallForm
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Square

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ}
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "Q" => example_10_4_simplex

local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral

open Real
variable {a b : ℝ}


local notation "K" => example_10_47_cell
local notation "T" => example_10_47

theorem example_10_47_positive (h : a < b) {x : R 3} (hx : x ∈ K a) :
    0 ≤ (fderiv ℝ (T b) x).det ∧ (0 < (fderiv ℝ (T b) x).det ↔ 0 < x 0) := by
  rw [example_10_47_det]
  have p := helper_torus_positive h (show x 0 ∈ Icc 0 a from ⟨hx.1 0,hx.2 0⟩) (x 1)
  exact ⟨mul_nonneg (hx.1 0) p.le,mul_pos_iff_of_pos_right p⟩
noncomputable abbrev TubeJacobianSign := @example_10_47_positive

theorem helper_interior_volume {D : Set (R k)} {g : (R k) → R k}
    (s : Convex ℝ D) (c : Differentiable ℝ g) (j : InjOn g (interior D))
    (p : ∀ x ∈ D, 0 ≤ (fderiv ℝ g x).det) :
    volume.real (g '' D) = ∫ x in D, (fderiv ℝ g x).det := by
  have z := s.addHaar_frontier volume
  have e : D =ᵐ[volume] interior D := by
    filter_upwards [show ∀ᵐ x ∂volume, x ∉ frontier D by simpa [ae_iff] using z] with x hx
    exact propext ⟨fun a => Classical.byContradiction (fun b => hx ⟨subset_closure a,b⟩),fun b => interior_subset b⟩
  have q := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume c.differentiableOn z
  have u : g '' D =ᵐ[volume] g '' interior D := by
    filter_upwards [show ∀ᵐ x ∂volume, x ∉ g '' frontier D by simpa [ae_iff] using! q] with x hx
    apply propext
    refine ⟨?_,fun h => image_mono interior_subset h⟩
    rintro ⟨y,h,rfl⟩
    refine ⟨y,?_,rfl⟩
    by_contra b
    exact hx ⟨y,⟨subset_closure h,b⟩,rfl⟩
  rw [Measure.real,measure_congr u,setIntegral_congr_set e]
  have w := integral_image_eq_integral_abs_det_fderiv_smul volume isOpen_interior.measurableSet
    (f' := fderiv ℝ g) (fun x _ => (c x).hasFDerivAt.hasFDerivWithinAt) j (fun _ => (1:ℝ))
  rw [setIntegral_const,smul_eq_mul,mul_one] at w
  rw [show (volume (g '' interior D)).toReal = _ from w]
  apply setIntegral_congr_fun isOpen_interior.measurableSet
  intro x hx
  simp [abs_of_nonneg (p x (interior_subset hx))]
noncomputable abbrev VolumeByInteriorJacobian := @helper_interior_volume

theorem example_10_47_volume (ha : 0 < a) (h : a < b) :
    volume.real (T b '' K a) = 2 * π^2 * a^2 * b := by
  rw [helper_interior_volume (D := K a) (convex_Icc _ _) ((helper_torus_smooth b).differentiable (by simp))
    (example_10_47_injective h) (fun _ hx => (example_10_47_positive h hx).1)]
  let v : R 3 := ![a,2*π,2*π]
  let μ := fun i => volume.restrict (Icc 0 (v i))
  have e : volume.restrict (K a) = Measure.pi μ := by
    rw [show K a = Set.univ.pi (fun i => Icc 0 (v i)) by
      ext y; simp [example_10_47_cell,v]; intros; rfl,volume_pi,Measure.restrict_pi_pi]
  let f : Fin 3 → ℝ → ℝ := ![fun x => x,fun _ => b,fun _ => 1]
  let g : Fin 3 → ℝ → ℝ := ![fun x => x^2,sin,fun _ => 1]
  have u (x : R 3) : (fderiv ℝ (T b) x).det =
      (∏ i, f i (x i)) + ∏ i, g i (x i) := by
    simp [example_10_47_det,f,g,Fin.prod_univ_succ]
    ring
  have p (x : R 3) : ∏ i, f i (x i) = x 0 * b := by simp [f,Fin.prod_univ_succ]
  have q (x : R 3) : ∏ i, g i (x i) = (x 0)^2*sin (x 1) := by simp [g,Fin.prod_univ_succ]
  have A : IntegrableOn (fun x : R 3 => ∏ i, f i (x i)) (K a) := by
    simp_rw [p]; apply ContinuousOn.integrableOn_compact isCompact_Icc; fun_prop
  have B : IntegrableOn (fun x : R 3 => ∏ i, g i (x i)) (K a) := by
    simp_rw [q]; apply ContinuousOn.integrableOn_compact isCompact_Icc; fun_prop
  simp_rw [u]
  rw [integral_add A B,e,integral_fintype_prod_eq_prod,integral_fintype_prod_eq_prod]
  have l (i : Fin 3) (z : ℝ → ℝ) : (∫ t, z t ∂μ i) = ∫ t in (0:ℝ)..v i, z t := by
    have p : 0 ≤ v i := by fin_cases i <;> simp [v] <;> positivity
    rw [intervalIntegral.integral_of_le p]
    exact integral_Icc_eq_integral_Ioc
  simp_rw [l]
  simp [Fin.prod_univ_succ,g,f,v,integral_pow,integral_id]
  <;> ring
noncomputable abbrev SolidTorusVolume := @example_10_47_volume

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
