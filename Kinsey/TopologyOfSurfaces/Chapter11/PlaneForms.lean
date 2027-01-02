import Kinsey.TopologyOfSurfaces.Chapter11.GreenRegions
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap

/-! Green's theorem written with differential forms: the integral of a 1-form over the
boundary of a plane region is the integral of its differential over the region. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Complex Metric Set MeasureTheory Filter Topology
open scoped Real ContDiff
noncomputable section
namespace Green

abbrev PlaneForm (k : ℕ) := ℂ → ℂ [⋀^Fin k]→L[ℝ] ℝ

/-- The 1-form `P dx + Q dy`. -/
def oneForm (P Q : ℂ → ℝ) : PlaneForm 1 := fun z =>
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) (P z • reCLM + Q z • imCLM)

lemma oneForm_apply (P Q : ℂ → ℝ) (z : ℂ) (v : Fin 1 → ℂ) :
    oneForm P Q z v = P z * (v 0).re + Q z * (v 0).im := by
  simp [oneForm]

/-- The integral of a 1-form along a curve. -/
def formAlong (w : PlaneForm 1) (γ : ℝ → ℂ) : ℝ := ∫ t in (0:ℝ)..1, w (γ t) fun _ => deriv γ t

/-- The integral of a 1-form over the boundary of a region. -/
def Region.border (R : Region) (w : PlaneForm 1) : ℝ :=
  formAlong w R.outer + ∑ i, formAlong w (back (R.hole i))

/-- The integral of a 2-form over a region with the orientation of the plane. -/
def Region.area (R : Region) (w : PlaneForm 2) : ℝ := ∫ z in R.carrier, w z ![1,I]

lemma border_one (R : Region) (P Q : ℂ → ℝ) : R.border (oneForm P Q) = R.around P Q := by
  unfold Region.border Region.around formAlong along
  simp_rw [oneForm_apply]

lemma every_form (w : PlaneForm 1) :
    w = oneForm (fun z => w z fun _ => 1) (fun z => w z fun _ => I) := by
  funext z
  ext v
  rw [oneForm_apply]
  let l : ℂ →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).symm (w z)
  have hl (u : ℂ) : w z (fun _ => u) = l u := rfl
  have c : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
  rw [hl,hl]
  calc w z v = l (v 0) := congrArg (w z) c
    _ = l ((v 0).re • (1:ℂ) + (v 0).im • I) := by congr 1; simp
    _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; ring

lemma oneForm_diff {P Q : ℂ → ℝ} {z : ℂ} (hP : DifferentiableAt ℝ P z)
    (hQ : DifferentiableAt ℝ Q z) : DifferentiableAt ℝ (oneForm P Q) z := by
  let O : (ℂ →L[ℝ] ℝ) →L[ℝ] ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv
  exact O.differentiableAt.comp z ((hP.smul_const reCLM).add (hQ.smul_const imCLM))

/-- `d(P dx + Q dy) = (∂Q/∂x - ∂P/∂y) dx dy`. -/
theorem d_oneForm {P Q : ℂ → ℝ} {z : ℂ} (hP : DifferentiableAt ℝ P z)
    (hQ : DifferentiableAt ℝ Q z) (v : Fin 2 → ℂ) :
    extDeriv (oneForm P Q) z v =
      (dx Q z - dy P z) * ((v 0).re * (v 1).im - (v 0).im * (v 1).re) := by
  have part (u w : ℂ) : fderiv ℝ (fun x => oneForm P Q x fun _ => u) z w =
      fderiv ℝ P z w * u.re + fderiv ℝ Q z w * u.im := by
    simp_rw [oneForm_apply]
    have k := (hP.hasFDerivAt.mul_const u.re).add (hQ.hasFDerivAt.mul_const u.im)
    refine (congrArg (· w) k.fderiv).trans ?_
    simp [mul_comm]
  have split (f : ℂ → ℝ) (w : ℂ) : fderiv ℝ f z w = w.re * dx f z + w.im * dy f z := by
    have e : w = w.re • (1:ℂ) + w.im • I := by simp
    conv_lhs => rw [e,map_add,map_smul,map_smul]
    rfl
  rw [extDeriv_apply (oneForm_diff hP hQ),Fin.sum_univ_two]
  have a : (0 : Fin 2).removeNth v = fun _ : Fin 1 => v 1 := by
    funext i; rw [Subsingleton.elim i 0]; rfl
  have b : (1 : Fin 2).removeNth v = fun _ : Fin 1 => v 0 := by
    funext i; rw [Subsingleton.elim i 0]; rfl
  rw [a,b,part,part,split P,split P,split Q,split Q]
  simp
  ring
end Green

open Green

/-- Green's theorem is Stokes' theorem for a 1-form `ω = P dx + Q dy` in the plane:
`dω = (∂Q/∂x - ∂P/∂y) dx dy`, and the integral of `ω` over the boundary of a region is the
integral of `dω` over the region. -/
-- Continuous differentiability near the region is added because of Errata Kinsey-007.
theorem p250_l25 (R : Region) {U : Set ℂ} (hU : IsOpen U) (sub : R.carrier ⊆ U)
    {P Q : ℂ → ℝ} (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    (∀ z ∈ U, ∀ v, extDeriv (oneForm P Q) z v =
      (dx Q z - dy P z) * ((v 0).re * (v 1).im - (v 0).im * (v 1).re)) ∧
    R.border (oneForm P Q) = R.around P Q ∧
    R.area (extDeriv (oneForm P Q)) = ∫ z in R.carrier, dx Q z - dy P z ∧
    R.area (extDeriv (oneForm P Q)) = R.border (oneForm P Q) := by
  have dU {f : ℂ → ℝ} (hf : ContDiffOn ℝ 1 f U) {z} (hz : z ∈ U) : DifferentiableAt ℝ f z :=
    (hf.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
  have d : ∀ z ∈ U, ∀ v, extDeriv (oneForm P Q) z v =
      (dx Q z - dy P z) * ((v 0).re * (v 1).im - (v 0).im * (v 1).re) :=
    fun z hz => d_oneForm (dU hP hz) (dU hQ hz)
  have a : R.area (extDeriv (oneForm P Q)) = ∫ z in R.carrier, dx Q z - dy P z :=
    setIntegral_congr_fun R.compact.measurableSet fun z hz => by
      change extDeriv (oneForm P Q) z ![1,I] = _
      rw [d z (sub hz)]; simp
  exact ⟨d,border_one R P Q,a,by rw [a,border_one,theorem_11_27_corrected R hU sub hP hQ]⟩
abbrev GreenByForms := @p250_l25

/-- The same for an arbitrary 1-form near the region. -/
theorem stokes_region (R : Region) {U : Set ℂ} (hU : IsOpen U) (sub : R.carrier ⊆ U)
    {w : PlaneForm 1} (hw : ContDiffOn ℝ 1 w U) : R.area (extDeriv w) = R.border w := by
  have c (u : ℂ) : ContDiffOn ℝ 1 (fun z => w z fun _ => u) U :=
    (ContinuousAlternatingMap.apply ℝ ℂ ℝ (fun _ : Fin 1 => u)).contDiff.comp_contDiffOn hw
  rw [every_form w]
  exact (p250_l25 R hU sub (c 1) (c I)).2.2.2

end
end Kinsey.TopologyOfSurfaces.Chapter11
