import Zoerich.MathematicalAnalysis1.AppendixF.Regularity
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Tactic.LinearCombination

namespace Zoerich.MathematicalAnalysis1.AppendixF
noncomputable section
open Filter Topology ContinuousLinearMap

section Chain
variable {𝕜 X Y Z : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
  {F : X × Y → Z} {f : X → Y} {a : X}

private lemma firstZero (c : DifferentiableAt 𝕜 F (a,f a)) (d : DifferentiableAt 𝕜 f a)
    (r : ∀ᶠ x in 𝓝 a, F (x,f x) = 0) (v : X) :
    fderiv 𝕜 F (a,f a) (v, fderiv 𝕜 f a v) = 0 := by
  have h := c.hasFDerivAt.comp a ((hasFDerivAt_id a).prodMk d.hasFDerivAt)
  have z := h.unique ((hasFDerivAt_const (𝕜 := 𝕜) (0:Z) a).congr_of_eventuallyEq r)
  exact DFunLike.congr_fun z v

private lemma secondZero (c : ContDiffAt 𝕜 2 F (a,f a)) (d : ContDiffAt 𝕜 2 f a)
    (r : ∀ᶠ x in 𝓝 a, F (x,f x) = 0) (u v : X) :
    fderiv 𝕜 F (a,f a) (0, fderiv 𝕜 (fderiv 𝕜 f) a u v) +
      fderiv 𝕜 (fderiv 𝕜 F) (a,f a) (u, fderiv 𝕜 f a u) (v, fderiv 𝕜 f a v) = 0 := by
  have dc := (c.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have dd := (d.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have df := (d.differentiableAt (by norm_num)).hasFDerivAt
  have dg := (hasFDerivAt_id a).prodMk df
  have dh := (hasFDerivAt_const (𝕜 := 𝕜) v a).prodMk
    (dd.hasFDerivAt.clm_apply (hasFDerivAt_const v a))
  have h := (dc.hasFDerivAt.comp a dg).clm_apply dh
  have t : Tendsto (fun x => (x,f x)) (𝓝 a) (𝓝 (a,f a)) :=
    tendsto_id.prodMk_nhds d.continuousAt.tendsto
  have zero : ∀ᶠ x in 𝓝 a, fderiv 𝕜 F (x,f x) (v,fderiv 𝕜 f x v) = 0 := by
    filter_upwards [t.eventually (c.eventually (by simp)), d.eventually (by simp),
      eventually_eventually_nhds.mpr r] with x c' d' r'
    exact firstZero (c'.differentiableAt (by norm_num))
      (d'.differentiableAt (by norm_num)) r' v
  have eq := h.unique ((hasFDerivAt_const (𝕜 := 𝕜) (0:Z) a).congr_of_eventuallyEq zero)
  simpa [Function.comp_def] using DFunLike.congr_fun eq u

end Chain

theorem problem_f_4_a {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F : X × Y → Z} {f : X → Y} {a : X}
    (b : Branch F f a) (i : (vertical F (a,f a)).IsInvertible)
    (c : ContDiffAt ℝ 2 F (a,f a)) (u v : X) :
    fderiv ℝ (fderiv ℝ f) a u v =
      -(vertical F (a,f a)).inverse (fderiv ℝ (fderiv ℝ F) (a,f a)
        (u, slope F f a u) (v, slope F f a v)) := by
  have d : ContDiffAt ℝ 2 f a := by
    simpa using p614_l05 b i (k := 2) (by decide) (by simpa using c)
  have z := secondZero c d b.roots u v
  have l := c.differentiableAt (by norm_num)
  have e : fderiv ℝ f a = slope F f a := (equation_f_14 b l i).fderiv
  have k (y : Y) : fderiv ℝ F (a,f a) (0,y) = vertical F (a,f a) y :=
    (DFunLike.congr_fun (blockEq l).2 y).symm
  rw [k, e] at z
  rw [← map_neg, eq_comm, i.inverse_apply_eq]
  exact (eq_neg_of_add_eq_zero_left z).symm
abbrev ImplicitHessianOnTwoDisplacements := @problem_f_4_a

theorem problem_f_4_b {𝕜 : Type*} [RCLike 𝕜] {F : 𝕜 × 𝕜 → 𝕜} {f : 𝕜 → 𝕜} {a : 𝕜}
    (c : ContDiffAt 𝕜 2 F (a,f a)) (ct : ContinuousAt f a)
    (r : ∀ᶠ x in 𝓝 a, F (x,f x) = 0)
    (i : fderiv 𝕜 F (a,f a) (0,1) ≠ 0) :
    let D := fderiv 𝕜 F (a,f a)
    let H := fderiv 𝕜 (fderiv 𝕜 F) (a,f a)
    let x : 𝕜 × 𝕜 := (1,0)
    let y : 𝕜 × 𝕜 := (0,1)
    fderiv 𝕜 (fderiv 𝕜 f) a 1 1 =
      -(H x x * (D y)^2 - 2 * H x y * D x * D y + H y y * (D x)^2) / (D y)^3 := by
  intro D H x y
  have d : ContDiffAt 𝕜 2 f a := by
    let L := D ∘L inr 𝕜 𝕜 𝕜
    have ne : L 1 ≠ 0 := i
    have scale (t : 𝕜) : L t = t * L 1 := by simpa using L.map_smul t 1
    have inv : L.IsInvertible := by
      apply IsInvertible.of_inverse (g := (L 1)⁻¹ • ContinuousLinearMap.id 𝕜 𝕜) <;>
        ext t <;> simp only [comp_apply,smul_apply,id_apply,smul_eq_mul] <;>
        rw [scale] <;> field_simp
    have s := c.hasStrictFDerivAt (by norm_num)
    let φ := s.implicitFunctionDataOfProdDomain inv
    have h : ContDiffAt 𝕜 2 φ.implicitFunction.uncurry (F (a,f a),a) :=
      ImplicitFunctionData.contDiffAt_implicitFunction (φ := φ) c contDiffAt_fst (by norm_num)
    have step : ContDiffAt 𝕜 2 (s.implicitFunctionOfProdDomain inv) a :=
      (h.comp a ((contDiffAt_const (c := F (a,f a))).prodMk contDiffAt_id)).snd
    apply step.congr_of_eventuallyEq
    filter_upwards [r, (tendsto_id.prodMk_nhds ct.tendsto).eventually
      (s.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv)] with t z eq
    exact (eq.mp (z.trans r.self_of_nhds.symm)).symm
  let p := fderiv 𝕜 f a 1
  let q := fderiv 𝕜 (fderiv 𝕜 f) a 1 1
  have tangent : ((1,p) : 𝕜 × 𝕜) = x + p • y := by ext <;> simp [x,y]
  have vertical' : ((0,q) : 𝕜 × 𝕜) = q • y := by ext <;> simp [y]
  have t : D (1,p) = 0 :=
    firstZero (c.differentiableAt (by norm_num)) (d.differentiableAt (by norm_num)) r 1
  have z : D (0,q) + H (1,p) (1,p) = 0 := secondZero c d r 1 1
  have symm : H y x = H x y := (c.isSymmSndFDerivAt (by simp)).eq y x
  rw [tangent, map_add, map_smul, smul_eq_mul] at t
  rw [tangent, vertical'] at z
  simp only [map_smul, map_add, add_apply, smul_apply, smul_eq_mul, symm] at z
  have ne : D y ≠ 0 := i
  have ep : p = -D x / D y := (eq_div_iff ne).mpr (by linear_combination t)
  rw [ep] at z
  change q = _
  field_simp at z ⊢
  <;> linear_combination z
abbrev RealOrComplexScalarImplicitCurvature := @problem_f_4_b

end
end Zoerich.MathematicalAnalysis1.AppendixF
