import Lebl.BasicAnalysis2.Chapter08.Higher
import Lebl.BasicAnalysis2.Chapter08.Charts
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter08
open Set Filter Real Metric
open scoped Topology Matrix ContDiff
variable {f : E 2 → ℝ}

private def Hess (f : E 2 → ℝ) := fderiv ℝ (fderiv ℝ f) 0

private theorem derivSmooth (c : ContDiff ℝ 2 f) : ContDiff ℝ 1 (fderiv ℝ f) :=
  c.fderiv_right (by norm_num)

private theorem entry (c : ContDiff ℝ 2 f) (i j : Fin 2) :
    Mixed f i j 0 = Hess f (axis i) (axis j) := by
  have e : (fun z => part f z j) = fun z => fderiv ℝ f z (axis j) :=
    funext fun z => ((c.differentiable (by norm_num) z).hasFDerivAt.hasLineDerivAt _).lineDeriv
  have d := ((derivSmooth c).differentiable one_ne_zero 0).hasFDerivAt.clm_apply
    (hasFDerivAt_const (axis j) (0:E 2))
  unfold Mixed p060_l06
  rw [e,part,(d.hasLineDerivAt _).lineDeriv]
  simp [Hess]

private theorem expansion (c : ContDiff ℝ 2 f) (x y : E 2) :
    Hess f x y = Mixed f 0 0 0*x 0*y 0 +
      Mixed f 0 1 0*(x 0*y 1+x 1*y 0) + Mixed f 1 1 0*x 1*y 1 := by
  have s : Mixed f 1 0 0 = Mixed f 0 1 0 :=
    proposition_8_6_2 isOpen_univ ((p060_l51 isOpen_univ 2).mpr c.contDiffOn) (mem_univ _) 1 0
  have e (z : E 2) : z 0 • axis 0 + z 1 • axis 1 = z := by
    simpa [Fin.sum_univ_two] using p012_l38 z
  calc
    Hess f x y = Hess f (x 0 • axis 0+x 1 • axis 1) (y 0 • axis 0+y 1 • axis 1) := by rw [e,e]
    _ = _ := by
      simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
        smul_eq_mul,← entry c,s]
      ring

private theorem transport (c : ContDiff ℝ 2 f) (A : E 2 →L[ℝ] E 2) (x y : E 2) :
    Hess (f ∘ A) x y = Hess f (A x) (A y) := by
  have e : fderiv ℝ (f ∘ A) = fun z => (fderiv ℝ f (A z)).comp A :=
    funext fun z => ((c.differentiable (by norm_num) (A z)).hasFDerivAt.comp z A.hasFDerivAt).fderiv
  have d := (((derivSmooth c).differentiable one_ne_zero (A 0)).hasFDerivAt.comp 0
    A.hasFDerivAt).clm_comp (hasFDerivAt_const A (0:E 2))
  unfold Hess
  rw [e]
  simp only [Function.comp_def] at d
  rw [d.fderiv]
  simp

theorem exercise_8_6_7_a (c : ContDiff ℝ 2 f) (h : 0 < Mixed f 0 0 0)
    (k : 0 < Mixed f 0 0 0 * Mixed f 1 1 0 - Mixed f 0 1 0 ^ 2) :
    ∃ A : E 2 ≃L[ℝ] E 2, Mixed (f ∘ A) 0 1 0 = 0 ∧
      Mixed (f ∘ A) 0 0 0 = 2 ∧ Mixed (f ∘ A) 1 1 0 = 2 := by
  let a := Mixed f 0 0 0
  let b := Mixed f 0 1 0
  let d := Mixed f 1 1 0
  let u := √(2/a)
  let v := √(2*a/(a*d-b^2))
  change 0 < a at h
  change 0 < a*d-b^2 at k
  have hu : u^2 = 2/a := sq_sqrt (by positivity)
  have hv : v^2 = 2*a/(a*d-b^2) := sq_sqrt (by positivity)
  let M : Mat 2 2 := !![u,-b*v/a;0,v]
  obtain ⟨A,e⟩ := opRegular M (by simp [M,Matrix.det_fin_two]; unfold u v; constructor <;> positivity)
  have g : ContDiff ℝ 2 (f ∘ A) := c.comp A.contDiff
  have m (i j : Fin 2) : Mixed (f ∘ A) i j 0 =
      a*op M (axis i) 0*op M (axis j) 0 +
      b*(op M (axis i) 0*op M (axis j) 1 + op M (axis i) 1*op M (axis j) 0) +
      d*op M (axis i) 1*op M (axis j) 1 := by
    rw [entry g,show Hess (f ∘ A) _ _ = _ from transport c A.toContinuousLinearMap (axis i) (axis j),e]
    exact expansion c _ _
  refine ⟨A,?_,?_,?_⟩
  · rw [m]; simp [M,p025_l44,Fin.sum_univ_two,axis,EuclideanSpace.single_apply]
    field_simp; ring
  · rw [m]; simp [M,p025_l44,Fin.sum_univ_two,axis,EuclideanSpace.single_apply]
    nlinarith [(eq_div_iff h.ne').mp hu]
  · rw [m]; simp [M,p025_l44,Fin.sum_univ_two,axis,EuclideanSpace.single_apply]
    have q := (eq_div_iff k.ne').mp hv
    field_simp
    <;> linear_combination q
abbrev WhitenHessian := @exercise_8_6_7_a -- 63:6-24 Complete the square, then rescale both new axes to make the Hessian twice the identity.

theorem exercise_8_6_7_b_corrected (c : ContDiff ℝ 2 f) (h : fderiv ℝ f 0 = 0)
    (a : Mixed f 0 0 0 = 2) (b : Mixed f 0 1 0 = 0) (d : Mixed f 1 1 0 = 2)
    (ε : ℝ) (he : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ ball (0:E 2) δ, z ≠ 0 → |f z-f 0-‖z‖^2| < ε*‖z‖^2 := by
  have q (z : E 2) : Hess f z z = 2*‖z‖^2 := by
    rw [expansion c,a,b,d,normSquarePlane]; ring
  have dg : HasFDerivAt (fderiv ℝ f) (Hess f) 0 :=
    ((derivSmooth c).differentiable one_ne_zero 0).hasFDerivAt
  have t := (hasFDerivAt_iff_isLittleO_nhds_zero.mp dg).bound (half_pos he)
  obtain ⟨δ,hδ,m⟩ := Metric.mem_nhds_iff.mp t
  refine ⟨δ,hδ,fun z hz nz => ?_⟩
  let g (r : ℝ) := f (r • z)-r^2*‖z‖^2
  let g' (r : ℝ) := fderiv ℝ f (r • z) z - 2*r*‖z‖^2
  have gd (r : ℝ) : HasDerivAt g (g' r) r := by
    have s := (c.differentiable (by norm_num) (r • z)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id' r).smul_const z)
    simpa [g,g',Function.comp_def] using! s.sub (((hasDerivAt_id' r).pow 2).mul_const (‖z‖^2))
  obtain ⟨r,hr,eq⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (fun r _ => (gd r).continuousAt.continuousWithinAt) (fun r _ => gd r)
  have small : ‖r • z‖ ≤ ‖z‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hr.2.le
  have w := m (show r • z ∈ ball (0:E 2) δ by
    rw [mem_ball,dist_zero_right] at hz ⊢; exact small.trans_lt hz)
  simp only [zero_add,h,sub_zero] at w
  let R := fderiv ℝ f (r • z) - Hess f (r • z)
  have e : f z-f 0-‖z‖^2 = R z := by
    simp [g',g] at eq
    simp [R,q]; linarith
  rw [e,← Real.norm_eq_abs]
  calc
    _ ≤ ‖R‖*‖z‖ := R.le_opNorm _
    _ ≤ (ε/2 * ‖z‖)*‖z‖ := mul_le_mul_of_nonneg_right
      (w.trans (mul_le_mul_of_nonneg_left small (by positivity))) (norm_nonneg z)
    _ < ε*‖z‖^2 := by nlinarith [mul_pos he (sq_pos_of_pos (norm_pos_iff.mpr nz))]
abbrev UniformQuadraticRemainder := @exercise_8_6_7_b_corrected -- 63:25-34 Apply the scalar mean value theorem to the error along a segment; the operator estimate works in all directions at once.

theorem exercise_8_6_7_c (c : ContDiff ℝ 2 f) (h : fderiv ℝ f 0 = 0)
    (a : 0 < Mixed f 0 0 0) (k : 0 < Mixed f 0 0 0 * Mixed f 1 1 0 - Mixed f 0 1 0 ^ 2) :
    ∀ᶠ z in 𝓝[≠] (0:E 2), f 0 < f z := by
  obtain ⟨A,b,x,y⟩ := exercise_8_6_7_a c a k
  have e : fderiv ℝ (f ∘ A) 0 = 0 := by
    rw [fderiv_comp 0 (c.differentiable (by norm_num) _) A.differentiableAt]
    simp [h]
  obtain ⟨δ,hδ,t⟩ := exercise_8_6_7_b_corrected (c.comp A.contDiff) e x b y 1 one_pos
  have v : ∀ᶠ z in 𝓝 (0:E 2), A.symm z ∈ ball 0 δ :=
    (A.symm.continuous.tendsto 0).eventually (by rw [map_zero]; exact ball_mem_nhds _ hδ)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds v] with z hz vz
  have u := (abs_lt.mp (t _ vz (by simpa using (show z ≠ 0 from hz)))).1
  simp only [Function.comp_apply,map_zero,A.apply_symm_apply,one_mul] at u
  linarith
abbrev StrictMinimumByHessian := @exercise_8_6_7_c -- 63:35-38 Pull the strict punctured estimate back by the inverse linear change of coordinates.

end Lebl.BasicAnalysis2.Chapter08
