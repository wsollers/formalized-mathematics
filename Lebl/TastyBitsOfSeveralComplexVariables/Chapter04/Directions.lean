import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Columns
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Levi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter00 Chapter01 Chapter02 Filter Set Function Complex
open scoped Topology ComplexConjugate ContDiff ENat

-- In constant commuting directions the bracket term of the exterior
-- derivative vanishes, and the (0,1)-form kills the first argument.
theorem exercise_4_4_3 {n : ℕ} {r : Space n → ℝ} {p : Space n}
    (h : ContDiffAt ℝ 2 r p) (v : p064_l110 r p) :
    let X := v.val
    let Y := I • X
    let b (x) := ((fderiv ℝ r x X : ℂ) + I * fderiv ℝ r x Y) / 2
    barred X (-Y) b p = (LeviForm r p v : ℂ) := by
  intro X Y b
  let H := fderiv ℝ (fderiv ℝ r) p
  have d := (h.fderiv_right (by norm_num : 1 + 1 ≤ (2 : WithTop ℕ∞))).differentiableAt
    (by simp)
  have a (u : Space n) : HasFDerivAt (fun x => (fderiv ℝ r x u : ℂ))
      (ofRealCLM.comp (H.flip u)) p := by
    have t : HasFDerivAt (fun x => fderiv ℝ r x u) (H.flip u) p := by
      simpa [H] using d.hasFDerivAt.clm_apply (hasFDerivAt_const u p)
    exact ofRealCLM.hasFDerivAt.comp p t
  have q (u) : fderiv ℝ b p u = ((H u X : ℂ) + I * H u Y) / 2 := by
    have e := ((a X).add ((a Y).const_mul I)).mul_const ((2:ℂ)⁻¹)
    unfold b
    simp only [div_eq_mul_inv]
    erw [e.fderiv]
    simp; ring
  have sym : H X Y = H Y X := h.isSymmSndFDerivAt (by simp) X Y
  rw [barred,map_neg,q,q,sym,LeviForm,p066_l71,p068_l03]
  change _ = (((H X X + H Y Y) / 4 : ℝ) : ℂ)
  push_cast
  linear_combination - (H Y Y : ℂ) * I_sq / 4
abbrev LeviByMixedDirections := @exercise_4_4_3

theorem p141_l31 (z : ℂ) (hz : z ≠ 0) :
    Dbar (fun w : ℂ => (Real.log (‖w‖^2) : ℂ)) z = (conj z)⁻¹ := by
  let f (w : ℂ) := w.re ^ 2 + w.im ^ 2
  have eq (w) : ‖w‖ ^ 2 = f w := by rw [← normSq_eq_norm_sq,normSq_apply]; unfold f; ring
  have pos : 0 < f z := by rw [← eq]; exact sq_pos_of_pos (norm_pos_iff.mpr hz)
  have a := (reCLM.hasFDerivAt (x := z)).pow 2
  have b := (imCLM.hasFDerivAt (x := z)).pow 2
  have l := ofRealCLM.hasFDerivAt.comp z ((a.add b).log pos.ne')
  have d (v) : fderiv ℝ (fun w : ℂ => (Real.log (‖w‖^2) : ℂ)) z v =
      (((2 * z.re * v.re + 2 * z.im * v.im) / f z : ℝ) : ℂ) := by
    simp_rw [eq]
    change fderiv ℝ (ofRealCLM ∘ fun w : ℂ => Real.log (w.re^2 + w.im^2)) z v = _
    erw [l.fderiv]
    simp [f,div_eq_mul_inv]; ring
  have t : (f z : ℂ) = z * conj z := by rw [mul_conj,normSq_eq_norm_sq,eq]
  have n : conj z ≠ 0 := by simpa using hz
  rw [Dbar,p007_l61,d,d]
  simp only [one_re,one_im,I_re,I_im,ofReal_div,t,ofReal_mul,ofReal_add,ofReal_one,
    ofReal_zero,ofReal_ofNat]
  field_simp
  linear_combination (re_add_im z)
abbrev SingleValuedLogPrimitive := @p141_l31

theorem exercise_4_4_13 :
    let g (z : ℂ) : ℂ := (z.im / (z.re^2 + z.im^2) : ℝ)
    ¬ ∃ u : ℂ → ℝ, EqOn (Dz (fun z => (u z : ℂ))) g {0}ᶜ ∨
      EqOn (Dbar (fun z => (u z : ℂ))) g {0}ᶜ := by
  intro g
  rintro ⟨u,h⟩
  let f (z) : ℂ := u z
  have pair (z : ℂ) (p : z ≠ 0) :
      fderiv ℝ u z I = 0 ∧ fderiv ℝ u z 1 = 2 * (z.im / (z.re^2 + z.im^2)) := by
    have der (v) : fderiv ℝ f z v = (fderiv ℝ u z v : ℂ) := by
      by_cases d : DifferentiableAt ℝ u z
      · exact DFunLike.congr_fun (ofRealCLM.hasFDerivAt.comp z d.hasFDerivAt).fderiv v
      have no : ¬ DifferentiableAt ℝ f z := fun t => d
        (by simpa [f,comp_def] using reCLM.differentiableAt.comp z t)
      simp [fderiv_zero_of_not_differentiableAt no,fderiv_zero_of_not_differentiableAt d]
    rcases h with t|t
    · have e : Dz f z = g z := t p
      rw [Dz,p007_l49,der,der,div_eq_iff (by norm_num : (2:ℂ) ≠ 0)] at e
      have a := congrArg re e
      have b := congrArg im e
      simp only [g,add_re,add_im,sub_re,sub_im,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,Complex.re_ofNat,Complex.im_ofNat] at a b
      constructor <;> linarith
    have e : Dbar f z = g z := t p
    rw [Dbar,p007_l61,der,der,div_eq_iff (by norm_num : (2:ℂ) ≠ 0)] at e
    have a := congrArg re e
    have b := congrArg im e
    simp only [g,add_re,add_im,sub_re,sub_im,mul_re,mul_im,I_re,I_im,ofReal_re,ofReal_im,Complex.re_ofNat,Complex.im_ofNat] at a b
    constructor <;> linarith
  have diff (z : ℂ) (hz : z.im ≠ 0) : DifferentiableAt ℝ u z := by
    have n : z ≠ 0 := fun t => hz (by simp [t])
    by_contra bad
    have e := (pair z n).2
    have p := add_pos_of_nonneg_of_pos (sq_nonneg z.re) (sq_pos_of_ne_zero hz)
    simp [fderiv_zero_of_not_differentiableAt bad,hz,p.ne'] at e
  let v (x y : ℝ) := (x:ℂ) + y * I
  have same (x : ℝ) (hx : 0 < x) : u (v x 1) = u (v x 2) := by
    let w (t : ℝ) := u (v x t)
    have d (t : ℝ) (ht : t ∈ Ioi 0) : HasDerivAt w 0 t := by
      have nz : (v x t).im ≠ 0 := by simpa [v] using (show 0 < t from ht).ne'
      have dv : HasDerivAt (v x) I t := by
        simpa [v] using ((ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (x:ℂ)
      have e := (diff _ nz).hasFDerivAt.comp_hasDerivAt t dv
      rwa [(pair _ (show v x t ≠ 0 by intro a; simp [a] at nz)).1] at e
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht => (d t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (d t ht).deriv) (by norm_num : (1:ℝ) ∈ Ioi 0) (by norm_num : (2:ℝ) ∈ Ioi 0)
  have a (y : ℝ) (p : y ≠ 0) : HasDerivAt (fun x => u (v x y)) (2 * (y/(1+y^2))) 1 := by
    have t : HasDerivAt (fun x => v x y) 1 1 := by
      simpa [v] using (ofRealCLM.hasDerivAt (x := (1:ℝ))).add_const ((y:ℂ)*I)
    have e := (diff (v 1 y) (by simp [v,p])).hasFDerivAt.comp_hasDerivAt 1 t
    rw [(pair _ (show v 1 y ≠ 0 by intro b; have := congrArg re b; simp [v] at this)).2] at e
    simpa [v,comp_def] using e
  have ne : (fun x => u (v x 1)) =ᶠ[𝓝 (1:ℝ)] (fun x => u (v x 2)) :=
    (lt_mem_nhds one_pos : ∀ᶠ x : ℝ in 𝓝 1, 0 < x).mono same
  have bad := (a 1 one_ne_zero).unique ((a 2 (by norm_num)).congr_of_eventuallyEq ne)
  norm_num at bad
abbrev RealPotentialObstruction := exercise_4_4_13

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
