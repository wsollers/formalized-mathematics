import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Vertical
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Curl

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
local notation "v" i:max => (Pi.single i (1:ℝ))
local notation "I" => Icc (0:ℝ) 1
variable {E : Set (R 3)} {p : Fin 3} {b : ℝ} {f : (R 3) → ℝ}

def helper_reset (p : Fin 3) (b : ℝ) (x : R 3) := update x p b
noncomputable abbrev ResetCoordinate := @helper_reset
local notation "B" => helper_reset

def helper_box_integral (p : Fin 3) (b : ℝ) (f : (R 3) → ℝ) (x : R 3) :=
  ∫ s in b..x p, f (B p s x)
noncomputable abbrev CoordinateIntegral := @helper_box_integral
local notation "J" => helper_box_integral
local notation "seg" => theorem_10_38_segment
local notation "H" => theorem_10_38_integrand

theorem helper_box_reset (p : Fin 3) (b : ℝ) :
    ContDiff ℝ 1 (B p b) ∧ ∀ x j, fderiv ℝ (B p b) x (v j) =
      if j = p then 0 else v j := by
  have a : ContDiff ℝ 1 (B p b) := by
    apply contDiff_pi.mpr
    intro i
    by_cases h : i = p
    · simp [helper_reset,h,contDiff_const]
    simp only [helper_reset,update_of_ne h]
    fun_prop
  refine ⟨a,fun x j => ?_⟩
  apply ((a.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt (v j)).unique
  unfold HasLineDerivAt
  apply hasDerivAt_pi.mpr
  intro i
  by_cases h : i = p
  · subst i
    split <;> simp_all [helper_reset,Pi.single_apply,hasDerivAt_const]
  simp only [helper_reset,update_of_ne h,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  convert ((hasDerivAt_id' (0:ℝ)).mul_const ((v j : R 3) i)).const_add (x i) using 1
  split <;> simp_all [Pi.single_apply]
noncomputable abbrev ResetDerivative := @helper_box_reset

theorem helper_box_param (p : Fin 3) (b : ℝ) (f : (R 3) → ℝ) :
    J p b f = fun x => ∫ t in I, H p (B p b) f x t := by
  funext x
  have e (t : ℝ) : seg (B p b) x t = B p ((x p-b)*t+b) x := by
    funext i
    by_cases a : i = p
    · simp [theorem_10_38_segment,helper_reset,a];ring
    simp [theorem_10_38_segment,helper_reset,update_of_ne a]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one]
  simp only [theorem_10_38_integrand,e,show B p b x p = b from update_self _ _ _,
    intervalIntegral.integral_const_mul]
  simpa [smul_eq_mul,helper_box_integral] using
    (intervalIntegral.smul_integral_comp_mul_add (fun s => f (B p s x)) (a := 0) (b := 1)
      (x p-b) b).symm
noncomputable abbrev CoordinateIntegralUnitInterval := @helper_box_param

theorem helper_box_horizontal (o : IsOpen E) (w : Convex ℝ E) (m : MapsTo (B p b) E E)
    (c : ContDiffOn ℝ 1 f E) :
    ContDiffOn ℝ 1 (J p b f) E ∧ ∀ x ∈ E, ∀ j : Fin 3, j ≠ p →
      fderiv ℝ (J p b f) x (v j) = J p b (fun z => fderiv ℝ f z (v j)) x := by
  have s := helper_box_reset p b
  obtain ⟨a,d⟩ := helper_integral_c1 o _ (helper_integrand_diff o w p c s.1.contDiffOn m)
  rw [helper_box_param]
  refine ⟨a,fun x hx j hj => ?_⟩
  rw [d x hx,helper_box_param]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have z := helper_segment_maps w m hx ht
  have r := ((c.contDiffAt (o.mem_nhds z)).differentiableAt one_ne_zero).hasFDerivAt
  have q := (s.1.differentiable one_ne_zero x).hasFDerivAt
  let l : (R 3) →L[ℝ] ℝ := ContinuousLinearMap.proj p
  have u := (l.hasFDerivAt.sub (l.hasFDerivAt.comp x q))
  have k := q.add (((hasFDerivAt_id x).sub q).const_smul t)
  have e : HasFDerivAt (fun y => H p (B p b) f y t) _ x := u.mul (r.comp x k)
  dsimp only
  rw [e.fderiv]
  simp [l,s.2 x j,hj,comp_def,theorem_10_38_integrand,theorem_10_38_segment]
noncomputable abbrev CoordinateIntegralTransverseDerivative := @helper_box_horizontal

theorem helper_box_slice (p : Fin 3) (x : R 3) (t : ℝ) :
    HasDerivAt (fun s => B p s x) (v p) t := by
  apply hasDerivAt_pi.mpr
  intro i
  by_cases h : i = p
  · subst i;simpa [helper_reset] using hasDerivAt_id' t
  simp [helper_reset,update_of_ne h,Pi.single_apply,h,hasDerivAt_const]
noncomputable abbrev CoordinateSliceVelocity := @helper_box_slice

theorem helper_slice_maps (w : Convex ℝ E) (m : MapsTo (B p b) E E)
    {x} (hx : x ∈ E) : MapsTo (fun s => B p s x) (uIcc b (x p)) E := by
  rw [← segment_eq_uIcc]
  rintro _ ⟨a,c,ha,hc,q,rfl⟩
  convert w (m hx) hx ha hc q using 1
  funext i
  by_cases h : i = p
  · simp [helper_reset,h]
  simp [helper_reset,update_of_ne h,← add_mul,q]
noncomputable abbrev CoordinateSliceInCell := @helper_slice_maps

theorem helper_slice_cont (p : Fin 3) (x : R 3) : Continuous (fun s => B p s x) :=
  continuous_iff_continuousAt.mpr fun t => (helper_box_slice p x t).continuousAt
noncomputable abbrev CoordinateSliceContinuous := @helper_slice_cont

theorem helper_box_upper (o : IsOpen E) (w : Convex ℝ E) (m : MapsTo (B p b) E E)
    (c : ContDiffOn ℝ 1 f E) {x} (hx : x ∈ E) : fderiv ℝ (J p b f) x (v p) = f x := by
  have a := (((helper_box_horizontal o w m c).1.contDiffAt
    (o.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  have e : B p (x p) x = x := update_eq_self _ _
  have aa : HasFDerivAt (J p b f) (fderiv ℝ (J p b f) x) (B p (x p) x) := by rwa [e]
  have d := aa.comp_hasDerivAt _ (helper_box_slice p x (x p))
  apply d.unique
  have q : J p b f ∘ update x p = fun u => ∫ s in b..u, f (B p s x) := by
    funext u; simp [helper_box_integral,helper_reset]
  rw [q]
  have l := helper_slice_cont p x
  have vc := c.continuousOn.comp l.continuousOn (helper_slice_maps w m hx)
  have j : x p ∈ (fun s => B p s x) ⁻¹' E := show B p (x p) x ∈ E by rwa [e]
  have t := c.continuousOn.comp l.continuousOn (mapsTo_preimage (fun s => B p s x) E)
  simpa only [comp_apply,e] using intervalIntegral.integral_hasDerivAt_right
    vc.intervalIntegrable (t.stronglyMeasurableAtFilter (o.preimage l) _ j)
    (t.continuousAt ((o.preimage l).mem_nhds j))
noncomputable abbrev CoordinateIntegralUpperDerivative := @helper_box_upper

theorem helper_box_ftc (o : IsOpen E) (c : ContDiffOn ℝ 1 f E) {x : R 3}
    (u : MapsTo (fun s => B p s x) (uIcc b (x p)) E) :
    J p b (fun z => fderiv ℝ f z (v p)) x = f x - f (B p b x) := by
  have e : B p (x p) x = x := update_eq_self _ _
  have t := c.continuousOn_fderiv_of_isOpen o le_rfl
  have a := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := f ∘ (fun s => B p s x)) (a := b) (b := x p)
    (fun s hs => ((c.contDiffAt (o.mem_nhds (u hs))).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
      s (helper_box_slice p x s))
    ((t.clm_apply (continuousOn_const (c := (v p : R 3)))).comp
      (helper_slice_cont p x).continuousOn u).intervalIntegrable
  simpa only [comp_apply,e,helper_box_integral] using a
noncomputable abbrev CoordinateIntegralFundamentalTheorem := @helper_box_ftc

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
