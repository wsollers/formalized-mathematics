import Zoerich.MathematicalAnalysis1.AppendixC.Involution
import Zoerich.MathematicalAnalysis1.Chapter05.TaylorProblems
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace Zoerich.MathematicalAnalysis1.AppendixC
noncomputable section
open Set Function Filter Topology Real
open scoped ContDiff

variable {I : Set ℝ} {f : ℝ → ℝ} {x : ℝ}

-- Darboux on small closed intervals gives a continuous inverse of the
-- slope near an interior point, without requiring a continuous f″.
private theorem slopeChart (hf : StrictConvexOn ℝ I f)
    (df : ∀ y ∈ I, DifferentiableAt ℝ f y) (hx : x ∈ interior I) :
    let u := invFunOn (deriv f) I
    u (deriv f x) = x ∧ Tendsto u (𝓝 (deriv f x)) (𝓝 x) ∧
      ∀ᶠ t in 𝓝 (deriv f x), u t ∈ interior I ∧ deriv f (u t) = t := by
  intro u
  have inc := (p591_l23_corrected hf df).1
  have left : LeftInvOn u (deriv f) I := inc.injOn.leftInvOn_invFunOn
  have near (U : Set ℝ) (hU : U ∈ 𝓝 x) : deriv f '' (I ∩ U) ∈ 𝓝 (deriv f x) := by
    obtain ⟨l,r,h,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (inter_mem (mem_interior_iff_mem_nhds.mp hx) hU)
    obtain ⟨a,la,ax⟩ := exists_between h.1
    obtain ⟨b,xb,br⟩ := exists_between h.2
    have sub : Icc a b ⊆ I ∩ U := fun _ h => s ⟨la.trans_le h.1,h.2.trans_lt br⟩
    have ma := left_mem_Icc.mpr (ax.trans xb).le
    have mb := right_mem_Icc.mpr (ax.trans xb).le
    have d := Chapter05.exercise_5_3_7_a (f := f) (a := a) (b := b)
      (fun y hy => df y (sub hy).1)
    exact mem_of_superset (Icc_mem_nhds (inc (sub ma).1 (interior_subset hx) ax)
      (inc (interior_subset hx) (sub mb).1 xb))
      ((d.out (mem_image_of_mem _ ma) (mem_image_of_mem _ mb)).trans (image_mono sub))
  refine ⟨left (interior_subset hx),?_,?_⟩
  · intro U hU
    change u ⁻¹' U ∈ 𝓝 (deriv f x)
    apply mem_of_superset (near U hU)
    rintro _ ⟨y,hy,rfl⟩
    change u (deriv f y) ∈ U
    rw [left hy.1]
    exact hy.2
  · filter_upwards [near (interior I) (isOpen_interior.mem_nhds hx)] with t ht
    obtain ⟨y,hy,rfl⟩ := ht
    rw [left hy.1]
    exact ⟨hy.2,rfl⟩

private theorem chartRate (hf : StrictConvexOn ℝ I f)
    (df : ∀ y ∈ I, DifferentiableAt ℝ f y) (hx : x ∈ interior I)
    (k : deriv (deriv f) x ≠ 0) :
    HasDerivAt (invFunOn (deriv f) I) (deriv (deriv f) x)⁻¹ (deriv f x) := by
  obtain ⟨e,l,r⟩ := slopeChart hf df hx
  have c : ContinuousAt (invFunOn (deriv f) I) (deriv f x) := by
    rw [ContinuousAt,e]
    exact l
  exact HasDerivAt.of_local_left_inverse (f := deriv f) c
    (by rw [e]; exact (differentiableAt_of_deriv_ne_zero k).hasDerivAt) k
    (r.mono fun _ h => h.2)

-- The printed unprimed value in 3(c) fails at x=0, p=1.
theorem problem_c_3_3_c_obstruction :
    ContDiff ℝ ∞ exp ∧ StrictConvexOn ℝ univ exp ∧ deriv exp 0 = 1 ∧
    deriv (deriv exp) 0 ≠ 0 ∧ (YoungDual univ exp).2 1 ≠ 0 := by
  have h := (p591_l20 convexOn_exp (mem_univ 0) (hasDerivAt_exp 0)).2.2.2
  refine ⟨contDiff_exp,strictConvexOn_exp,by simp [Real.deriv_exp],by simp [Real.deriv_exp],?_⟩
  simpa using (show (YoungDual univ exp).2 (exp 0) ≠ 0 by rw [h]; norm_num)
abbrev ExponentialValueIsNotInverseSlope := @problem_c_3_3_c_obstruction

-- Differentiate (C.4) in t. The two coefficients of u′ cancel by (C.3).
theorem problem_c_3_3_c_corrected (hf : StrictConvexOn ℝ I f)
    (df : ∀ y ∈ I, DifferentiableAt ℝ f y) (hx : x ∈ interior I)
    (k : deriv (deriv f) x ≠ 0) :
    let p := deriv f x
    let G := (YoungDual I f).2
    p ∈ interior (YoungDual I f).1 ∧ HasDerivAt G x p ∧ f x = x*p-G p ∧
      x ∈ (twice I f).1 ∧ (twice I f).2 x = f x := by
  intro p G
  let u := invFunOn (deriv f) I
  obtain ⟨e,_,r⟩ := slopeChart hf df hx
  have germ : ∀ᶠ t in 𝓝 p, t ∈ (YoungDual I f).1 ∧ G t = t*u t - f (u t) := by
    filter_upwards [r] with t ht
    have m := interior_subset ht.1
    have dt := (df _ m).hasDerivAt
    rw [ht.2] at dt
    exact (p591_l20 hf.convexOn m dt).2.2
  have base := p592_l08 hf.convexOn df
  have i := interior_subset hx
  refine ⟨mem_interior_iff_mem_nhds.mpr (germ.mono fun _ h => h.1),?_,
    (p592_l06 hf.convexOn i (df x i).hasDerivAt).2,base.1 i,base.2 i⟩
  have du := chartRate hf df hx k
  have dx : HasDerivAt f p (u p) := by rw [show u p = x from e]; exact (df x i).hasDerivAt
  have rate := ((hasDerivAt_id' p).mul du).sub (dx.comp p du)
  have eq : G =ᶠ[𝓝 p] (fun t => t*u t-f (u t)) := germ.mono fun _ h => h.2
  convert rate.congr_of_eventuallyEq eq using 1
  change x = 1*u p + p*(deriv (deriv f) x)⁻¹ - p*(deriv (deriv f) x)⁻¹
  rw [show u p = x from e]
  ring
abbrev DifferentiateContactIdentity := @problem_c_3_3_c_corrected

-- Even at a flat point the two contact inequalities trap each secant
-- of the dual between the corresponding primal abscissae.
theorem p592_l19 (hf : StrictConvexOn ℝ I f) (df : ∀ y ∈ I, DifferentiableAt ℝ f y)
    (hx : x ∈ interior I) : HasDerivAt (YoungDual I f).2 x (deriv f x) := by
  let p := deriv f x
  let G := (YoungDual I f).2
  let u := invFunOn (deriv f) I
  obtain ⟨_,l,r⟩ := slopeChart hf df hx
  have i := interior_subset hx
  obtain ⟨mp,ep⟩ := p592_l06 hf.convexOn i (df x i).hasDerivAt
  have estimate : ∀ᶠ t in 𝓝[≠] p,
      min x (u t) ≤ slope G p t ∧ slope G p t ≤ max x (u t) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds r] with t ht e
    have j := interior_subset e.1
    have dt := (df _ j).hasDerivAt
    rw [e.2] at dt
    obtain ⟨mt,et⟩ := p592_l06 hf.convexOn j dt
    have b := p591_l46 i mt
    have c := p591_l46 j mp
    have lower : x*(t-p) ≤ G t-G p := by unfold G p; linarith
    have upper : G t-G p ≤ u t*(t-p) := by
      change f (u t) = u t*t-G t at et
      change u t*p-G p ≤ f (u t) at c
      linarith
    rw [slope_def_field]
    rcases (show t ≠ p from ht).lt_or_gt with h|h
    · exact ⟨(min_le_right _ _).trans ((le_div_iff_of_neg (sub_neg.mpr h)).mpr upper),
        ((div_le_iff_of_neg (sub_neg.mpr h)).mpr lower).trans (le_max_left _ _)⟩
    · exact ⟨(min_le_left _ _).trans ((le_div_iff₀ (sub_pos.mpr h)).mpr lower),
        ((div_le_iff₀ (sub_pos.mpr h)).mpr upper).trans (le_max_right _ _)⟩
  have t : Tendsto u (𝓝[≠] p) (𝓝 x) := l.mono_left nhdsWithin_le_nhds
  have c : Tendsto (fun _ : ℝ => x) (𝓝[≠] p) (𝓝 x) := tendsto_const_nhds
  have lo : Tendsto (fun z => min x (u z)) (𝓝[≠] p) (𝓝 x) := by simpa using c.min t
  have hi : Tendsto (fun z => max x (u z)) (𝓝[≠] p) (𝓝 x) := by simpa using c.max t
  exact hasDerivAt_iff_tendsto_slope.mpr (lo.squeeze' hi
    (estimate.mono fun _ h => h.1) (estimate.mono fun _ h => h.2))
abbrev DualDerivativeAtFlatContact := @p592_l19

theorem problem_c_3_3_d_second (hf : StrictConvexOn ℝ I f)
    (df : ∀ y ∈ I, DifferentiableAt ℝ f y) (hx : x ∈ interior I)
    (k : deriv (deriv f) x ≠ 0) :
    let G := (YoungDual I f).2
    HasDerivAt (deriv G) (deriv (deriv f) x)⁻¹ (deriv f x) ∧
    deriv (deriv f) x = 1 / deriv (deriv G) (deriv f x) := by
  intro G
  have eq : deriv G =ᶠ[𝓝 (deriv f x)] invFunOn (deriv f) I := by
    filter_upwards [(slopeChart hf df hx).2.2] with t ht
    have v := (p592_l19 hf df ht.1).deriv
    rw [ht.2] at v
    exact v
  have d := (chartRate hf df hx k).congr_of_eventuallyEq eq
  exact ⟨d,by rw [d.deriv, one_div, inv_inv]⟩
abbrev ReciprocalDualCurvature := @problem_c_3_3_d_second

-- The third derivative carries one more factor from changing coordinates.
theorem problem_c_3_3_d_corrected (hf : StrictConvexOn ℝ I f)
    (df : ∀ y ∈ I, DifferentiableAt ℝ f y) (hx : x ∈ interior I)
    (k : deriv (deriv f) x ≠ 0) (d3 : DifferentiableAt ℝ (deriv (deriv f)) x) :
    let G := (YoungDual I f).2
    let p := deriv f x
    HasDerivAt (deriv (deriv G)) (-deriv (deriv (deriv f)) x / deriv (deriv f) x ^ 3) p ∧
    deriv (deriv (deriv f)) x = -deriv (deriv (deriv G)) p / deriv (deriv G) p ^ 3 := by
  intro G p
  let u := invFunOn (deriv f) I
  obtain ⟨e,l,r⟩ := slopeChart hf df hx
  have eq : deriv (deriv G) =ᶠ[𝓝 p] (fun t => (deriv (deriv f) (u t))⁻¹) := by
    filter_upwards [r,l.eventually (d3.continuousAt.eventually_ne k)] with t ht ne
    have v := (problem_c_3_3_d_second hf df ht.1 ne).1.deriv
    rw [ht.2] at v
    exact v
  have h : HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) x) (u p) := by
    rw [show u p = x from e]
    exact d3.hasDerivAt
  have nz : (deriv (deriv f) ∘ u) p ≠ 0 := by rw [comp_apply,show u p = x from e]; exact k
  have d := ((h.comp p (chartRate hf df hx k)).inv nz).congr_of_eventuallyEq eq
  have value : HasDerivAt (deriv (deriv G))
      (-deriv (deriv (deriv f)) x / deriv (deriv f) x ^ 3) p := by
    convert d using 1
    simp only [comp_apply,u,p,e]
    field_simp
    <;> ring
  refine ⟨value,?_⟩
  have second : deriv (deriv G) p = (deriv (deriv f) x)⁻¹ :=
    (problem_c_3_3_d_second hf df hx k).1.deriv
  rw [value.deriv,second]
  field_simp
  <;> ring
abbrev CubicDenominatorRule := @problem_c_3_3_d_corrected

theorem problem_c_3_3_d_obstruction :
    let G := (YoungDual univ exp).2
    let x := log 2
    ContDiff ℝ ∞ exp ∧ StrictConvexOn ℝ univ exp ∧ deriv exp x = 2 ∧
    deriv (deriv exp) x ≠ 0 ∧ deriv (deriv G) 2 = 1/2 ∧
    deriv (deriv (deriv G)) 2 = -1/4 ∧
    deriv (deriv (deriv exp)) x ≠ -deriv (deriv (deriv G)) 2 / deriv (deriv G) 2 ^ 2 := by
  intro G x
  have h : deriv exp x = 2 := by rw [Real.deriv_exp]; exact exp_log (by norm_num)
  have k : deriv (deriv exp) x ≠ 0 := by simp [Real.deriv_exp, exp_ne_zero]
  have hx : x ∈ interior (univ : Set ℝ) := by simp
  have df : ∀ y ∈ (univ : Set ℝ), DifferentiableAt ℝ exp y := fun y _ => differentiable_exp y
  have d2 := (problem_c_3_3_d_second strictConvexOn_exp df hx k).1.deriv
  have d3 := (problem_c_3_3_d_corrected strictConvexOn_exp df hx k
    (by simp only [Real.deriv_exp]; exact differentiable_exp x)).1.deriv
  have ex : exp x = 2 := exp_log (by norm_num)
  have a : deriv (deriv G) 2 = 1/2 := by simpa [G,Real.deriv_exp,ex,one_div] using d2
  have b : deriv (deriv (deriv G)) 2 = -1/4 := by
    norm_num [G,Real.deriv_exp,ex] at d3 ⊢
    exact d3
  refine ⟨contDiff_exp,strictConvexOn_exp,h,k,a,b,?_⟩
  rw [a,b]
  norm_num [Real.deriv_exp,ex]
abbrev SquaredDenominatorFails := @problem_c_3_3_d_obstruction

end
end Zoerich.MathematicalAnalysis1.AppendixC
