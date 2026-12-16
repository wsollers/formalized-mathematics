import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Factorization
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.CellMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {a b x : R n} {f g : (R n) → ℝ}
variable {E : Set (R n)} {T P Q : (R n) → R n}

theorem theorem_10_9_change (o : IsOpen E) (c : ContDiffOn ℝ 1 T E)
    (h : InjOn T E) (a : tsupport f ⊆ T '' E) :
    (∫ y, f y) = ∫ x in E, f (T x) * |(fderiv ℝ T x).det| := by
  have u : ∀ x ∈ E, HasFDerivWithinAt T (fderiv ℝ T x) E x := fun x hx =>
    ((c.contDiffAt (o.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := T '' E) (fun y hy => by by_contra b; exact hy (a (subset_closure b))),
    integral_image_eq_integral_abs_det_fderiv_smul volume o.measurableSet u h]
  simp only [smul_eq_mul,mul_comm]
noncomputable abbrev JacobianSubstitution := @theorem_10_9_change

theorem theorem_10_9_inverse (o : IsOpen E) (c : ContDiffOn ℝ 1 T E)
    (h : InjOn T E) (d : ∀ x ∈ E, (fderiv ℝ T x).det ≠ 0) :
    IsOpen (T '' E) ∧ ContinuousOn (invFunOn T E) (T '' E) := by
  have D : ∀ x ∈ E, ∃ A : (R n) ≃L[ℝ] (R n), HasFDerivAt T (A : (R n) →L[ℝ] (R n)) x := by
    intro x hx
    have j : LinearMap.ker (fderiv ℝ T x).toLinearMap = ⊥ := by
      by_contra q
      exact d x hx (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr q)
    exact ⟨ContinuousLinearEquiv.ofBijective _ j
      (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp
        (LinearMap.ker_eq_bot.mp j))),
      ((c.contDiffAt (o.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt⟩
  refine ⟨(Chapter09.theorem_9_25 c D o Subset.rfl).1,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt,h.leftInvOn_invFunOn hx]
  intro s hs
  obtain ⟨U,a,b,u⟩ := mem_nhds_iff.mp (inter_mem hs (o.mem_nhds hx))
  have v : U ⊆ E := a.trans inter_subset_right
  apply mem_of_superset ((Chapter09.theorem_9_25 c D b v).1.mem_nhds (mem_image_of_mem T u))
  rintro _ ⟨y,hy,rfl⟩
  exact show invFunOn T E (T y) ∈ s by rw [h.leftInvOn_invFunOn (v hy)]; exact (a hy).1
noncomputable abbrev ContinuousChangeInverse := @theorem_10_9_inverse

theorem theorem_10_9_chain (p : DifferentiableAt ℝ P (Q x)) (q : DifferentiableAt ℝ Q x) :
    (fderiv ℝ (P ∘ Q) x).det = (fderiv ℝ P (Q x)).det * (fderiv ℝ Q x).det := by
  rw [fderiv_comp x p q]
  exact LinearMap.det_comp _ _
noncomputable abbrev JacobianChainRule := @theorem_10_9_chain

theorem theorem_10_9 (o : IsOpen E) (c : ContDiffOn ℝ 1 T E)
    (h : InjOn T E) (d : ∀ x ∈ E, (fderiv ℝ T x).det ≠ 0)
    (cf : Continuous f) (k : HasCompactSupport f) (a : tsupport f ⊆ T '' E) :
    let g := E.indicator (fun x => f (T x) * |(fderiv ℝ T x).det|)
    (∫ y, f y) = ∫ x, g x ∧ HasCompactSupport g ∧ tsupport g ⊆ E ∧ Integrable f := by
  intro g
  have b := theorem_10_9_inverse o c h d
  have K := k.isCompact.image_of_continuousOn (b.2.mono a)
  have u : tsupport g ⊆ invFunOn T E '' tsupport f := by
    apply closure_minimal _ K.isClosed
    intro x hx
    have z : x ∈ E := by
      by_contra m
      exact hx (indicator_of_notMem m _)
    refine ⟨T x,subset_closure ?_,h.leftInvOn_invFunOn z⟩
    intro e
    exact hx (by simp [g,z,e])
  refine ⟨?_,K.of_isClosed_subset isClosed_closure u,u.trans ?_,
    cf.integrable_of_hasCompactSupport k⟩
  · exact (theorem_10_9_change o c h a).trans (integral_indicator o.measurableSet).symm
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨x,hx,rfl⟩ := a hy
  rwa [h.leftInvOn_invFunOn hx]
noncomputable abbrev ChangeOfVariables := @theorem_10_9

section RealLine
variable {t f : ℝ → ℝ}

theorem theorem_10_9_increasing (c : Differentiable ℝ t) (b : Surjective t) (m : Monotone t) :
    (∫ y, f y) = ∫ x, f (t x) * deriv t x := by
  simpa [image_univ,b.range_eq,smul_eq_mul,mul_comm] using
    integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
      (fun x _ => (c x).hasDerivAt.hasDerivWithinAt) (m.monotoneOn _) f
noncomputable abbrev IncreasingSubstitution := @theorem_10_9_increasing

theorem theorem_10_9_decreasing (c : Differentiable ℝ t) (b : Surjective t) (m : Antitone t) :
    (∫ y, f y) = -(∫ x, f (t x) * deriv t x) ∧
    (∫ y, f y) = ∫ x, f (t x) * |deriv t x| := by
  have a : (∫ y, f y) = ∫ x, f (t x) * -deriv t x := by
    simpa only [image_univ,b.range_eq,setIntegral_univ,smul_eq_mul,mul_comm] using
      integral_image_eq_integral_deriv_smul_of_antitoneOn MeasurableSet.univ
        (fun x _ => (c x).hasDerivAt.hasDerivWithinAt) (m.antitoneOn _) f
  exact ⟨by simpa [integral_neg] using a,by simpa only [abs_of_nonpos m.deriv_nonpos] using a⟩
noncomputable abbrev DecreasingSubstitution := @theorem_10_9_decreasing

theorem theorem_10_9_sign (c : Differentiable ℝ t) (b : Surjective t) (m : Antitone t)
    (cf : Continuous f) (k : HasCompactSupport f) (p : 0 ≤ f) {y : ℝ} (a : f y ≠ 0) :
    0 < (∫ u, f u) ∧ (∫ x, f (t x) * deriv t x) < 0 := by
  have h : 0 < ∫ u, f u := cf.integral_pos_of_hasCompactSupport_nonneg_nonzero k p a
  exact ⟨h,neg_pos.mp ((theorem_10_9_decreasing c b m).1 ▸ h)⟩
noncomputable abbrev DecreasingIntegralSigns := @theorem_10_9_sign

end RealLine

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
