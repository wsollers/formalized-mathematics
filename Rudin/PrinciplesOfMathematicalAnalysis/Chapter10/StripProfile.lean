import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.StripEstimate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Real Function
theorem helper_periodic_primitive {T : ℝ} (ht : 0 < T) {K : ℝ → ℝ}
    (hk : ContDiff ℝ 2 K) (hp : Periodic K T) (hm : (∫ x in (0:ℝ)..T, K x) = T) :
    ∃ W : ℝ → ℝ, ContDiff ℝ 2 W ∧ (∀ x, deriv W x = K x - 1) ∧
      ∃ C : ℝ, ∀ x, |W x| ≤ C ∧ |deriv W x| ≤ C := by
  let f := fun x => K x - 1
  have a : ContDiff ℝ 1 f := (hk.of_le (by decide)).sub contDiff_const
  have p : Periodic f T := fun x => by simp [f,hp x]
  have i (s t : ℝ) := a.continuous.intervalIntegrable s t (μ := volume)
  let W := fun x => ∫ y in (0:ℝ)..x, f y
  have d (x : ℝ) : HasDerivAt W (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (i _ _) (a.continuous.stronglyMeasurableAtFilter _ _)
      a.continuous.continuousAt
  have e : deriv W = f := funext fun x => (d x).deriv
  have w : ContDiff ℝ 2 W := by
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    exact ⟨fun x => (d x).differentiableAt, by simp, e.symm ▸ a⟩
  have z : W T = 0 := by
    unfold W f
    rw [intervalIntegral.integral_sub (hk.continuous.intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..),hm]
    simp
  have pw : Periodic W T := by
    intro x
    have q := p.intervalIntegral_add_eq x 0
    rw [zero_add] at q
    unfold W at z ⊢
    rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 x) (i x (x+T)),q,z,add_zero]
  obtain ⟨b,hb⟩ := (pw.isBounded_of_continuous ht.ne' w.continuous).exists_norm_le
  obtain ⟨c,hc⟩ := (p.isBounded_of_continuous ht.ne' a.continuous).exists_norm_le
  refine ⟨W,w,fun x => (d x).deriv,max b c,fun x => ?_⟩
  rw [e,← Real.norm_eq_abs,← Real.norm_eq_abs]
  exact ⟨(hb _ (mem_range_self x)).trans (le_max_left ..),
    (hc _ (mem_range_self x)).trans (le_max_right ..)⟩
noncomputable abbrev BoundedPeriodicPrimitive := @helper_periodic_primitive

theorem helper_strip_profile :
    ∃ (K W H : ℝ → ℝ) (C : ℝ), ContDiff ℝ 2 K ∧ ContDiff ℝ 2 W ∧ ContDiff ℝ 2 H ∧
      (∀ x, 0 ≤ K x) ∧ (∀ x, deriv W x = K x - 1) ∧
      (∀ x, |W x| ≤ C ∧ |H x| ≤ C ∧ |deriv H x| ≤ C) ∧
      ∀ x ∈ tsupport K, ∀ᶠ y in 𝓝 x, deriv H y = 1 := by
  let b : ContDiffBump (1:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  let k := fun x => b (cos x)
  let T := 2*π
  have ht : 0 < T := by unfold T; positivity
  have ck : ContDiff ℝ 2 k := b.contDiff.comp Real.contDiff_cos
  let I := ∫ x in (0:ℝ)..T, k x
  have hi : 0 < I := by
    apply intervalIntegral.integral_pos ht ck.continuous.continuousOn (fun _ _ => b.nonneg)
    refine ⟨0,⟨le_rfl,ht.le⟩,?_⟩
    simp [k,b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
  let K := fun x => T/I * k x
  have hK : ContDiff ℝ 2 K := contDiff_const.mul ck
  have m : (∫ x in (0:ℝ)..T, K x) = T := by
    unfold K
    rw [intervalIntegral.integral_const_mul]
    exact div_mul_cancel₀ T hi.ne'
  have hp : Periodic K T := fun x => by simp [K,k,T,Real.cos_add_two_pi]
  obtain ⟨W,w,d,C,hC⟩ := helper_periodic_primitive ht hK hp m
  let H := fun x => -W (x+π)
  have a : ContDiff ℝ 2 H := (w.comp (contDiff_id.add contDiff_const)).neg
  have D (x) : deriv H x = -deriv W (x+π) := by
    exact (((w.differentiable (by decide) (x+π)).hasDerivAt.comp x
      ((hasDerivAt_id' x).add_const π)).neg.deriv.trans (by simp))
  have zero (x : ℝ) (h : cos x ≤ 1/2) : K x = 0 := by
    have r : b.rOut ≤ dist (cos x) 1 := by
      rw [Real.dist_eq]
      exact (show 1/2 ≤ -(cos x - 1) by linarith).trans (neg_le_abs _)
    simp [K,k,b.zero_of_le_dist r]
  refine ⟨K,W,H,C,hK,w,a,fun x => mul_nonneg (div_nonneg ht.le hi.le) b.nonneg,
    d,fun x => ?_,fun x hx => ?_⟩
  · rw [D,abs_neg (deriv W (x+π))]
    exact ⟨(hC x).1,by simpa [H] using (hC (x+π)).1,(hC (x+π)).2⟩
  · have sub : tsupport K ⊆ {x | 1/2 ≤ cos x} := by
      apply closure_minimal _ (isClosed_le continuous_const Real.continuous_cos)
      exact fun y hy => le_of_not_gt (fun h => hy (zero y h.le))
    have h : 0 < cos x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (sub hx)
    filter_upwards [Real.continuous_cos.continuousAt.eventually (lt_mem_nhds h)] with y hy
    have hy' : 0 < cos y := hy
    rw [D,d,zero (y+π) (by rw [Real.cos_add_pi]; linarith)]
    norm_num
noncomputable abbrev SeparatedPeriodicProfiles := @helper_strip_profile

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
