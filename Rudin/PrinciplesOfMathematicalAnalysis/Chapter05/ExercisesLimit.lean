import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.Vector
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.ExercisesMean

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

theorem exercise_5_7 {K : Type*} [NontriviallyNormedField K] [NormedAlgebra ℝ K]
    {u v : ℝ → K} {p q : K} (h : HasDerivAt u p x) (k : HasDerivAt v q x)
    (hu : u x = 0) (hv : v x = 0) (hq : q ≠ 0) :
    Tendsto (fun t => u t/v t) (𝓝[≠] x) (𝓝 (p/q)) := by
  apply ((hasDerivAt_iff_tendsto_slope.mp h).div (hasDerivAt_iff_tendsto_slope.mp k) hq).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hn := inv_ne_zero (sub_ne_zero.mpr (show t ≠ x from ht))
  simp only [Pi.div_apply,slope_def_module,hu,hv,sub_zero,Algebra.smul_def]
  exact mul_div_mul_left _ _ ((map_ne_zero_iff _ (algebraMap ℝ K).injective).mpr hn)
noncomputable abbrev SimpleZeroRatioRealAndComplex := @exercise_5_7

theorem exercise_5_8 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u v : ℝ → V} (hd : ∀ t ∈ Icc a b, HasDerivWithinAt u (v t) (Icc a b) t)
    (hc : ContinuousOn v (Icc a b)) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Icc a b, ∀ t ∈ Icc a b, 0 < |t-x| → |t-x| < δ →
      ‖slope u x t-v x‖ < ε := by
  obtain ⟨δ,hδ,k⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) (ε/2) (half_pos he)
  refine ⟨δ,hδ,fun x hx t ht hp htx => ?_⟩
  let s := Icc a b ∩ Metric.ball x δ
  have hs : Convex ℝ s := (convex_Icc a b).inter (convex_ball x δ)
  have H (y) (hy : y ∈ s) : HasDerivWithinAt (fun z => u z - z • v x) (v y-v x) s y := by
    simpa using! ((hd y hy.1).mono (show s ⊆ Icc a b from inter_subset_left)).sub
      (((hasDerivAt_id' y).smul_const (v x)).hasDerivWithinAt)
  have hb (y) (hy : y ∈ s) : ‖v y-v x‖ ≤ ε/2 := by
    rw [← dist_eq_norm]
    exact (k y hy.1 x hx hy.2).le
  have K := hs.norm_image_sub_le_of_norm_hasDerivWithin_le H hb
    ⟨hx,Metric.mem_ball_self hδ⟩ ⟨ht,by rwa [Metric.mem_ball,Real.dist_eq]⟩
  have e : (t-x) • (slope u x t-v x) = u t-t • v x-(u x-x • v x) := by
    rw [slope_def_module,smul_sub,smul_inv_smul₀ (abs_pos.mp hp),sub_smul]
    abel
  rw [← e,norm_smul,Real.norm_eq_abs] at K
  exact lt_of_le_of_lt (le_of_mul_le_mul_left (K.trans_eq (mul_comm _ _)) hp) (half_lt_self he)
noncomputable abbrev UniformDifferenceQuotientApproximation := @exercise_5_8

theorem exercise_5_9 (hc : Continuous f) (hd : ∀ t ≠ 0, HasDerivAt f (F t) t)
    (h : Tendsto F (𝓝[≠] 0) (𝓝 3)) : HasDerivAt f 3 0 := by
  have hh : ∀ᶠ t in 𝓝[≠] (0:ℝ), HasDerivAt f (F t) t :=
    eventually_mem_nhdsWithin.mono fun t ht => hd t ht
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  rw [← nhdsLT_sup_nhdsGT,tendsto_sup] at h
  rw [← nhdsLT_sup_nhdsGT,eventually_sup] at hh
  exact ⟨helper_side_derivative (Or.inl rfl) (hc.continuousWithinAt.tendsto) hh.1 h.1,
    helper_side_derivative (Or.inr rfl) (hc.continuousWithinAt.tendsto) hh.2 h.2⟩
noncomputable abbrev DerivativeAtTheExceptionalPoint := @exercise_5_9

theorem helper_complex_endpoint {u v : ℝ → ℂ} {p : ℂ}
    (hu : Tendsto u (𝓝[>] 0) (𝓝 0)) (hd : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt u (v t) t)
    (hv : Tendsto v (𝓝[>] 0) (𝓝 p)) :
    Tendsto (fun t => u t/(t:ℂ)) (𝓝[>] (0:ℝ)) (𝓝 p) := by
  have H {w W : ℝ → ℝ} {r : ℝ} (hw : Tendsto w (𝓝[>] 0) (𝓝 0))
      (hW : ∀ᶠ t in 𝓝[>] (0:ℝ), HasDerivAt w (W t) t)
      (hr : Tendsto W (𝓝[>] 0) (𝓝 r)) : Tendsto (fun t => w t/t) (𝓝[>] 0) (𝓝 r) :=
    HasDerivAt.lhopital_zero_nhdsGT (g := id) (g' := fun _ => 1) hW
      (Eventually.of_forall hasDerivAt_id) (Eventually.of_forall fun _ => one_ne_zero) hw
      nhdsWithin_le_nhds (by simpa)
  have d := hd.mono fun t ht => remark_5_16.mp (ht.hasDerivWithinAt (s := univ))
  simp only [hasDerivWithinAt_univ] at d
  have l := H (w := fun t => (u t).re) (W := fun t => (v t).re) (r := p.re)
    (Complex.continuous_re.continuousAt.tendsto.comp hu) (d.mono fun _ h => h.1)
    (Complex.continuous_re.continuousAt.tendsto.comp hv)
  have k := H (w := fun t => (u t).im) (W := fun t => (v t).im) (r := p.im)
    (Complex.continuous_im.continuousAt.tendsto.comp hu) (d.mono fun _ h => h.2)
    (Complex.continuous_im.continuousAt.tendsto.comp hv)
  have K := ((Complex.continuous_ofReal.tendsto _).comp l).add
    (((Complex.continuous_ofReal.tendsto _).comp k).mul_const Complex.I)
  rw [Complex.re_add_im] at K
  apply K.congr'
  filter_upwards with t
  simp only [Function.comp_apply,Complex.ofReal_div,div_mul_eq_mul_div,← add_div,Complex.re_add_im]
noncomputable abbrev ComplexEndpointSlopeByRealComponents := @helper_complex_endpoint

theorem exercise_5_10 {u v U V : ℝ → ℂ} {p q : ℂ} (hq : q ≠ 0)
    (hu : Tendsto u (𝓝[>] 0) (𝓝 0)) (hv : Tendsto v (𝓝[>] 0) (𝓝 0))
    (du : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt u (U t) t)
    (dv : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt v (V t) t)
    (hU : Tendsto U (𝓝[>] 0) (𝓝 p)) (hV : Tendsto V (𝓝[>] 0) (𝓝 q)) :
    Tendsto (fun t => u t/v t) (𝓝[>] 0) (𝓝 (p/q)) := by
  have h := (nhdsGT_basis (0:ℝ)).mem_of_mem one_pos
  have H := helper_complex_endpoint hu (Eventually.mono h du) hU
  have K := helper_complex_endpoint hv (Eventually.mono h dv) hV
  apply (H.div K hq).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)) _ _
noncomputable abbrev ComplexEndpointRatioWithSeparateDerivativeLimits := @exercise_5_10

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
