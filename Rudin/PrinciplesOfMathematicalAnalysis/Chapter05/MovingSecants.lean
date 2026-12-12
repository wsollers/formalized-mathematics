import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.DividedDifference

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

variable {u v : ℕ → ℝ}

theorem helper_weighted_secants (h : HasDerivAt f m 0)
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0))
    (hn : ∀ n, u n ≠ 0) (hp : ∀ n, 0 < v n) (lt : ∀ n, u n < v n)
    (B : ∀ n, v n/(v n-u n) ≤ a) :
    Tendsto (fun n => (f (v n)-f (u n))/(v n-u n)) atTop (𝓝 m) := by
  let S := fun t => (f t - f 0)/t
  have L : Tendsto S (𝓝[≠] 0) (𝓝 m) := by
    apply (hasDerivAt_iff_tendsto_slope.mp h).congr
    intro t
    simp [S,slope_def_field]
  have U := L.comp (tendsto_nhdsWithin_iff.mpr ⟨hu,Eventually.of_forall hn⟩)
  have V := L.comp (tendsto_nhdsWithin_iff.mpr ⟨hv,Eventually.of_forall fun n => (hp n).ne'⟩)
  have K := (V.sub U).norm.const_mul a
  rw [sub_self,norm_zero,mul_zero] at K
  have Z : Tendsto (fun n => v n/(v n-u n)*(S (v n)-S (u n))) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) K
    rw [norm_mul,Real.norm_eq_abs,abs_of_pos (div_pos (hp n) (sub_pos.mpr (lt n)))]
    exact mul_le_mul_of_nonneg_right (B n) (norm_nonneg _)
  have W := U.add Z
  rw [add_zero] at W
  apply W.congr
  intro n
  simp only [Function.comp_apply,S]
  have p := hp n
  have q := hn n
  have r := sub_pos.mpr (lt n)
  field_simp
  ring
noncomputable abbrev WeightedSecantLimit := @helper_weighted_secants

theorem exercise_5_19 (h : HasDerivAt f m 0)
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0))
    (hn : ∀ n, u n < 0) (hp : ∀ n, 0 < v n) :
    Tendsto (fun n => (f (v n)-f (u n))/(v n-u n)) atTop (𝓝 m) :=
  helper_weighted_secants (a := 1) h hu hv (fun n => (hn n).ne) hp
    (fun n => (hn n).trans (hp n)) (fun n =>
      (div_le_iff₀ (sub_pos.mpr ((hn n).trans (hp n)))).mpr (by linarith [hn n]))
noncomputable abbrev SecantsAcrossZero := @exercise_5_19

theorem exercise_5_19_b (h : HasDerivAt f m 0)
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0))
    (hn : ∀ n, 0 < u n) (lt : ∀ n, u n < v n) (B : ∀ n, v n/(v n-u n) ≤ a) :
    Tendsto (fun n => (f (v n)-f (u n))/(v n-u n)) atTop (𝓝 m) :=
  helper_weighted_secants h hu hv (fun n => (hn n).ne') (fun n => (hn n).trans (lt n)) lt B
noncomputable abbrev SecantsWithBoundedRelativeSpacing := @exercise_5_19_b

theorem exercise_5_19_c (h : ∀ t ∈ Ioo (-1:ℝ) 1, HasDerivAt f (F t) t)
    (k : ContinuousAt F 0) (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0))
    (H : ∀ n, -1 < u n ∧ u n < v n ∧ v n < 1) :
    Tendsto (fun n => (f (v n)-f (u n))/(v n-u n)) atTop (𝓝 (F 0)) := by
  have A (n : ℕ) : ∃ t ∈ Ioo (u n) (v n), f (v n)-f (u n) = (v n-u n)*F t := by
    have P (t : ℝ) (ht : t ∈ Icc (u n) (v n)) :=
      h t ⟨(H n).1.trans_le ht.1,ht.2.trans_lt (H n).2.2⟩
    exact theorem_5_10 (H n).2.1 (fun t ht => (P t ht).continuousAt.continuousWithinAt)
      (fun t ht => P t (Ioo_subset_Icc_self ht))
  choose w hw e using A
  have W : Tendsto w atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le hu hv
    (fun n => (hw n).1.le) (fun n => (hw n).2.le)
  apply (k.tendsto.comp W).congr
  intro n
  rw [e n,mul_div_cancel_left₀ _ (sub_ne_zero.mpr (H n).2.1.ne')]
  rfl
noncomputable abbrev SecantsAtContinuousDerivative := @exercise_5_19_c


open Real in
theorem exercise_5_19_counter :
    ∃ (f : ℝ → ℝ) (u v : ℕ → ℝ) (l : ℝ), Differentiable ℝ f ∧ ¬ContinuousAt (deriv f) 0 ∧
      (∀ n, -1 < u n ∧ u n < v n ∧ v n < 1) ∧ Tendsto u atTop (𝓝 0) ∧
      Tendsto v atTop (𝓝 0) ∧ Tendsto (fun n => (f (v n)-f (u n))/(v n-u n)) atTop (𝓝 l) ∧
      l ≠ deriv f 0 := by
  obtain ⟨w,hw,H⟩ := helper_phase zero_lt_one 0
  have W := hw.mono_right nhdsWithin_le_nhds
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((H.and (hw.eventually self_mem_nhdsWithin)).and
    (W.eventually (gt_mem_nhds zero_lt_one)))
  let v := fun n => w (n+N)
  let u := fun n => v n/(1+v n*(π/2))
  have P (n : ℕ) : 0 < v n := (hN _ (Nat.le_add_left N n)).1.2
  have Q (n : ℕ) : 0 < u n := by unfold u; have := P n; positivity
  have V : Tendsto v atTop (𝓝 0) := W.comp (tendsto_add_atTop_nat N)
  have K := (V.mul_const (π/2)).const_add 1
  simp only [zero_mul,add_zero] at K
  have U : Tendsto u atTop (𝓝 0) := by simpa [u] using! V.div K one_ne_zero
  refine ⟨example_5_6 2,u,v,-(2/π),example_5_6_discontinuous.1,example_5_6_discontinuous.2,
    fun n => ⟨by linarith [Q n],?_,(hN _ (Nat.le_add_left N n)).2⟩,U,V,?_,?_⟩
  · unfold u
    exact div_lt_self (P n) (lt_add_of_pos_right _ (mul_pos (P n) (by positivity)))
  · have L := (tendsto_const_nhds (x := -(2/π))).div K one_ne_zero
    rw [div_one] at L
    apply L.congr
    intro n
    have h := (hN (n+N) (Nat.le_add_left N n)).1.1
    simp only [Real.rpow_neg_one,sin_zero,cos_zero] at h
    have hp := P n
    have E : 1/u n = π/2+(v n)⁻¹ := by unfold u; field_simp; ring
    have S : sin (1/u n) = 1 := by rw [E,sin_add,sin_pi_div_two,cos_pi_div_two,h.2]; ring
    have A : sin (1/v n) = 0 := by rw [one_div]; exact h.1
    simp only [example_5_6,S,A,mul_zero,mul_one]
    simp only [Pi.div_apply,u]
    field_simp
    ring
  rw [example_5_6_zero.deriv]
  exact neg_ne_zero.mpr (by positivity)
noncomputable abbrev MovingSecantsConvergingToWrongDerivative := @exercise_5_19_counter

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
