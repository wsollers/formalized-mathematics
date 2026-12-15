import Bartle.RealAnalysis.Chapter10.Convergence
import Bartle.RealAnalysis.Chapter10.Moments
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter06 Chapter07 Set Real Filter Topology MeasureTheory
open scoped Classical
variable {a b t s M A B : ℝ} {f g α ω : ℝ → ℝ} {I : Region}

theorem hint_10_4_12 (D : ∀ r ∈ Icc a b, HasDerivWithinAt f (g r) (Icc a b) r)
    (i : s ∈ Icc a b) (j : t ∈ Icc a b) (n : s ≠ t) :
    ∃ r ∈ Icc a b, r ∈ Ioo (min t s) (max t s) ∧ slope f t s = g r := by
  have W {u v : ℝ} (p : u ∈ Icc a b) (q : v ∈ Icc a b) (l : u < v) :
      ∃ r ∈ Icc a b, r ∈ Ioo u v ∧ slope f u v = g r := by
    have S := Icc_subset_Icc p.1 q.2
    obtain ⟨r,k,z⟩ := exists_hasDerivAt_eq_slope f g l (fun x h => (D _ (S h)).continuousWithinAt.mono S)
      (fun x h => (D _ (S (Ioo_subset_Icc_self h))).hasDerivAt (mem_of_superset (Icc_mem_nhds h.1 h.2) S))
    exact ⟨r,S (Ioo_subset_Icc_self k),k,by rw [slope_def_field,z]⟩
  rcases n.lt_or_gt with h|h
  · rw [min_eq_right h.le,max_eq_left h.le,slope_comm f t s]; exact W i j h
  rw [min_eq_left h.le,max_eq_right h.le]; exact W j i h

theorem exercise_10_4_12 {F : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (p : a < b)
    (D : ∀ x ∈ I.dom, ∀ r ∈ Icc a b, HasDerivWithinAt (fun s => u s x) (v r x) (Icc a b) r)
    (H : ∀ r ∈ Icc a b, Value I (u r) (F r)) (L : Value I α A) (U : Value I ω B)
    (W : ∀ᵐ x ∂vol I, ∀ r ∈ Icc a b, α x ≤ v r x ∧ v r x ≤ ω x) (j : t ∈ Icc a b) :
    ∃ C, Value I (v t) C ∧ HasDerivWithinAt F C (Icc a b) t := by
  let S := Icc a b \ {t}
  have N : NeBot (𝓝[S] t) := by
    rw [← mem_closure_iff_nhdsWithin_neBot]; rcases j.2.eq_or_lt with h|h
    · subst t; exact closure_mono (show Ioo a b ⊆ Icc a b \ {b} from fun x i => ⟨Ioo_subset_Icc_self i,i.2.ne⟩)
        (by rw [closure_Ioo p.ne]; exact right_mem_Icc.mpr p.le)
    exact closure_mono (show Ioo t b ⊆ S from fun x i => ⟨⟨j.1.trans i.1.le,i.2.le⟩,i.1.ne'⟩)
      (by rw [closure_Ioo h.ne]; exact left_mem_Icc.mpr h.le)
  let q (s x : ℝ) := if s ∈ S then slope (fun r => u r x) t s else α x
  let z (s : ℝ) := if s ∈ S then slope F t s else A
  have R s : Value I (q s) (z s) := by
    by_cases k : s ∈ S
    · simpa [q,z,k,slope_def_field,div_eq_mul_inv,mul_comm] using ((H _ k.1).sub (H t j)).scale (s-t)⁻¹
    simpa [q,z,k] using L
  have P s : ∀ᵐ x ∂vol I, α x ≤ q s x ∧ q s x ≤ ω x := by
    filter_upwards [W,ae_restrict_mem I.measurable] with x w i; unfold q; split
    · next k => obtain ⟨r,l,_,e⟩ := hint_10_4_12 (D _ i) k.1 j k.2; rw [e]; exact w _ l
    exact ⟨le_rfl,(w _ j).1.trans (w _ j).2⟩
  have T {r : ℕ → ℝ} (k : Tendsto r atTop (𝓝[S] t)) : ∃ C, Value I (v t) C ∧ Tendsto (z ∘ r) atTop (𝓝 C) := by
    apply theorem_10_4_5 (u := fun n => q (r n)) (fun n => R _) _ L U (fun n => P _)
    filter_upwards [ae_restrict_mem I.measurable] with x i
    apply ((hasDerivWithinAt_iff_tendsto_slope.mp (D _ i t j)).comp k).congr'
    filter_upwards [k.eventually self_mem_nhdsWithin] with n h; exact (if_pos (show r n ∈ S from h)).symm
  obtain ⟨r,k⟩ := exists_seq_tendsto (𝓝[S] t); obtain ⟨C,K,_⟩ := T k
  refine ⟨C,K,hasDerivWithinAt_iff_tendsto_slope.mpr ?_⟩
  have V : Tendsto z (𝓝[S] t) (𝓝 C) := by
    apply tendsto_iff_seq_tendsto.mpr; intro r h; obtain ⟨_,Y,Z⟩ := T h; rwa [← Y.unique K]
  exact V.congr' ((show ∀ᶠ x in 𝓝[S] t, x ∈ S from self_mem_nhdsWithin).mono fun _ i => if_pos i)

abbrev lap (f : ℝ → ℝ) (t x : ℝ) := exp (-t*x)*f x
abbrev Laplace (f : ℝ → ℝ) (t : ℝ) := ∫ x in Ioi (0:ℝ), lap f t x
abbrev lapD (f : ℝ → ℝ) (t x : ℝ) := -x*exp (-t*x)*f x

theorem lapSlope (f : ℝ → ℝ) (t x : ℝ) : HasDerivAt (fun r => lap f r x) (lapD f t x) t := by
  convert! (((hasDerivAt_id' t).neg.mul_const x).exp.mul_const (f x)) using 1; unfold lapD; simp only [Pi.neg_apply]; ring

theorem lapInt (C : ContinuousOn f (Ici 0)) (m : ∀ x ≥ 0, |f x| ≤ M) (p : 0 < t) : IntegrableOn (lap f t) (Ioi 0) := by
  have H := (rayBridge.mp (exercise_10_3_9_a p).1).mul_const M
  apply H.mono' ((show ContinuousOn (lap f t) (Ioi 0) from ContinuousOn.mul (by fun_prop)
    (C.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x i; rw [Real.norm_eq_abs,lap,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (m x i.le) (exp_pos _).le

theorem example_10_4_6_e (C : ContinuousOn f (Ici 0)) (m : ∀ x ≥ 0, |f x| ≤ M) (p : 0 < a) (i : a < t) :
    HasRay (lapD f t) 0 (∫ x in Ioi (0:ℝ), lapD f t x) ∧
    HasDerivAt (Laplace f) (∫ x in Ioi (0:ℝ), lapD f t x) t := by
  have H := (rayBridge.mp (rayNonneg (exercise_10_3_10_b p) (fun x j => by positivity))).mul_const M
  obtain ⟨J,K⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := lap f) (F' := lapD f) (lt_mem_nhds i)
    ((eventually_gt_nhds i).mono fun r k => (lapInt C m (p.trans k)).1) (lapInt C m (p.trans i))
    ((show ContinuousOn (lapD f t) (Ioi 0) from ContinuousOn.mul (by fun_prop) (C.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x j r k
        have l : a < r := k; have h : 0 < x := j
        rw [Real.norm_eq_abs,lapD,abs_mul,abs_mul,abs_neg,abs_of_pos h,abs_of_pos (exp_pos _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) h.le) (m x h.le) (abs_nonneg _) (by positivity))
    H (Eventually.of_forall fun x r _ => lapSlope f r x)
  exact ⟨rayFromInt J,K⟩

theorem example_10_4_6_d (C : ContinuousOn f (Ici 0)) (m : ∀ x ≥ 0, |f x| ≤ M) (p : 0 < a) :
    (∀ t > a, HasRay (lap f t) 0 (Laplace f t)) ∧ ContinuousOn (Laplace f) (Ioi a) :=
  ⟨fun _ i => rayFromInt (lapInt C m (p.trans i)),fun _ i => (example_10_4_6_e C m p i).2.continuousAt.continuousWithinAt⟩

theorem exercise_10_4_8 (p : 0 < t) : HasRay (fun x => exp (-t*x)) 0 (1/t) ∧
    HasRay (fun x => x*exp (-t*x)) 0 (1/t^2) := ⟨exercise_10_3_9_b p,exercise_10_3_10_b p⟩

abbrev LaplaceContinuity := @example_10_4_6_d
abbrev LaplaceDifferentiation := @example_10_4_6_e
abbrev ExponentialLaplaceChecks := @exercise_10_4_8
abbrev DifferentiateGaugeSlices := @exercise_10_4_12
abbrev ParameterSecantValue := @hint_10_4_12

end
end Bartle.RealAnalysis.Chapter10
