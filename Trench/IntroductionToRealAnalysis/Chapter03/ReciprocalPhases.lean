import Trench.IntroductionToRealAnalysis.Chapter03.Asymptotics

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open scoped Topology

private theorem no_cos : ¬ ∃ L, Tendsto (fun x : ℝ => cos (1/x)) (𝓝[>] 0) (𝓝 L) := by
  rintro ⟨L,k⟩
  have H : Tendsto cos atTop (𝓝 L) := by
    simpa [Function.comp_def,one_div] using k.comp tendsto_inv_atTop_nhdsGT_zero
  have e (x : ℝ) : L = cos x := tendsto_nhds_unique (H.comp (Chapter02.phase x))
    (tendsto_const_nhds.congr (fun n => (cos_add_nat_mul_two_pi x n).symm))
  have h := (e 0).symm.trans (e π)
  norm_num at h

private theorem vanish {p : ℝ} (e : 0 < p) :
    Tendsto (fun x : ℝ => x^p) (𝓝[>] 0) (𝓝 0) := by
  simpa [zero_rpow e.ne'] using
    ((continuousAt_rpow_const 0 p (.inr e.le)).continuousWithinAt (s := Ioi 0)).tendsto

private theorem reciprocal_classes (p b : ℝ) (e : 0 < b) (u : b ≤ 1) (G D : ℝ → ℝ)
    (d : ∀ x, HasDerivAt G (D x) x) (c : Continuous D) (g : ∀ x, |G x| ≤ 1)
    (w : ∀ x, |D x| ≤ 1) (z : G (1/b) = 0)
    (ng : ¬ ∃ L, Tendsto (fun x : ℝ => G (1/x)) (𝓝[>] 0) (𝓝 L))
    (nd : ¬ ∃ L, Tendsto (fun x : ℝ => D (1/x)) (𝓝[>] 0) (𝓝 L)) :
    let f := fun x : ℝ => p*x^(p-1)*G (1/x)-x^(p-2)*D (1/x)
    (ProperAfterFillingEnds f 0 b ↔ 2 ≤ p) ∧ (Origin f b ↔ 0 < p) ∧
    (0 < p → AtLeft f 0 b 0) := by
  intro f
  let F := fun x : ℝ => x^p*G (1/x)
  have C : Continuous G := continuous_iff_continuousAt.mpr fun x => (d x).continuousAt
  have H : ContinuousOn f (Ioc 0 b) := by
    intro x hx
    have a := hx.1
    have L : ContinuousAt (fun t : ℝ => 1/t) x := continuousAt_const.div continuousAt_id a.ne'
    exact (((continuousAt_const.mul (continuousAt_rpow_const x (p-1) (.inl a.ne'))).mul
      (C.continuousAt.comp L)).sub ((continuousAt_rpow_const x (p-2) (.inl a.ne')).mul
      (c.continuousAt.comp L))).continuousWithinAt
  have A (x : ℝ) (hx : x ∈ Ioc 0 b) : HasDerivAt F (f x) x := by
    have h := hx.1
    simp only [F,f,one_div]
    convert! (hasDerivAt_rpow_const (x := x) (p := p) (.inl h.ne')).mul
      ((d x⁻¹).comp x ((hasDerivAt_id' x).inv h.ne')) using 1
    simp only [Function.comp_apply,Pi.inv_apply]; rw [rpow_sub h p 2,rpow_two]; field_simp; ring
  have V (k : 0 < p) : AtLeft f 0 b 0 := by
    have t : Tendsto F (𝓝[>] 0) (𝓝 0) := Chapter02.damp (vanish k) (fun x => g (1/x))
    simpa only [F,z,mul_zero,sub_zero] using left_by_primitive e H A t
  refine ⟨⟨?_,?_⟩,⟨?_,fun t => ⟨_,V t⟩⟩,V⟩
  · rintro ⟨v,r,i⟩
    by_contra! l
    obtain ⟨M,_,m⟩ := absoluteBound i.2.1
    have T := bounded_zero (f := f) (M := M) (by
      filter_upwards [Ioo_mem_nhdsGT e] with x hx; rw [r hx]; exact m _ (Ioo_subset_Icc_self hx))
      (vanish (sub_pos.mpr l))
    have U : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have W := ((Chapter02.damp U (g := fun x => G (1/x)) (fun x => g _)).const_mul p).sub T
    refine nd ⟨_,W.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have X : x^(p-1)*x^(2-p) = x := by rw [← rpow_add hx,show p-1+(2-p) = 1 by ring,rpow_one]
    have Y : x^(p-2)*x^(2-p) = 1 := by rw [← rpow_add hx,show p-2+(2-p) = 0 by ring,rpow_zero]
    unfold f
    linear_combination -p*G (1/x)*X + D (1/x)*Y
  · intro l
    have B : Bd f 0 b := by
      refine ⟨-(|p|+1),|p|+1,fun x hx => abs_le.mp ?_⟩
      have m (r : ℝ) (h : 0 ≤ r) : |x^r| ≤ 1 := by
        rw [abs_of_nonneg (rpow_nonneg hx.1 _)]
        exact rpow_le_one hx.1 (hx.2.trans u) h
      unfold f
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul,abs_mul]
        exact (mul_le_of_le_one_right (by positivity) (g _)).trans
          (mul_le_of_le_one_right (abs_nonneg _) (m _ (by linarith)))
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (w _)).trans (m _ (by linarith))
    exact ⟨f,fun _ _ => rfl,(exercise_3_4_1_b e B (local_cont ordConnected_Ioc H)).1⟩
  rintro ⟨L,_,_,t⟩
  have T : Tendsto F (𝓝[>] 0) (𝓝 (F b-L)) := by
    apply (t.const_sub (F b)).congr'
    filter_upwards [Ioc_mem_nhdsGT e] with x hx
    have J : Icc x b ⊆ Ioc 0 b := fun _ hy => ⟨hx.1.trans_le hy.1,hy.2⟩
    rw [primitive hx.2 (H.mono J) (fun _ hy => A _ (J hy)),sub_sub_cancel]
  by_contra! n
  rcases n.eq_or_lt with rfl|n
  · exact ng ⟨_,by simpa [F] using T⟩
  refine ng ⟨_,(T.mul (vanish (neg_pos.mpr n))).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have P := rpow_pos_of_pos hx p
  unfold F; rw [rpow_neg hx.le]; field_simp

theorem exercise_3_4_4_a (p : ℝ) :
    let f := fun x : ℝ => p*x^(p-1)*sin (1/x)-x^(p-2)*cos (1/x)
    (ProperAfterFillingEnds f 0 (1/π) ↔ 2 ≤ p) ∧ (Origin f (1/π) ↔ 0 < p) ∧
    (0 < p → AtLeft f 0 (1/π) 0) :=
  reciprocal_classes p _ (by positivity) ((div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_three]))
    sin cos hasDerivAt_sin continuous_cos abs_sin_le_one abs_cos_le_one (by simp)
    Chapter02.sinNoRight no_cos
abbrev ReciprocalSineDerivativeClasses := exercise_3_4_4_a -- 176:10-22

theorem exercise_3_4_4_b_corrected (p : ℝ) :
    let f := fun x : ℝ => p*x^(p-1)*cos (1/x)+x^(p-2)*sin (1/x)
    (ProperAfterFillingEnds f 0 (2/π) ↔ 2 ≤ p) ∧ (Origin f (2/π) ↔ 0 < p) ∧
    (0 < p → AtLeft f 0 (2/π) 0) := by
  simpa [mul_neg,sub_neg_eq_add] using
    reciprocal_classes p (2/π) (by positivity) ((div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_three]))
      cos (fun x => -sin x) hasDerivAt_cos continuous_sin.neg abs_cos_le_one
      (fun x => by simpa using abs_sin_le_one x)
      (by rw [show 1/(2/π) = π/2 by field_simp,cos_pi_div_two]) no_cos
      (fun ⟨L,t⟩ => Chapter02.sinNoRight ⟨-L,by simpa using t.neg⟩)
abbrev ReciprocalCosineDerivativeClasses := exercise_3_4_4_b_corrected -- 176:23-31

-- The existence of a cutoff limit alone does not rule out a proper integral.
private theorem strict_phase (f : ℝ → ℝ → ℝ) (b : ℝ)
    (H : ∀ p : ℝ, (ProperAfterFillingEnds (f p) 0 b ↔ 2 ≤ p) ∧
      (Origin (f p) b ↔ 0 < p) ∧ (0 < p → AtLeft (f p) 0 b 0)) :
    (∀ p : ℝ, StrictlyImproperAtLeft (f p) 0 b ↔ 0 < p ∧ p < 2) ∧
      (AtLeft (f 2) 0 b 0 ∧ ProperAfterFillingEnds (f 2) 0 b) := by
  refine ⟨fun p => ?_,(H 2).2.2 (by norm_num),(H 2).1.mpr le_rfl⟩
  change (Origin (f p) b ∧ ¬ ProperAfterFillingEnds (f p) 0 b) ↔ _
  rw [(H p).2.1,(H p).1,not_le]

theorem answer_3_4_4_a_counterexample :
    let f := fun p x : ℝ => p*x^(p-1)*sin (1/x)-x^(p-2)*cos (1/x)
    (∀ p : ℝ, StrictlyImproperAtLeft (f p) 0 (1/π) ↔ 0 < p ∧ p < 2) ∧
      (AtLeft (f 2) 0 (1/π) 0 ∧ ProperAfterFillingEnds (f 2) 0 (1/π)) := by
  intro f
  exact strict_phase f (1/π) exercise_3_4_4_a
abbrev SineDerivativeNonproperRange := answer_3_4_4_a_counterexample -- 564:6-9

theorem answer_3_4_4_b_counterexample :
    let f := fun p x : ℝ => p*x^(p-1)*cos (1/x)+x^(p-2)*sin (1/x)
    (∀ p : ℝ, StrictlyImproperAtLeft (f p) 0 (2/π) ↔ 0 < p ∧ p < 2) ∧
      (AtLeft (f 2) 0 (2/π) 0 ∧ ProperAfterFillingEnds (f 2) 0 (2/π)) := by
  intro f
  exact strict_phase f (2/π) exercise_3_4_4_b_corrected
abbrev CosineDerivativeNonproperRange := answer_3_4_4_b_counterexample -- 564:10-13

theorem example_3_4_1 :
    let f := fun x : ℝ => 2*x*sin (1/x)-cos (1/x)
    let a := -2/π
    (∀ x < 0, HasDerivAt (fun t => t^2*sin (1/t)) (f x) x) ∧
    (∀ x ∈ Ico a 0, area f a x = x^2*sin (1/x)+4/π^2) ∧
    AtRight f a 0 (4/π^2) ∧ (∀ g, EqOn f g (Ico a 0) → Has g a 0 (4/π^2)) ∧
    ¬ ∃ L, Tendsto f (𝓝[<] 0) (𝓝 L) := by
  intro f a
  have e : a < 0 := div_neg_of_neg_of_pos (by norm_num) pi_pos
  have d (x : ℝ) (hx : x < 0) : HasDerivAt (fun t => t^2*sin (1/t)) (f x) x := by
    simp only [f,one_div]
    convert! ((hasDerivAt_id' x).pow 2).mul
      ((hasDerivAt_sin x⁻¹).comp x ((hasDerivAt_id' x).inv hx.ne)) using 1
    simp only [Function.comp_apply,Pi.pow_apply,Pi.inv_apply]; push_cast; field_simp [hx.ne]; ring
  have C : ContinuousOn f (Ico a 0) := by
    intro x hx; have n := hx.2.ne; unfold f; fun_prop (disch := exact n)
  have W (x : ℝ) (hx : x ∈ Ico a 0) : area f a x = x^2*sin (1/x)+4/π^2 := by
    have H : Icc a x ⊆ Ico a 0 := fun _ h => ⟨h.1,h.2.trans_lt hx.2⟩
    rw [primitive hx.1 (C.mono H) (fun t ht => d t (H ht).2)]
    unfold a; rw [show 1/(-2/π) = -(π/2) by field_simp,sin_neg,sin_pi_div_two]; ring
  have U : Tendsto (fun x : ℝ => x) (𝓝[<] 0) (𝓝 0) := nhdsWithin_le_nhds
  have T : Tendsto (area f a) (𝓝[<] 0) (𝓝 (4/π^2)) := by
    have t := (Chapter02.damp (show Tendsto (fun x : ℝ => x^2) (𝓝[<] 0) (𝓝 0)
      by simpa using U.pow 2) (g := fun x => sin (1/x)) (fun _ => abs_sin_le_one _)).add_const (4/π^2)
    rw [zero_add] at t
    exact t.congr' ((eventually_mem_set.mpr (Ico_mem_nhdsLT e)).mono fun _ hx => (W _ hx).symm)
  have B : Bd f a 0 := by
    refine ⟨-(-2*a+1),-2*a+1,fun x hx => abs_le.mp ?_⟩
    unfold f
    apply (abs_sub _ _).trans
    rw [abs_mul]
    apply add_le_add _ (abs_cos_le_one _)
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans
      (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)
  obtain ⟨_,J,K⟩ := exercise_3_4_1_a e B (local_cont ordConnected_Ico C)
  have V := tendsto_nhds_unique J.2.2 T
  refine ⟨d,W,by rwa [V] at J,by rwa [V] at K,?_⟩
  rintro ⟨L,t⟩
  have N : Tendsto (fun x : ℝ => -x) (𝓝[>] 0) (𝓝[<] 0) := by
    have u : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using u.neg,
      eventually_mem_nhdsWithin.mono fun _ h => mem_Iio.mpr (neg_neg_of_pos (mem_Ioi.mp h))⟩
  refine no_cos ⟨_,(((Chapter02.damp U (g := fun x => sin (1/x))
    (fun _ => abs_sin_le_one _)).const_mul 2).sub t |>.comp N).congr ?_⟩
  intro x; simp [Function.comp_def,f]; ring
abbrev BoundedOscillatingEndpointWithNoTrace := example_3_4_1 -- 163:33-67

end Trench.IntroductionToRealAnalysis.Chapter03
