import Trench.IntroductionToRealAnalysis.Chapter06.Stretch

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Set Filter Metric Asymptotics
open scoped Topology
open Chapter05 (E)
variable {n m : ℕ} {F : E n → E m} {a : E n} {ε : ℝ}

private lemma high (w : E m) (A : Mat m n) (v : E n)
    (e : ‖w-act A v‖ ≤ ε*‖v‖) : ‖w‖ ≤ (‖act A‖+ε)*‖v‖ := by
  nlinarith [norm_sub_norm_le w (act A v),(act A).le_opNorm v]

private lemma low (w : E n) {A : Mat n n} (u : IsUnit A) (v : E n)
    (e : ‖w-act A v‖ ≤ ε*‖v‖) : (‖act A⁻¹‖⁻¹-ε)*‖v‖ ≤ ‖w‖ := by
  rw [norm_sub_rev] at e
  nlinarith [norm_sub_norm_le (act A v) w,reverseStretch u v]

theorem p395_l41 (h : DifferentiableAt ℝ F a) (x : E n) (d : DifferentiableAt ℝ F x) :
    HasFDerivAt (fun z => F z-act (D F a) z) (act (D F x)-act (D F a)) x ∧
    HasFDerivAt (fun z => F z-act (D F a) z) (0 : E n →L[ℝ] E m) a := by
  rw [p392_l03 h,p392_l03 d]
  exact ⟨d.hasFDerivAt.sub (fderiv ℝ F a).hasFDerivAt,by
    simpa using! h.hasFDerivAt.sub (fderiv ℝ F a).hasFDerivAt⟩

theorem p396_l43_counterexample (x : E n) (A : Mat m n) (F : E n → E m) (ε : ℝ) :
    ¬ ‖F x-F x-act A (x-x)‖ < ε*‖x-x‖ := by simp

theorem p396_l43_corrected (c : ContDiffAt ℝ 1 F a) (e : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ ball a δ, ∀ y ∈ ball a δ,
      ‖F x-F y-act (D F a) (x-y)‖ ≤ ε/2*‖x-y‖ := by
  rw [p392_l03 (c.differentiableAt one_ne_zero)]
  have h := isLittleO_iff.mp (hasStrictFDerivAt_iff_isLittleO.mp
    (c.hasStrictFDerivAt one_ne_zero)) (half_pos e)
  obtain ⟨δ,p,t⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨δ,p,fun x hx y hy => t (y := (x,y)) (by
    rw [Prod.dist_eq]; exact max_lt hx hy)⟩

theorem lemma_6_2_5_counterexample (ε : ℝ) (a : E n) (F : E n → E m) :
    ¬ ‖F a-F a‖ < (‖act (D F a)‖+ε)*‖a-a‖ := by simp

theorem lemma_6_2_5_corrected (c : ContDiffAt ℝ 1 F a) (e : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ ball a δ, ∀ y ∈ ball a δ, x ≠ y →
      ‖F x-F y‖ < (‖act (D F a)‖+ε)*‖x-y‖ := by
  obtain ⟨δ,p,h⟩ := p396_l43_corrected c e
  exact ⟨δ,p,fun x hx y hy ne => (high _ _ _ (h x hx y hy)).trans_lt
    (mul_lt_mul_of_pos_right (by linarith) (norm_pos_iff.mpr (sub_ne_zero.mpr ne)))⟩

theorem lemma_6_2_6 {F : E n → E n} (c : ContDiffAt ℝ 1 F a)
    (u : IsUnit (D F a)) (e : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ ball a δ, ∀ y ∈ ball a δ,
      (‖act (D F a)⁻¹‖⁻¹-ε)*‖x-y‖ ≤ ‖F x-F y‖ := by
  obtain ⟨δ,p,h⟩ := p396_l43_corrected c e
  exact ⟨δ,p,fun x hx y hy => low _ u _ ((h x hx y hy).trans
    (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))⟩

def secantError (F : E n → E m) (p : E n × E n) :=
  ‖F p.2-F p.1-fderiv ℝ F p.1 (p.2-p.1)‖ / ‖p.2-p.1‖

theorem p397_l99_counterexample (x : E n) (F : E n → E m) (ε : ℝ) :
    ¬ ‖F x-F x-fderiv ℝ F x (x-x)‖ < ε*‖x-x‖ := by simp

theorem p397_l34 (c : ContDiffAt ℝ 1 F a) (e : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ ball a δ, ∀ y ∈ ball a δ, ∀ i j,
      |D F y i j-D F x i j| < ε := by
  obtain ⟨U,s,o,m⟩ := _root_.mem_nhds_iff.mp (c.eventually (by simp))
  have t : ContDiffOn ℝ 1 F U := fun z h => (show ContDiffAt ℝ 1 F z from s h).contDiffWithinAt
  have d (i j) : ContinuousAt (fun z => D F z i j) a :=
    (((Lebl.BasicAnalysis2.Chapter08.proposition_8_4_6 o).mp t i j).2).continuousAt
      (o.mem_nhds m)
  have h : ∀ᶠ z in 𝓝 a, ∀ i j, dist (D F z i j) (D F a i j) < ε/2 := by
    simp only [eventually_all]
    exact fun i j => (d i j).eventually (ball_mem_nhds _ (half_pos e))
  obtain ⟨δ,p,w⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨δ,p,fun x hx y hy i j => ?_⟩
  rw [← Real.dist_eq]
  exact (dist_triangle_right _ _ (D F a i j)).trans_lt
    ((add_lt_add (w hy i j) (w hx i j)).trans_eq (add_halves ε))

theorem p397_l48 {x y : E n} (ne : x ≠ y)
    (c : ∀ z ∈ segment ℝ x y, DifferentiableAt ℝ F z) (i : Fin m) :
    ∃ z ∈ openSegment ℝ x y, F y i-F x i = ∑ j, D F z i j*(y j-x j) := by
  have h (z) (hz : z ∈ segment ℝ x y) := (differentiableAt_piLp 2).mp (c z hz) i
  obtain ⟨z,hz,_,_,_,w⟩ := Chapter05.theorem_5_4_5_corrected ne
    (h x (left_mem_segment _ _ _)).continuousAt.continuousWithinAt
    (h y (right_mem_segment _ _ _)).continuousAt.continuousWithinAt
    (fun t ht => h _ (by rw [Chapter05.p298_l22]; exact ⟨t,Ioo_subset_Icc_self ht,rfl⟩))
  exact ⟨z,hz,w⟩

theorem p397_l09 {K : Set (E n)} (h : ∀ x ∈ K, ContDiffAt ℝ 1 F x) :
    ContinuousOn (secantError F) (K ×ˢ K) := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  apply ContinuousAt.continuousWithinAt
  have c := h x hx
  have t := c.continuousAt_fderiv one_ne_zero
  by_cases ne : y = x
  · subst y
    rw [Metric.continuousAt_iff]
    intro ε e
    obtain ⟨r,rp,q⟩ := p396_l43_corrected c (half_pos e)
    obtain ⟨s,sp,b⟩ := Metric.continuousAt_iff.mp t (ε/2) (half_pos e)
    refine ⟨min r s,lt_min rp sp,?_⟩
    rintro ⟨z,w⟩ hz
    rw [Prod.dist_eq] at hz
    have i := max_lt_iff.mp (lt_min_iff.mp hz).1
    have j := b (max_lt_iff.mp (lt_min_iff.mp hz).2).1
    rw [dist_eq_norm,norm_sub_rev] at j
    have v := q w i.2 z i.1
    rw [p392_l03 (c.differentiableAt one_ne_zero)] at v
    simp only [secantError,sub_self,map_zero,norm_zero,zero_div,dist_zero_right,
      Real.norm_eq_abs,abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
    by_cases t' : w = z
    · simpa [t'] using e
    have l := norm_pos_iff.mpr (sub_ne_zero.mpr t')
    rw [div_lt_iff₀ l]
    have p := ((fderiv ℝ F x-fderiv ℝ F z).le_opNorm (w-z)).trans_lt
      (mul_lt_mul_of_pos_right j l)
    rw [ContinuousLinearMap.sub_apply] at p
    have a := norm_add_le (F w-F z-fderiv ℝ F x (w-z))
      (fderiv ℝ F x (w-z)-fderiv ℝ F z (w-z))
    rw [sub_add_sub_cancel] at a
    linarith [mul_pos e l]
  · have a := c.continuousAt
    have b := (h y hy).continuousAt
    exact (((b.comp continuousAt_snd).sub (a.comp continuousAt_fst)).sub
      ((t.comp continuousAt_fst).clm_apply (continuousAt_snd.sub continuousAt_fst))).norm.div
      (continuousAt_snd.sub continuousAt_fst).norm (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ne))

theorem p397_l99_corrected (c : ContDiffAt ℝ 1 F a) (e : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ ball a δ, ∀ y ∈ ball a δ,
      ‖F y-F x-fderiv ℝ F x (y-x)‖ ≤ ε*‖y-x‖ := by
  have h : ContinuousAt (secantError F) (a,a) := by
    obtain ⟨U,s,o,m⟩ := _root_.mem_nhds_iff.mp (c.eventually (by simp))
    exact (p397_l09 (K := U) (fun _ h => s h) (a,a) ⟨m,m⟩).continuousAt
      ((o.prod o).mem_nhds ⟨m,m⟩)
  obtain ⟨δ,p,k⟩ := Metric.eventually_nhds_iff.mp
    (h.eventually (gt_mem_nhds (show secantError F (a,a) < ε by simpa [secantError] using e)))
  refine ⟨δ,p,fun x hx y hy => ?_⟩
  by_cases d : y = x
  · simp [d]
  exact ((div_lt_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr d))).mp
    (k (y := (x,y)) (by rw [Prod.dist_eq]; exact max_lt hx hy))).le

theorem p398_l03 {K : Set (E n)} (k : IsCompact K) (d : ∀ x ∈ K, ContDiffAt ℝ 1 F x) :
    (∃ b, ∀ z ∈ K ×ˢ K, ‖secantError F z‖ ≤ b) ∧
    ∃ g, ∀ x ∈ K, ‖fderiv ℝ F x‖ ≤ g :=
  ⟨(k.prod k).exists_bound_of_continuousOn (p397_l09 d),
   k.exists_bound_of_continuousOn (show ContinuousOn (fderiv ℝ F) K from fun x hx =>
     ((d x hx).continuousAt_fderiv one_ne_zero).continuousWithinAt)⟩

theorem lemma_6_2_7 {K : Set (E n)} (k : IsCompact K) (h : p395_l32 F K) :
    ∃ M : ℝ, ∀ x ∈ K, ∀ y ∈ K, ‖F y-F x‖ ≤ M*‖y-x‖ := by
  obtain ⟨U,o,s,c⟩ := h
  have d (x) (hx : x ∈ K) := c.contDiffAt (o.mem_nhds (s hx))
  obtain ⟨⟨b,hb⟩,g,hg⟩ := p398_l03 k d
  refine ⟨g+b,fun x hx y hy => ?_⟩
  by_cases ne : y = x
  · simp [ne]
  have w := hb (x,y) ⟨hx,hy⟩
  rw [Real.norm_eq_abs] at w
  have v := (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr ne))).mp
    ((le_abs_self (secantError F (x,y))).trans w)
  rw [← p392_l03 ((d x hx).differentiableAt one_ne_zero)] at v
  refine (high _ _ _ v).trans (mul_le_mul_of_nonneg_right (add_le_add_left ?_ _) (norm_nonneg _))
  rw [p392_l03 ((d x hx).differentiableAt one_ne_zero)]; exact hg x hx

theorem exercise_6_2_17 (h : DifferentiableAt ℝ F a) (e : 0 < ε) :
    ∃ δ > 0, ∀ x, ‖x-a‖ < δ → ‖F x-F a‖ ≤ (‖act (D F a)‖+ε)*‖x-a‖ := by
  obtain ⟨δ,p,q⟩ := Metric.eventually_nhds_iff.mp
    (isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp (error_iff.mp (p392_l73 h))) e)
  exact ⟨δ,p,fun x hx => high _ _ _ (q (by rwa [dist_eq_norm]))⟩

theorem exercise_6_2_18 {F : E n → E n} (h : DifferentiableAt ℝ F a)
    (u : IsUnit (D F a)) (e : 0 < ε) :
    ∃ δ > 0, ∀ x, ‖x-a‖ < δ → (‖act (D F a)⁻¹‖⁻¹-ε)*‖x-a‖ ≤ ‖F x-F a‖ := by
  obtain ⟨δ,p,q⟩ := Metric.eventually_nhds_iff.mp
    (isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp (error_iff.mp (p392_l73 h))) e)
  exact ⟨δ,p,fun x hx => low _ u _ (q (by rwa [dist_eq_norm]))⟩

abbrev SubtractFrozenDerivative := @p395_l41 -- 395:41-396:15
abbrev FrozenErrorOnTheDiagonal := @p396_l43_counterexample -- 396:25-43
abbrev UniformTwoPointErrorWithWeakBound := @p396_l43_corrected -- 396:25-43
abbrev IdenticalInputsBreakStrictBound := @lemma_6_2_5_counterexample -- 395:35-40
abbrev LocalUpperEstimateOffDiagonal := @lemma_6_2_5_corrected -- 395:35-40
abbrev LowerEstimateOnNeighborhood := @lemma_6_2_6 -- 396:48-74
abbrev MovingErrorOnTheDiagonal := @p397_l99_counterexample -- 397:92-101
abbrev PartialOscillationOnASmallBall := @p397_l34 -- 397:34-48
abbrev OneMeanValuePointPerComponent := @p397_l48 -- 397:48-57
abbrev ContinuousRemainderAcrossDiagonal := @p397_l09 -- 397:9-101
abbrev SmallChordRemainderIncludingDiagonal := @p397_l99_corrected -- 397:92-101
abbrev SeparateUniformBoundsOnDerivativeAndRemainder := @p398_l03 -- 398:3-32
abbrev LipschitzOnArbitraryCompactSets := @lemma_6_2_7 -- 397:3-398:32
abbrev UpperBoundAtFixedBase := @exercise_6_2_17 -- 403:13-19
abbrev LowerBoundAtFixedBase := @exercise_6_2_18 -- 403:20-29

end Trench.IntroductionToRealAnalysis.Chapter06
