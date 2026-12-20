import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Transform

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter00 Complex Set Filter Function MeasureTheory Metric
open scoped ContDiff Topology Real ComplexConjugate ENat
variable {U V : Set ℂ} {f g : ℂ → ℂ} {z : ℂ} {M : ℝ}

private lemma far (o : IsOpen U) (b : Bornology.IsBounded U) (c : ContinuousOn g U)
    (a : ∀ w ∈ U, ‖g w‖ ≤ M) (h : g =ᶠ[𝓝 z] 0) :
    DifferentiableAt ℂ (areaTerm U g) z := by
  obtain ⟨r,p,t⟩ := Metric.mem_nhds_iff.mp h
  let D (x w : ℂ) := g w / (w-x)^2
  have low {w x} (ne : g w ≠ 0) (hx : x ∈ ball z (r/2)) : r/2 ≤ ‖w-x‖ := by
    rw [← dist_eq_norm_sub]
    have q : r ≤ dist w z := not_lt.mp (fun e => ne (t (mem_ball.mpr e)))
    linarith [mem_ball.mp hx,dist_triangle w x z]
  have bound : ∀ᵐ w ∂volume.restrict U, ∀ x ∈ ball z (r/2),
      ‖D x w‖ ≤ max M 0 / (r/2)^2 := by
    filter_upwards [ae_restrict_mem o.measurableSet] with w hw
    intro x hx
    by_cases e : g w = 0
    · simp only [D,e,zero_div,norm_zero]; positivity
    unfold D; rw [norm_div,norm_pow]
    gcongr
    · exact (a w hw).trans (le_max_left _ _)
    · exact low e hx
  have diff : ∀ᵐ w ∂volume.restrict U, ∀ x ∈ ball z (r/2),
      HasDerivAt (fun y => g w / (w-y)) (D x w) x := by
    refine Eventually.of_forall (fun w x hx => ?_)
    by_cases e : g w = 0
    · simpa [D,e] using hasDerivAt_const (𝕜 := ℂ) x (0:ℂ)
    have l := norm_pos_iff.mp ((half_pos p).trans_le (low e hx))
    simpa [D] using (hasDerivAt_const x (g w)).fun_div
      ((hasDerivAt_const x w).sub (hasDerivAt_id' x)) l
  have m := c.aemeasurable (μ := volume) o.measurableSet
  have i : IntegrableOn (fun _ : ℂ => max M 0 / (r/2)^2) U :=
    integrableOn_const (measure_mono (subset_closure (s := U)) |>.trans_lt
      b.isCompact_closure.measure_lt_top).ne
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x w => g w / (w-x)) (F' := D) (ball_mem_nhds z (half_pos p))
    (Eventually.of_forall fun _ => (m.div (by measurability)).aestronglyMeasurable)
    (exercise_4_1_1 o b c a z) (m.div (by measurability)).aestronglyMeasurable bound i diff
  exact (differentiableAt_const _).mul d.2.differentiableAt

private lemma area_sub (o : IsOpen U) (b : Bornology.IsBounded U) (c : ContinuousOn g U)
    (a : ∀ w ∈ U, ‖g w‖ ≤ M) {h : ℂ → ℂ} (d : Continuous h) :
    areaTerm U (g-h) = areaTerm U g - areaTerm U h := by
  obtain ⟨N,u⟩ := b.isCompact_closure.exists_bound_of_continuousOn d.continuousOn
  funext x
  simp only [Pi.sub_apply,areaTerm,sub_div,integral_sub (exercise_4_1_1 o b c a x)
    (exercise_4_1_1 o b d.continuousOn (fun w hw => u w (subset_closure hw)) x),mul_sub]

private lemma far_sub (o : IsOpen U) (b : Bornology.IsBounded U) (c : ContinuousOn g U)
    (a : ∀ w ∈ U, ‖g w‖ ≤ M) {h : ℂ → ℂ} (d : Continuous h) (e : g =ᶠ[𝓝 z] h) :
    DifferentiableAt ℂ (areaTerm U g - areaTerm U h) z := by
  rw [← area_sub o b c a d]
  obtain ⟨N,u⟩ := b.isCompact_closure.exists_bound_of_continuousOn d.continuousOn
  exact far o b (c.sub d.continuousOn) (M := M+N) (fun w hw =>
    (norm_sub_le _ _).trans (add_le_add (a w hw) (u w (subset_closure hw))))
    (by filter_upwards [e] with w hw; simp [hw])

private lemma local_cut (o : IsOpen U) (hz : z ∈ U) {m : ℕ∞}
    (s : ContDiffOn ℝ m f U) :
    ∃ h : ℂ → ℂ, ContDiff ℝ m h ∧ HasCompactSupport h ∧ tsupport h ⊆ U ∧ f =ᶠ[𝓝 z] h := by
  obtain ⟨r,p,t⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hz)
  let a : ContDiffBump z := ⟨r/2,r,half_pos p,half_lt_self p⟩
  let h (w : ℂ) := (a w : ℂ) * f w
  have sub : tsupport h ⊆ U := by
    refine (closure_mono (show support h ⊆ support a from fun w hw => by
      intro e; exact hw (by simp [h,e]))).trans ?_
    change tsupport a ⊆ U
    rw [a.tsupport_eq]
    exact t
  have k : HasCompactSupport h := by
    apply (show IsCompact (tsupport a) from a.hasCompactSupport).of_isClosed_subset
      (isClosed_tsupport _) (closure_mono ?_)
    exact fun w hw e => hw (by simp [h,show a w = 0 from e])
  refine ⟨h,contDiff_iff_contDiffAt.mpr (fun w => ?_),k,sub,?_⟩
  · by_cases e : w ∈ U
    · exact (show ContDiffAt ℝ m (fun z => (a z:ℂ)) w from ofRealCLM.contDiff.contDiffAt.comp w a.contDiff.contDiffAt).mul (s.contDiffAt (o.mem_nhds e))
    exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun u => e (sub u)))
  filter_upwards [closedBall_mem_nhds z a.rIn_pos] with w hw
  simp [h,a.one_of_mem_closedBall hw]

private lemma full_area (s : ∀ w ∉ U, f w = 0) :
    areaTerm U f = potential (ContinuousLinearMap.id ℝ ℂ) f := by
  funext y
  unfold areaTerm potential transform
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun w hw => by rw [s w hw,zero_div]),
    ← integral_add_right_eq_self (fun w => f w / (w-y)) y]
  simp [div_eq_inv_mul,add_comm]

theorem lemma_4_4_6 (o : IsOpen U) (b : Bornology.IsBounded U)
    (v : IsOpen V) (t : closure U ⊆ V) (d : ContDiffOn ℝ ∞ g V) :
    ContDiffOn ℝ ∞ (areaTerm U g) U ∧ EqOn (Dbar (areaTerm U g)) g U := by
  obtain ⟨M,a⟩ := b.isCompact_closure.exists_bound_of_continuousOn (d.continuousOn.mono t)
  have s := d.mono (subset_closure.trans t)
  have localRep (z) (hz : z ∈ U) :
      ContDiffAt ℝ ∞ (areaTerm U g) z ∧ Dbar (areaTerm U g) z = g z := by
    obtain ⟨h,e,k,r,l⟩ := local_cut o hz s
    have q := full_area (U := U) (f := h) fun w hw => by
      by_contra ne
      exact hw (r (subset_closure (show w ∈ support h from ne)))
    let L := ContinuousLinearMap.id ℝ ℂ
    have m : ∀ w, ‖L w‖ = ‖w‖ := fun _ => rfl
    have p := p133_l16_smooth m e k
    have eq : Dbar (potential L h) z = g z :=
      (exercise_4_2_2 m (e.of_le (by simp)) k (L 1) (L I) z).trans
        ((p133_l63 m (e.of_le (by simp)) k z).trans l.eq_of_nhds.symm)
    obtain ⟨W,y,w,j⟩ := _root_.mem_nhds_iff.mp l.eventuallyEq_nhds
    have c : DifferentiableOn ℂ (areaTerm U g - potential L h) W := by
      rw [← show areaTerm U h = potential L h from q]
      exact fun x hx => (far_sub o b s.continuousOn (fun w hw => a w (subset_closure hw))
        e.continuous (y hx)).differentiableWithinAt
    have u := (p007_l82 w c).contDiffAt (w.mem_nhds j)
    refine ⟨by simpa using u.add p.contDiffAt,?_⟩
    have zero := bar_zero (c.differentiableAt (w.mem_nhds j))
    have z' := ((c.differentiableAt (w.mem_nhds j)).restrictScalars ℝ).add
      (p.differentiable (by simp) z)
    rw [← eq]
    have dg : DifferentiableAt ℝ (areaTerm U g) z := by simpa using z'
    simp only [Dbar,p007_l61,fderiv_sub dg (p.differentiable (by simp) z),
      ContinuousLinearMap.sub_apply] at zero ⊢
    linear_combination zero
  exact ⟨fun z hz => (localRep z hz).1.contDiffWithinAt,fun z hz => (localRep z hz).2⟩
abbrev BoundedPlaneAreaSolution := @lemma_4_4_6

theorem p141_l24 (o : IsOpen U) (b : Bornology.IsBounded U)
    (v : IsOpen V) (t : closure U ⊆ V) (d : ContDiffOn ℝ ∞ g V) :
    ∃ h, ContDiffOn ℝ ∞ h U ∧ EqOn (Dz h) g U := by
  obtain ⟨a,e⟩ := lemma_4_4_6 o b v t (conjCLE.contDiff.comp_contDiffOn d)
  let f := areaTerm U (fun z => conj (g z))
  refine ⟨fun z => conj (f z),conjCLE.contDiff.comp_contDiffOn a,fun z hz => ?_⟩
  have df : DifferentiableAt ℝ f z := (a.contDiffAt (o.mem_nhds hz)).differentiableAt (by simp)
  have q : fderiv ℝ (fun w => conj (f w)) z =
      conjCLE.toContinuousLinearMap.comp (fderiv ℝ f z) :=
    (conjCLE.toContinuousLinearMap.hasFDerivAt.comp z df.hasFDerivAt).fderiv
  have m : Dbar f z = conj (g z) := e hz
  simpa [Dbar,p007_l61,Dz,p007_l49,q,sub_eq_add_neg,map_ofNat] using congrArg conj m
abbrev ConjugateAreaSolution := @p141_l24

private lemma small_disc (ε : ℝ) (p : 0 < ε) (C : ℝ) :
    ∃ r : ℝ, 0 < r ∧ C * (∫ w : ℂ, (ball (0:ℂ) r).indicator (fun t => ‖t‖⁻¹) w) < ε := by
  let W (r : ℝ) := (ball (0:ℂ) r).indicator fun t => ‖t‖⁻¹
  have t : Tendsto (fun r => ∫ w, W r w) (𝓝[>] 0) (𝓝 0) := by
    have l : Tendsto (fun r => ∫ w, W r w) (𝓝[>] 0) (𝓝 (∫ _ : ℂ, (0:ℝ))) := by
      apply tendsto_integral_filter_of_dominated_convergence (W 1)
      · exact Eventually.of_forall fun r => (inverse_weight r).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0:ℝ)<1)] with r hr
        exact Eventually.of_forall fun w => by
          by_cases m : w ∈ ball 0 r
          · simp [W,indicator_of_mem m,indicator_of_mem (ball_subset_ball hr.2.le m)]
          simp only [W,indicator_of_notMem m,norm_zero]
          exact indicator_nonneg (fun _ _ => by positivity) _
      · exact inverse_weight 1
      exact Eventually.of_forall fun w => by
        by_cases a : w = 0
        · simp [W,a,indicator]
        apply tendsto_const_nhds.congr'
        filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr a)] with r hr
        simp [W,indicator,mem_ball_zero_iff,not_lt.mpr hr.2.le]
    simpa using l
  have l : Tendsto (fun r => C * ∫ w, W r w) (𝓝[>] 0) (𝓝 0) := by
    simpa using t.const_mul C
  exact ((eventually_mem_set.mpr self_mem_nhdsWithin).and (l.eventually (gt_mem_nhds p))).exists

theorem p131_l81 (o : IsOpen U) (b : Bornology.IsBounded U) (c : ContinuousOn g U)
    (a : ∀ w ∈ U, ‖g w‖ ≤ M) : Continuous (areaTerm U g) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [Metric.continuousAt_iff]
  intro ε he
  let C := max M 0
  have pc : 0 ≤ C := le_max_right _ _
  obtain ⟨r,p,t⟩ := small_disc (ε/3) (by positivity) (‖-(π:ℂ)⁻¹‖ * C)
  let χ : ContDiffBump z := ⟨r/4,r/2,by positivity,by linarith⟩
  let h (w : ℂ) := (χ w : ℂ) * g w
  have hc : ContinuousOn h U := (continuous_ofReal.comp χ.continuous).continuousOn.mul c
  have ha (w) (hw : w ∈ U) : ‖h w‖ ≤ C := by
    unfold h; rw [norm_mul,norm_real,Real.norm_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans ((a w hw).trans (le_max_left _ _))
  have d := far o b (c.sub hc) (M := M+C)
    (fun w hw => (norm_sub_le _ _).trans (add_le_add (a w hw) (ha w hw)))
    (z := z) (by
      filter_upwards [closedBall_mem_nhds z χ.rIn_pos] with w hw
      simp [h,χ.one_of_mem_closedBall hw])
  have split (y) : areaTerm U g y = areaTerm U (g-h) y + areaTerm U h y := by
    simp only [areaTerm,Pi.sub_apply,sub_div,integral_sub (exercise_4_1_1 o b c a y)
      (exercise_4_1_1 o b hc ha y)]
    ring
  have small (y : ℂ) (hy : dist y z < r/2) : ‖areaTerm U h y‖ < ε/3 := by
    let W := (ball (0:ℂ) r).indicator fun t => ‖t‖⁻¹
    have u : (∀ᵐ w ∂(volume : Measure ℂ),
        ‖U.indicator (fun w => h w / (w-y)) w‖ ≤ C * W (w-y)) := by
      refine Eventually.of_forall (fun w => ?_)
      have non : 0 ≤ W (w-y) := indicator_nonneg (fun _ _ => by positivity) _
      by_cases e : w ∈ U
      · rw [indicator_of_mem e,norm_div,div_eq_mul_inv]
        by_cases l : dist w z < r/2
        · have v : w-y ∈ ball (0:ℂ) r := mem_ball_zero_iff.mpr (by
            rw [← dist_eq_norm_sub]; linarith [dist_triangle w z y,dist_comm z y])
          unfold W; rw [indicator_of_mem v]
          exact mul_le_mul_of_nonneg_right (ha w e) (by positivity)
        simp only [h,χ.zero_of_le_dist (not_lt.mp l),ofReal_zero,zero_mul,norm_zero]
        exact mul_nonneg pc non
      rw [indicator_of_notMem e,norm_zero]
      exact mul_nonneg pc non
    have l := norm_integral_le_of_norm_le (((inverse_weight r).comp_sub_right y).const_mul C) u
    rw [integral_indicator o.measurableSet,integral_const_mul,integral_sub_right_eq_self] at l
    rw [areaTerm,norm_mul]
    exact (mul_le_mul_of_nonneg_left l (norm_nonneg _)).trans_lt (by rwa [← mul_assoc])
  obtain ⟨δ,l,u⟩ := Metric.continuousAt_iff.mp d.continuousAt (ε/3) (by positivity)
  refine ⟨min δ (r/2),by positivity,fun y hy => ?_⟩
  obtain ⟨k,m⟩ := lt_min_iff.mp hy
  rw [split y,split z,dist_eq_norm_sub,add_sub_add_comm]
  have e := u k
  rw [dist_eq_norm_sub] at e
  apply lt_of_le_of_lt (norm_add_le _ _)
  linarith [norm_sub_le (areaTerm U h y) (areaTerm U h z),small y m,
    small z (by simpa using half_pos p)]
abbrev BoundedDensityContinuousPotential := @p131_l81

theorem exercise_4_1_3_a (o : IsOpen U) (b : Bornology.IsBounded U)
    (v : IsOpen V) (t : closure U ⊆ V) (d : ContDiffOn ℝ 1 f V)
    (h : EqOn (areaTerm U (Dbar f)) 0 (frontier U)) :
    ∃ F, DiffContOnCl ℂ F U ∧ EqOn F f (frontier U) := by
  have der := d.continuousOn_fderiv_of_isOpen v le_rfl
  have c : ContinuousOn (Dbar f) V := ((der.clm_apply continuousOn_const).add
    (continuousOn_const.mul (der.clm_apply continuousOn_const))).div_const _
  obtain ⟨M,a⟩ := b.isCompact_closure.exists_bound_of_continuousOn (c.mono t)
  have sub := subset_closure.trans t
  have q := p131_l81 o b (c.mono sub) (fun w hw => a w (subset_closure hw))
  refine ⟨f - areaTerm U (Dbar f),⟨fun z hz => ?_,
    (d.continuousOn.mono t).sub q.continuousOn⟩,fun z hz => by simp [h hz]⟩
  obtain ⟨l,e,k,r,m⟩ := local_cut (m := 1) o hz (d.mono sub)
  have cont := e.continuous_fderiv one_ne_zero
  have cl : Continuous (Dbar l) := ((cont.clm_apply continuous_const).add
    (continuous_const.mul (cont.clm_apply continuous_const))).div_const _
  have eq : areaTerm U (Dbar l) = l := by
    rw [full_area (f := Dbar l) (fun w hw => by
      simp [Dbar,p007_l61,fderiv_of_notMem_tsupport ℝ
        (show w ∉ tsupport l from fun h => hw (r h))])]
    exact funext fun x => p133_l63 (L := ContinuousLinearMap.id ℝ ℂ) (fun _ => rfl) e k x
  have l' := far_sub o b (c.mono sub) (fun w hw => a w (subset_closure hw)) cl
    (z := z) (by filter_upwards [m.eventuallyEq_nhds] with y hy; simp [Dbar,p007_l61,hy.fderiv_eq])
  rw [eq] at l'
  exact (l'.neg.congr_of_eventuallyEq (by
    filter_upwards [m] with y hy
    simp [hy])).differentiableWithinAt
abbrev VanishingBoundaryPotential := @exercise_4_1_3_a

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
