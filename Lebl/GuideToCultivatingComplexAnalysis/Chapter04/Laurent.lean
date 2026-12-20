import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Tails

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Metric Filter Chapter02 Chapter03
open scoped Topology
variable {p z : ℂ} {r s : ℝ} {R : WithTop ℝ} {f g : ℂ → ℂ} {c : ℤ → ℂ}

lemma integrateSeries {F : ℕ → ℂ → ℂ} (hs : 0 < s)
    (a : ∀ n, ContinuousOn (F n) (sphere p s))
    (t : TendstoUniformlyOn (sectionSum F) f atTop (sphere p s)) :
    OrderedSum (fun n => ∮ w in C(p,s), F n w) (∮ w in C(p,s), f w) := by
  have e (N : ℕ) : ContinuousOn (sectionSum F N) (sphere p s) :=
    continuousOn_finsetSum _ fun i _ => a i
  have h := t.tendsto_circleIntegral_of_continuousOn hs.le (Eventually.of_forall e)
  exact h.congr' (Eventually.of_forall fun N =>
    circleIntegral.integral_fun_sum (fun i _ => (a i).circleIntegrable hs.le))

theorem p105_l61 (hs : 0 < s) (k : ContinuousOn f (sphere p s)) (l : ‖z-p‖ < s) :
    OrderedSum (fun n => posPart (moment f p s) p n z) (transform p s f z) := by
  have e := (hasSum_two_pi_I_cauchyPowerSeries_integral
    (k.circleIntegrable hs.le) l).mul_left τ⁻¹
  have j : (fun n => posPart (moment f p s) p n z) =
      fun n : ℕ => τ⁻¹ * ∮ w in C(p,s), ((z-p)/(w-p))^n • (w-p)⁻¹ • f w := by
    funext n
    unfold posPart moment
    rw [mul_assoc,mul_comm _ ((z-p)^n),
      ← circleIntegral.integral_const_mul]
    congr 1
    apply circleIntegral.integral_congr hs.le
    intro w hw
    simp only [smul_eq_mul,div_pow,div_eq_mul_inv,zpow_add₀ (away hs hw),zpow_natCast,
      zpow_one,mul_inv_rev,mul_pow]
    ring
  rw [j]
  simpa only [OrderedSum,p041_l11,transform,smul_eq_mul,show p+(z-p) = z by ring,
    div_eq_inv_mul] using e.tendsto_sum_nat
abbrev OuterExpansion := @p105_l61

theorem p106_l03 (hs : 0 < s) (k : ContinuousOn f (sphere p s)) (l : s < ‖z-p‖) :
    OrderedSum (fun n => negPart (moment f p s) p n z) (-transform p s f z) := by
  have a := hs.trans l
  have d := norm_pos_iff.mp a
  let F := fun (n : ℕ) (w : ℂ) => (f w / (z-p)) * ((w-p)/(z-p))^n
  have C (n) : ContinuousOn (F n) (sphere p s) :=
    (k.div_const _).mul (((continuousOn_id.sub continuousOn_const).div_const _).pow n)
  obtain ⟨M,hM⟩ := (isCompact_sphere p s).exists_bound_of_continuousOn
    (k.div_const (z-p))
  have b : s/‖z-p‖ < 1 := (div_lt_one a).mpr (by simpa)
  have u : Dominated F (sphere p s) := by
    refine ⟨_,(summable_geometric_of_lt_one (by positivity) b).mul_left M,?_⟩
    intro n w hw
    rw [mem_sphere,dist_eq_norm] at hw
    unfold F
    rw [norm_mul,norm_pow,norm_div (w-p),hw]
    exact mul_le_mul_of_nonneg_right (hM w (by rwa [mem_sphere,dist_eq_norm])) (by positivity)
  have h : EqOn (series F) (fun w => f w / (z-w)) (sphere p s) := by
    intro w hw
    rw [mem_sphere,dist_eq_norm] at hw
    have e : ‖(w-p)/(z-p)‖ < 1 := by rwa [norm_div,hw]
    refine ((hasSum_geometric_of_norm_lt_one e).mul_left (f w / (z-p))).tsum_eq.trans ?_
    have t : z-w ≠ 0 := sub_ne_zero.mpr (by rintro rfl; linarith)
    have q : 1-(w-p)/(z-p) = (z-w)/(z-p) := by field_simp; ring
    rw [q,inv_div]; field_simp
  have H := (integrateSeries hs C (u.uniform.congr_right h))
  have E (n : ℕ) : negPart (moment f p s) p n z = τ⁻¹ * ∮ w in C(p,s), F n w := by
    unfold negPart moment
    rw [sub_add_cancel,mul_assoc,mul_comm _ ((z-p)⁻¹^(n+1)),← circleIntegral.integral_const_mul]
    congr 1
    apply circleIntegral.integral_congr hs.le
    intro w hw
    simp only [F,zpow_neg,zpow_natCast,div_pow,div_eq_mul_inv,inv_inv,inv_pow,pow_succ,mul_pow,
      mul_inv_rev]
    ring
  have E' : (∮ w in C(p,s), f w / (z-w)) = -(∮ w in C(p,s), f w / (w-z)) := by
    rw [← neg_one_mul,← circleIntegral.integral_const_mul]
    exact circleIntegral.integral_congr hs.le fun w _ => by rw [← neg_sub w z,div_neg,neg_one_mul]
  unfold OrderedSum p041_l11 at H ⊢
  simp_rw [E,← Finset.mul_sum]
  simpa [E',transform] using H.const_mul τ⁻¹
abbrev InnerExpansion := @p106_l03

lemma momentExpansion (hr : 0 ≤ r) (h : Fits r R s) (d : Holomorphic f (Ann p r R))
    (hz : z ∈ Ann p r R) : Bilateral (moment f p s) p z (f z) := by
  obtain ⟨t,l,j⟩ := exists_between hz.1
  obtain ⟨u,m,k⟩ := nextRadius hz.2
  have T : Fits r R t := ⟨l,(WithTop.coe_lt_coe.mpr j).trans hz.2⟩
  have V : Fits r R u := ⟨hz.1.trans m,k⟩
  have c := ((p027_l15 (openAnn p r R)).mp d).continuousOn
  refine ⟨transform p u f z,-transform p t f z,?_,?_,?_⟩
  · rw [p106_l75 hr h V d]; exact p105_l61 (hr.trans_lt V.1) (c.mono (V.sub p)) m
  · rw [p106_l75 hr h T d]; exact p106_l03 (hr.trans_lt T.1) (c.mono (T.sub p)) j
  · rw [← sub_eq_add_neg]; exact p105_l30 hr T V d j m

theorem p107_l34 (hs : 0 < s) (p : ℂ) (m n : ℤ) :
    moment (fun w => (w-p)^n) p s m = if n = m then 1 else 0 := by
  unfold moment
  rw [circleIntegral.integral_congr (g := fun w => (w-p)^(n-(m+1))) hs.le
    (fun w hw => (zpow_sub₀ (away hs hw) _ _).symm)]
  split_ifs with e
  · rw [show n-(m+1) = -1 by omega]
    simp_rw [zpow_neg_one,circleIntegral.integral_sub_center_inv p hs.ne']
    exact inv_mul_cancel₀ tau_ne
  · rw [circleIntegral.integral_sub_zpow_of_ne (by omega),mul_zero]
abbrev CircleModeOrthogonality := @p107_l34

lemma momentLimit {F : ℕ → ℂ → ℂ} (hs : 0 < s)
    (c : ∀ n, ContinuousOn (F n) (sphere p s))
    (h : TendstoUniformlyOn F f atTop (sphere p s)) (m : ℤ) :
    Tendsto (fun n => moment (F n) p s m) atTop (𝓝 (moment f p s m)) := by
  let g := fun w : ℂ => (w-p)^(m+1)
  have k : ContinuousOn g (sphere p s) :=
    (continuousOn_id.sub continuousOn_const).zpow₀ _ (fun _ hw => Or.inl (away hs hw))
  have t : TendstoUniformlyOn (fun n w => F n w / g w) (fun w => f w / g w) atTop
      (sphere p s) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε e
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε*s^(m+1)) (by positivity)] with n hn
    intro w hw
    have u : ‖g w‖ = s^(m+1) := by unfold g; rw [norm_zpow,← dist_eq_norm,mem_sphere.mp hw]
    rw [dist_eq_norm,← sub_div,norm_div,u,div_lt_iff₀ (by positivity),← dist_eq_norm]
    exact hn w hw
  exact (t.tendsto_circleIntegral_of_continuousOn hs.le (Eventually.of_forall fun n =>
    (c n).div k (fun w hw => zpow_ne_zero _ (away hs hw)))).const_mul τ⁻¹

lemma modeSum (hs : 0 < s) (p : ℂ) (u : ℕ → ℤ) (c : ℤ → ℂ) (N : ℕ) (m : ℤ) :
    moment (fun w => ∑ i ∈ Finset.range N, c (u i) * (w-p)^(u i)) p s m =
      ∑ i ∈ Finset.range N, if u i = m then c m else 0 := by
  have C (i) : ContinuousOn (fun w => c (u i) * (w-p)^(u i) / (w-p)^(m+1)) (sphere p s) := by
    refine (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).zpow₀ _
      fun _ hw => Or.inl (away hs hw))).div ((continuousOn_id.sub continuousOn_const).zpow₀ _
        fun _ hw => Or.inl (away hs hw)) (fun _ hw => zpow_ne_zero _ (away hs hw))
  unfold moment
  simp_rw [Finset.sum_div]
  rw [circleIntegral.integral_fun_sum (fun i _ => (C i).circleIntegrable hs.le),Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [mul_div_assoc,circleIntegral.integral_const_mul]
  rw [mul_left_comm]
  change c (u i) * moment (fun w => (w-p)^(u i)) p s m = _
  rw [p107_l34 hs]
  split_ifs with e
  · rw [e,mul_one]
  · rw [mul_zero]

theorem p107_l04 (hs : 0 < s) (h : ∀ w ∈ sphere p s, Bilateral c p w (f w))
    (b : Dominated (posPart c p) (sphere p s) ∧ Dominated (negPart c p) (sphere p s)) :
    c = moment f p s := by
  let u := fun n : ℕ => (n:ℤ)
  let v := fun n : ℕ => -(n:ℤ)-1
  let P := fun (j : ℕ → ℤ) (N : ℕ) (w : ℂ) =>
    ∑ i ∈ Finset.range N, c (j i) * (w-p)^(j i)
  have C (j : ℕ → ℤ) (N) : ContinuousOn (P j N) (sphere p s) :=
    continuousOn_finsetSum _ fun i _ => continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).zpow₀ _ fun w hw => Or.inl (away hs hw))
  have L : TendstoUniformlyOn (fun n w => P u n w + P v n w) f atTop (sphere p s) := by
    refine ((b.1.uniform.add b.2.uniform).congr_right (g := f) ?_).congr ?_
    · intro w hw
      obtain ⟨a,d,e,k,l⟩ := h w hw
      exact (congrArg₂ (· + ·) (tendsto_nhds_unique (b.1.uniform.tendsto_at hw) e)
        (tendsto_nhds_unique (b.2.uniform.tendsto_at hw) k)).trans l.symm
    · exact Eventually.of_forall fun n w _ => by
        simp only [Pi.add_apply,P,u,v,sectionSum,(p104_l49 c p w _).1,(p104_l49 c p w _).2]
  funext m
  have e := momentLimit hs (fun n => (C u n).add (C v n)) L m
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) e
  filter_upwards [eventually_gt_atTop m.natAbs] with N hN
  have D (j : ℕ → ℤ) := ((C j N).div
    ((continuousOn_id.sub continuousOn_const).zpow₀ (m := m+1) fun w hw => Or.inl (away hs hw))
    (fun w hw => zpow_ne_zero _ (away hs hw))).circleIntegrable hs.le
  have E : moment (fun w => P u N w + P v N w) p s m =
      moment (P u N) p s m + moment (P v N) p s m := by
    unfold moment; simp_rw [add_div]; rw [← mul_add]; exact congrArg (τ⁻¹ * ·) (circleIntegral.integral_add (D u) (D v))
  change c m = moment (fun w => P u N w + P v N w) p s m
  rw [E]; unfold P; rw [modeSum hs,modeSum hs]
  by_cases j : 0 ≤ m
  · have a (i) : u i = m ↔ i = m.toNat := by unfold u; omega
    have d (i) : v i ≠ m := by unfold v; omega
    simp [a,d,show m.toNat < N by omega]
  · have a (i) : u i ≠ m := by unfold u; omega
    have d (i) : v i = m ↔ i = (-m-1).toNat := by unfold v; omega
    simp [a,d,show (-m).toNat - 1 < N by omega]
abbrev RecoverLaurentCoefficients := @p107_l04

def Laurent (c : ℤ → ℂ) (p : ℂ) (f : ℂ → ℂ) (U : Set ℂ) :=
  Normal c p U ∧ ∀ w ∈ U, Bilateral c p w (f w)

theorem theorem_4_4_2 (hr : 0 ≤ r) (l : (↑r : WithTop ℝ) < R)
    (d : Holomorphic f (Ann p r R)) :
    (∃! c, Laurent c p f (Ann p r R)) ∧
    ∀ c, Laurent c p f (Ann p r R) → ∀ s, Fits r R s → c = moment f p s := by
  have j (c) (k : Laurent c p f (Ann p r R)) (s) (h : Fits r R s) : c = moment f p s :=
    p107_l04 (hr.trans_lt h.1) (fun w hw => k.2 w (h.sub p hw))
      (k.1 _ (h.sub p) (isCompact_sphere p s))
  obtain ⟨s,h⟩ := nextRadius l
  have k := fun z hz => momentExpansion hr h d (z := z) hz
  exact ⟨⟨_,⟨normalOfPointwise hr k,k⟩,fun c e => j c e s h⟩,j⟩
abbrev LaurentExpansion := @theorem_4_4_2

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
