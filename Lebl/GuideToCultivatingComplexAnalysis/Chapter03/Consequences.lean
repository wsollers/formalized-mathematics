import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Convergence
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.ContinuousMap.Weierstrass

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Metric Set Filter Chapter02 Bornology
open scoped Topology ENNReal Polynomial
variable {U V : Set ℂ} {f g F : ℂ → ℂ} {p : ℂ} {a b r M : ℝ}

def p052_l31 (γ : ℝ → ℂ) (a b : ℝ) := γ '' Icc a b
abbrev PathImage := p052_l31

theorem p060_l29 (o : IsOpen U) (k : ContinuousOn f U) {γ : ℝ → ℂ}
    (h : PathIn γ a b U) :
    ∃ V : Set ℂ, IsOpen V ∧ γ '' Icc a b ⊆ V ∧ V ⊆ U ∧ UniformContinuousOn f V := by
  have c := isCompact_Icc.image_of_continuousOn (p052_l28 h.1)
  obtain ⟨δ,d,s⟩ := c.exists_cthickening_subset_open o h.2.image_subset
  exact ⟨thickening δ _,isOpen_thickening,self_subset_thickening d _,
    thickening_subset_cthickening _ _ |>.trans s,
    (c.cthickening.uniformContinuousOn_of_continuous (k.mono s)).mono
      (thickening_subset_cthickening _ _)⟩
abbrev UniformTube := @p060_l29

theorem p062_l06 (k : ContinuousOn f U) (d : Primitive F f U)
    {α γ : ℝ → ℂ} {c e : ℝ} (h : PathIn γ a b U) (j : PathIn α c e U)
    (l : γ a = α c) (u : γ b = α e) :
    Line γ a b f = Line α c e f := by
  rw [theorem_3_2_3 h.1 h.2 k d,theorem_3_2_3 j.1 j.2 k d,l,u]
abbrev ExactPathIndependence := @p062_l06

theorem p065_l103 {φ : ℝ → ℝ} (l : a < b) (h : ContinuousOn φ (Icc a b)) :
    ∃ x ∈ Icc a b, φ x = (∫ t in a..b, φ t) / (b-a) := by
  have j : IntervalIntegrable φ MeasureTheory.volume a b := h.intervalIntegrable_of_Icc l.le
  obtain ⟨x,hx,m⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr l.le) h
  obtain ⟨y,hy,M⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr l.le) h
  apply isPreconnected_Icc.intermediate_value hx hy h
  constructor
  · rw [le_div_iff₀ (sub_pos.mpr l),mul_comm]
    simpa [intervalIntegral.integral_const,smul_eq_mul] using
      intervalIntegral.integral_mono_on l.le (intervalIntegrable_const (c := φ x)) j
        (fun t ht => m ht)
  rw [div_le_iff₀ (sub_pos.mpr l),mul_comm]
  simpa [intervalIntegral.integral_const,smul_eq_mul] using
    intervalIntegral.integral_mono_on l.le j (intervalIntegrable_const (c := φ y))
      (fun t ht => M ht)
abbrev RealIntegralMean := @p065_l103

theorem p070_l22 (o : IsOpen U) (d : Holomorphic f U) (hp : p ∈ U) :
    Tendsto (fun s => transform p s f p) (𝓝[>] 0) (𝓝 (f p)) := by
  obtain ⟨r,h,m⟩ := Metric.isOpen_iff.mp o p hp
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT h] with s hs
  exact theorem_3_2_15 (((p027_l15 o).mp d).mono ((closedBall_subset_ball hs.2).trans m))
    (mem_ball_self hs.1)
abbrev ShrinkingCauchyCircle := @p070_l22

theorem p072_l03 {z : ℂ} (hz : z ∈ ball p r) (k : ContinuousOn f (sphere p r)) :
    let g := fun (n : ℕ) (w : ℂ) => f w / (w-p) * ((z-p)/(w-p))^n
    TendstoUniformlyOn (fun N w => ∑ n ∈ Finset.range N, ‖g n w‖)
      (fun w => ∑' n, ‖g n w‖) atTop (sphere p r) ∧
    TendstoUniformlyOn (fun N w => ∑ n ∈ Finset.range N, g n w)
      (fun w => ∑' n, g n w) atTop (sphere p r) := by
  intro g
  have h := pos_of_mem_ball hz
  obtain ⟨B,b⟩ := (isCompact_sphere p r).exists_bound_of_continuousOn k
  have q : ‖z-p‖/r < 1 := (div_lt_one h).mpr (by rwa [← dist_eq_norm])
  have s := (summable_geometric_of_lt_one (div_nonneg (norm_nonneg _) h.le) q).mul_left (B/r)
  have j (n : ℕ) (w : ℂ) (hw : w ∈ sphere p r) :
      ‖g n w‖ ≤ B/r * (‖z-p‖/r)^n := by
    unfold g
    rw [norm_mul,norm_pow,norm_div,norm_div,
      ← dist_eq_norm w p,mem_sphere.mp hw]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (b w hw) h.le) (by positivity)
  exact ⟨tendstoUniformlyOn_tsum_nat s fun n w hw => by simpa using j n w hw,
    tendstoUniformlyOn_tsum_nat s j⟩
abbrev UniformKernelMajorant := @p072_l03

theorem p072_l92_counterexample (p : ℂ) (B : ℝ) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ B < ‖deriv f p‖ := by
  refine ⟨fun z => ((|B|+1:ℝ):ℂ) * z,by fun_prop,?_⟩
  rw [((hasDerivAt_id' p).const_mul _).deriv,mul_one,norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  linarith [le_abs_self B]
abbrev DomainAloneCannotBoundSlope := p072_l92_counterexample

theorem p072_l92_corrected {R : ℝ} (d : DifferentiableOn ℂ f (ball p R))
    (hr : 0 < r) (h : r < R) :
    Tendsto (fun n : ℕ => ‖iteratedDeriv n f p‖ / n.factorial * r^n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, ‖iteratedDeriv n f p‖ < (n.factorial : ℝ) / r^n := by
  have hz : p + (r:ℂ) ∈ ball p R := by
    simpa [mem_ball,dist_eq_norm,abs_of_pos hr] using h
  have t : Tendsto (fun n : ℕ => ‖iteratedDeriv n f p‖ / n.factorial * r^n) atTop (𝓝 0) := by
    simpa [taylor,norm_mul,norm_div,norm_pow,abs_of_pos hr] using
      ((theorem_3_3_1 d).1 _ hz).summable.tendsto_atTop_zero.norm
  refine ⟨t,?_⟩
  filter_upwards [t.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [div_mul_eq_mul_div,div_lt_one (by positivity : 0 < (n.factorial : ℝ))] at hn
  exact (lt_div_iff₀ (pow_pos hr n)).mpr hn
abbrev EventualDerivativeGrowth := @p072_l92_corrected

theorem p073_l08 (o : IsOpen U) (q : IsOpen V) (d : Chapter02.Analytic f U)
    (e : Chapter02.Analytic g V) (m : MapsTo f U V) : Chapter02.Analytic (g ∘ f) U :=
  (corollary_3_3_2 o).mp fun z hz =>
    ((corollary_3_3_2 q).mpr e _ (m hz)).comp z ((corollary_3_3_2 o).mpr d z hz)
abbrev ComposeExpansions := @p073_l08

theorem p073_l11 (o : IsOpen U) (d : Chapter02.Analytic f U) (e : Chapter02.Analytic g U) :
    Chapter02.Analytic (fun z => f z * g z) U :=
  (corollary_3_3_2 o).mp fun z hz =>
    ((corollary_3_3_2 o).mpr d z hz).mul ((corollary_3_3_2 o).mpr e z hz)
abbrev MultiplyExpansions := @p073_l11

theorem p073_l12 {R : ℝ≥0∞} {a : ℕ → ℂ} (h : Expands f a p R) :
    Chapter02.Analytic f (Disk p R) :=
  (corollary_3_3_2 (diskOpen _ _)).mp (proposition_2_4_2 h).1
abbrev RecenterInsideDisc := @p073_l12

theorem p077_l103 (z : ℂ) : 0 ≤ ‖z‖ - z.re ∧
    (‖z‖ = z.re ↔ z.im = 0 ∧ 0 ≤ z.re) := by
  refine ⟨sub_nonneg.mpr (re_le_norm _),?_⟩
  constructor
  · intro e
    have a : 0 ≤ z.re := e ▸ norm_nonneg z
    exact ⟨abs_re_eq_norm.mp ((abs_of_nonneg a).trans e.symm),a⟩
  rintro ⟨h,j⟩
  exact (abs_re_eq_norm.mpr h).symm.trans (abs_of_nonneg j)
abbrev NonnegativeRealCriterion := p077_l103

theorem p079_l68 (p : ℂ) (hr : 0 < r) (hM : 0 ≤ M) (n : ℕ) :
    let g := fun z : ℂ => ((M / r^n : ℝ) : ℂ) * (z-p)^n
    Differentiable ℂ g ∧ SupNorm g (sphere p r) = M ∧ ‖taylor g p n‖ = M/r^n := by
  intro g
  have d : Differentiable ℂ g := by unfold g; fun_prop
  obtain ⟨w,hw,e,_⟩ := maxValue (isCompact_sphere p r)
    ⟨p+r,by simp [mem_sphere,dist_eq_norm,abs_of_pos hr]⟩ d.continuous.continuousOn
  rw [mem_sphere,dist_eq_norm] at hw
  have h : 0 ≤ M/r^n := by positivity
  refine ⟨d,e.trans ?_,?_⟩
  · simp [g,norm_mul,norm_pow,hw,abs_of_nonneg h,abs_of_nonneg hM,abs_of_pos hr,hr.ne']
  have q : iteratedDeriv n (fun z : ℂ => (z-p)^n) p = n.factorial := by
    rw [iteratedDeriv_comp_sub_const n (fun z : ℂ => z^n) p]
    simp [iteratedDeriv_fun_pow_zero,Nat.descFactorial_self]
  simp [taylor,g,iteratedDeriv_const_mul_field,q,abs_of_nonneg h, abs_of_nonneg hM, abs_of_pos hr,
    Nat.factorial_ne_zero, mul_div_cancel_right₀ _ (show (n.factorial : ℝ) ≠ 0 by positivity)]
abbrev OptimalCauchyConstant := @p079_l68

theorem p084_l14 :
    let u := fun (n : ℕ) (x : ℝ) => |x| ^ (1 + 1/((n:ℝ)+1))
    (∀ n, ContDiff ℝ 1 (u n)) ∧
    (∀ K : Set ℝ, IsCompact K → TendstoUniformlyOn u abs atTop K) ∧
    ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  intro u
  refine ⟨fun n => ?_,fun K k => ?_,not_differentiableAt_abs_zero⟩
  · simpa [Real.norm_eq_abs,u] using contDiff_norm_rpow (E := ℝ)
      (show (1:ℝ) < 1 + 1 / ((n:ℝ)+1) by simp; positivity)
  let H := fun p : ℝ × ℝ => |p.1| ^ (1+p.2)
  have C : ContinuousOn H (K ×ˢ Icc 0 1) :=
    continuous_fst.abs.continuousOn.rpow (continuous_const.add continuous_snd).continuousOn
      (fun p hp => .inr (by linarith [hp.2.1]))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  obtain ⟨δ,hδ,j⟩ := Metric.uniformContinuousOn_iff.mp
    ((k.prod isCompact_Icc).uniformContinuousOn_of_continuous C) ε he
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hδ)]
    with n hn x hx
  have v : 0 < 1/((n:ℝ)+1) := by positivity
  have w : 1/((n:ℝ)+1) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; simp
  simpa [H,u] using j (x,0) ⟨hx,le_rfl,zero_le_one⟩ (x,1/((n:ℝ)+1)) ⟨hx,v.le,w⟩
    (by simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos (show 0 < (n:ℝ)+1 by positivity),hδ] using hn)
abbrev CompactLimitLosesDifferentiability := p084_l14

theorem p086_l03 (a b : ℝ) (h : ℝ → ℝ) (k : ContinuousOn h (Icc a b)) (ε : ℝ)
    (e : 0 < ε) : ∃ P : ℝ[X], ∀ x ∈ Icc a b, |P.eval x - h x| < ε :=
  exists_polynomial_near_of_continuousOn a b h k ε e
abbrev RealPolynomialApproximation := p086_l03

theorem p086_l33 (p : ℂ) (hr : 0 < r) :
    (fun z => (z-p)/(r:ℂ)) '' ball p r = ball 0 1 := by
  ext w
  rw [mem_ball_zero_iff]
  constructor
  · rintro ⟨z,hz,rfl⟩
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos hr,div_lt_one hr,← dist_eq_norm]
    exact hz
  intro h
  have : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  refine ⟨p + (r:ℂ)*w,?_,by field_simp; ring⟩
  rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_real,Real.norm_eq_abs,
    abs_of_pos hr]
  exact mul_lt_of_lt_one_right hr h
abbrev NormalizeDisc := @p086_l33

theorem p086_l34 (h : IsBounded (f '' U)) :
    ∃ R : ℝ, 0 < R ∧ MapsTo (fun z => f z / (R:ℂ)) U (ball 0 1) := by
  obtain ⟨B,k⟩ := isBounded_iff_forall_norm_le.mp h
  have p : 0 < |B| + 1 := by positivity
  refine ⟨_,p,fun z hz => ?_⟩
  rw [mem_ball_zero_iff,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos p,div_lt_one p]
  exact (k _ (mem_image_of_mem _ hz)).trans_lt (by linarith [le_abs_self B])
abbrev ScaleBoundedImage := @p086_l34

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03
