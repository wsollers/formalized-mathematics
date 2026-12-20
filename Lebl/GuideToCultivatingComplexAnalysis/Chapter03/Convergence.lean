import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Parameters
import Mathlib.Topology.MetricSpace.Cauchy

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Set Metric Filter Bornology Chapter02
open scoped Real
open scoped Topology ComplexConjugate Interval Polynomial
variable {U K : Set ℂ} {f g : ℂ → ℂ} {p z : ℂ} {r : ℝ} {F : ℕ → ℂ → ℂ}

abbrev p082_l79 := transform
abbrev CauchyTransform := p082_l79

theorem corollary_3_4_3 (h : ContinuousOn f (sphere p r)) :
    Holomorphic (transform p r f) (ball p r) := by
  intro w hw
  unfold transform
  simpa [kernel] using! ((kernelDeriv h hw 0).const_mul τ⁻¹).differentiableAt
abbrev HolomorphicCauchyTransform := @corollary_3_4_3

theorem p083_l03 (h : ContinuousOn f (closedBall p r)) (e : EqOn f (transform p r f) (ball p r)) :
    Holomorphic f (ball p r) :=
  fun _ hz => (corollary_3_4_3 (h.mono sphere_subset_closedBall) _ hz).congr_of_eventuallyEq
    ((isOpen_ball.eventually_mem hz).mono fun _ hw => e hw)
abbrev ConverseCauchy := @p083_l03

lemma unitInverse (h : z ∈ sphere (0:ℂ) 1) : conj z = z⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [Complex.conj_mul',show ‖z‖ = 1 by simpa [mem_sphere] using h]; simp

theorem p083_l18 (hz : z ∈ ball (0:ℂ) 1) (n : z ≠ 0) {w : ℂ} (hw : w ∈ sphere (0:ℂ) 1) :
    conj w = w⁻¹ ∧ conj w/(w-z) = z⁻¹*((w-z)⁻¹-(w-0)⁻¹) := by
  have a : w ≠ 0 := by rintro rfl; simp [mem_sphere] at hw
  have b : w-z ≠ 0 := sub_ne_zero.mpr fun e => (mem_ball.mp hz).ne (by rw [← e]; exact mem_sphere.mp hw)
  refine ⟨unitInverse hw,?_⟩
  rw [unitInverse hw]; field_simp; ring
abbrev BoundaryConjugateKernel := @p083_l18

theorem exercise_3_4_1 :
    EqOn (transform 0 1 (fun w => conj w)) 0 (ball 0 1) ∧
    ∀ w ∈ sphere (0:ℂ) 1, Tendsto (transform 0 1 (fun w => conj w))
      (𝓝[ball 0 1] w) (𝓝 0) ∧ conj w ≠ 0 := by
  have h : EqOn (transform 0 1 (fun w => conj w)) 0 (ball 0 1) := by
    intro z hz
    change _ = (0:ℂ)
    unfold transform
    by_cases n : z = 0
    · subst z
      have e : (∮ w in C(0,1), conj w / (w-0)) = ∮ w in C(0,1), w ^ (-2:ℤ) := by
        apply circleIntegral.integral_congr zero_le_one
        intro w hw; dsimp only; rw [unitInverse hw]; simp [div_eq_mul_inv,← inv_pow,sq]; ring_nf; rw [inv_pow]; rfl
      rw [e,example_3_1_4 one_pos]; norm_num
    have k {v : ℂ} (hv : v ∈ ball (0:ℂ) 1) :
        CircleIntegrable (fun w => (w-v)⁻¹) 0 1 :=
      ContinuousOn.circleIntegrable zero_le_one ((continuousOn_id.sub continuousOn_const).inv₀
        fun w hw => sub_ne_zero.mpr fun e => (mem_ball.mp hv).ne (by change w = v at e; rw [← e]; exact mem_sphere.mp hw))
    rw [circleIntegral.integral_congr zero_le_one (fun w hw => (p083_l18 hz n hw).2),
      circleIntegral.integral_const_mul,circleIntegral.integral_sub (k hz) (k (mem_ball_self one_pos)),
      circleIntegral.integral_sub_inv_of_mem_ball hz,
      circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self one_pos),sub_self,mul_zero,mul_zero]
  exact ⟨h,fun w hw => ⟨tendsto_const_nhds.congr'
    (eventually_mem_nhdsWithin.mono fun _ hz => (h hz).symm),norm_ne_zero_iff.mp
    (by rw [norm_conj,show ‖w‖ = 1 by simpa [mem_sphere] using hw]; norm_num)⟩⟩
abbrev TransformOfConjugation := exercise_3_4_1

theorem exercise_3_4_2 (k : ContinuousOn f (closedBall p r))
    (d : DifferentiableOn ℂ f (ball p r)) (e : EqOn g f (sphere p r)) :
    ∃ h, ContinuousOn h (closedBall p r) ∧ EqOn h (transform p r g) (ball p r) ∧
      EqOn h g (sphere p r) := by
  refine ⟨f,k,fun z hz => ?_,e.symm⟩
  rw [exercise_3_2_27 k d hz,transform,transform]
  congr 1
  exact circleIntegral.integral_congr (pos_of_mem_ball hz).le
    fun w hw => by rw [e hw]
abbrev RecoverBoundaryData := @exercise_3_4_2

theorem exercise_3_4_4 {u : ℝ → ℂ} (h : ContinuousOn u (Icc (-1) 1)) :
    let G := fun z : ℂ => ∫ t in (-1:ℝ)..1, u t / (t-z)
    Holomorphic G (ofReal '' Icc (-1) 1)ᶜ ∧ Tendsto G (cobounded ℂ) (𝓝 0) := by
  intro G
  have o := ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).image continuous_ofReal).isClosed.isOpen_compl
  have n {z : ℂ} (hz : z ∈ (ofReal '' Icc (-1) 1)ᶜ) {t} (ht : t ∈ Icc (-1:ℝ) 1) :
      (t:ℂ)-z ≠ 0 := sub_ne_zero.mpr fun e => hz ⟨t,ht,e⟩
  constructor
  · apply lemma_3_4_1 o (by norm_num) (F := fun z t => u t / (t-z))
    · exact (h.comp continuousOn_snd (fun _ hq => hq.2)).div
        ((continuous_ofReal.comp continuous_snd).continuousOn.sub continuousOn_fst)
        (fun _ hq => n hq.1 hq.2)
    exact fun t ht z hz => (differentiableWithinAt_const _).div
      (differentiableWithinAt_const _ |>.sub differentiableWithinAt_id) (n hz ht)
  obtain ⟨M,k⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  apply squeeze_zero_norm' _ (show Tendsto (fun z : ℂ => M/(‖z‖-1)*|1-(-1:ℝ)|)
    (cobounded ℂ) (𝓝 0) by simpa [sub_eq_add_neg] using!
      ((tendsto_const_nhds (x := M)).div_atTop (tendsto_atTop_add_const_right (cobounded ℂ) (-1) tendsto_norm_cobounded_atTop)).mul_const |1-(-1:ℝ)|)
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (1:ℝ))]
    with z hz
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  intro t ht
  rw [norm_div]
  have l : ‖(t:ℂ)‖ ≤ 1 := by simpa [abs_le] using (Ioc_subset_Icc_self ht)
  exact div_le_div₀ (norm_nonneg _ |>.trans (k t (Ioc_subset_Icc_self ht)))
    (k t (Ioc_subset_Icc_self ht)) (sub_pos.mpr hz)
    (by linarith [norm_sub_norm_le z (t:ℂ),norm_sub_rev z (t:ℂ)])
abbrev SlitTransformDecay := @exercise_3_4_4

def definition_3_4_4 (F : ℕ → ℂ → ℂ) (f : ℂ → ℂ) (U : Set ℂ) :=
  ∀ K ⊆ U, IsCompact K → TendstoUniformlyOn F f atTop K
abbrev CompactLimit := definition_3_4_4

theorem p084_l07 (o : IsOpen U) (h : CompactLimit F f U)
    (d : ∀ n, ContinuousOn (F n) U) : ContinuousOn f U :=
  ((tendstoLocallyUniformlyOn_iff_forall_isCompact o).mpr h).continuousOn
    (Eventually.of_forall d).frequently
abbrev ContinuousCompactLimit := @p084_l07

theorem theorem_3_4_5 (o : IsOpen U) (h : CompactLimit F f U)
    (d : ∀ n, DifferentiableOn ℂ (F n) U) : DifferentiableOn ℂ f U ∧
    ∀ k, CompactLimit (fun n => iteratedDeriv k (F n)) (iteratedDeriv k f) U := by
  have j := (tendstoLocallyUniformlyOn_iff_forall_isCompact o).mpr h
  refine ⟨j.differentiableOn (Eventually.of_forall d) o,fun k => ?_⟩
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have t := ((tendstoLocallyUniformlyOn_iff_forall_isCompact o).mpr ih).deriv
      (Eventually.of_forall fun n => (p027_l15 o).mp (theorem_3_3_3 o
        ((p027_l15 o).mpr (d n)) k)) o
    simpa only [iteratedDeriv_succ,Function.comp_def] using!
      (tendstoLocallyUniformlyOn_iff_forall_isCompact o).mp t
abbrev WeierstrassAllOrders := @theorem_3_4_5

theorem p084_l29 (hz : z ∈ ball p r) (h : TendstoUniformlyOn F f atTop (sphere p r)) :
    TendstoUniformlyOn (fun n w => F n w/(w-z)) (fun w => f w/(w-z)) atTop
      (sphere p r) := by
  have pos := sub_pos.mpr (mem_ball.mp hz)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε*(r-dist z p)) (mul_pos he pos)]
    with n hn
  intro w hw
  have v : r-dist z p ≤ ‖w-z‖ := by
    rw [← dist_eq_norm]
    linarith [dist_triangle w z p,mem_sphere.mp hw]
  rw [dist_eq_norm,← sub_div,norm_div,div_lt_iff₀ (pos.trans_le v),← dist_eq_norm]
  exact (hn w hw).trans_le (mul_le_mul_of_nonneg_left v he.le)
abbrev UniformKernelConvergence := @p084_l29

theorem p084_l60 (o : IsOpen U) (k : IsCompact K) (s : K ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ IsCompact (⋃ z ∈ K, closedBall z r) ∧
      K ⊆ (⋃ z ∈ K, closedBall z r) ∧ (⋃ z ∈ K, closedBall z r) ⊆ U := by
  obtain ⟨r,h,m⟩ := k.exists_cthickening_subset_open o s
  refine ⟨r,h,?_⟩
  rw [← k.cthickening_eq_biUnion_closedBall h.le]
  exact ⟨k.cthickening,self_subset_cthickening _,m⟩
abbrev CompactDiscEnlargement := @p084_l60

theorem exercise_3_4_5 (o : IsOpen U) (k : IsCompact K) (hr : 0 < r)
    (s : (⋃ z ∈ K, closedBall z r) ⊆ U) (d : DifferentiableOn ℂ f U) (n : ℕ) :
    SupNorm (iteratedDeriv n f) K ≤ n.factorial/r^n * SupNorm f (⋃ z ∈ K, closedBall z r) := by
  rcases K.eq_empty_or_nonempty with e|e
  · simp [e,SupNorm,p079_l09]
  have u {z} (h : z ∈ K) : closedBall z r ⊆ ⋃ z ∈ K, closedBall z r :=
    fun _ hw => mem_iUnion₂.mpr ⟨z,h,hw⟩
  have j : K ⊆ ⋃ z ∈ K, closedBall z r := fun z hz => u hz (mem_closedBall_self hr.le)
  have C : IsCompact (⋃ z ∈ K, closedBall z r) := by
    rw [← k.cthickening_eq_biUnion_closedBall hr.le]; exact k.cthickening
  obtain ⟨z,hz,v,_⟩ := maxValue k e (((p027_l15 o).mp
    (theorem_3_3_3 o ((p027_l15 o).mpr d) n)).continuousOn.mono (j.trans s))
  obtain ⟨w,_,l,B⟩ := maxValue C (e.mono j) (d.continuousOn.mono s)
  rw [v,l,div_mul_eq_mul_div]
  have a := d.mono ((u hz).trans s)
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    ⟨a.mono ball_subset_closedBall,a.continuousOn.mono closure_ball_subset_closedBall⟩
    (fun t ht => B _ (u hz (sphere_subset_closedBall ht)))
abbrev CompactCauchyBound := @exercise_3_4_5

theorem p085_l46 (b : IsBounded U) (d : ∀ n, DiffContOnCl ℂ (F n) U)
    (h : TendstoUniformlyOn F g atTop (frontier U)) : UniformCauchySeqOn F atTop (closure U) := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε he
  obtain ⟨N,t⟩ := Metric.uniformCauchySeqOn_iff.mp h.uniformCauchySeqOn (ε/2) (by positivity)
  refine ⟨N,fun i hi j hj z hz => ?_⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (Complex.norm_le_of_forall_mem_frontier_norm_le b
    ((d i).sub (d j)) (fun w hw => by simpa [dist_eq_norm] using (t i hi j hj w hw).le) hz)
    (half_lt_self he)
abbrev BoundaryCauchyControl := @p085_l46

theorem exercise_3_4_6 (o : IsOpen U) (b : IsBounded U) (d : ∀ n, DiffContOnCl ℂ (F n) U)
    (h : TendstoUniformlyOn F g atTop (frontier U)) :
    ∃ f, TendstoUniformlyOn F f atTop (closure U) ∧ ContinuousOn f (closure U) ∧
      DifferentiableOn ℂ f U := by
  have k := p085_l46 b d h
  have a : ∀ z, ∃ w, z ∈ closure U → Tendsto (fun n => F n z) atTop (𝓝 w) := by
    intro z
    by_cases hz : z ∈ closure U
    · obtain ⟨w,hw⟩ := cauchySeq_tendsto_of_complete (k.cauchySeq hz)
      exact ⟨w,fun _ => hw⟩
    exact ⟨0,fun v => (hz v).elim⟩
  choose f t using a
  have v := k.tendstoUniformlyOn_of_tendsto t
  exact ⟨f,v,v.continuousOn (Eventually.of_forall fun n => (d n).continuousOn).frequently,
    (theorem_3_4_5 o (fun _ s _ => v.mono (s.trans subset_closure))
      (fun n => (d n).differentiableOn)).1⟩
abbrev BoundaryUniformLimit := @exercise_3_4_6

theorem exercise_3_4_8 : ContinuousOn (fun z : ℂ => conj z) (sphere 0 1) ∧
    ¬∃ P : ℕ → ℂ[X], TendstoUniformlyOn (fun n z => (P n).eval z) (fun z => conj z)
      atTop (sphere 0 1) := by
  refine ⟨continuous_conj.continuousOn,?_⟩
  rintro ⟨P,h⟩
  rw [← frontier_ball (0:ℂ) one_ne_zero] at h
  obtain ⟨f,j,k,d⟩ := exercise_3_4_6 isOpen_ball isBounded_ball
    (fun n => ⟨(P n).differentiableOn,(P n).continuous.continuousOn⟩) h
  have v : EqOn (fun z => z*f z) (fun _ => 1) (frontier (ball 0 1)) := by
    intro z hz
    have e := tendsto_nhds_unique (j.tendsto_at (frontier_subset_closure hz)) (h.tendsto_at hz)
    rw [frontier_ball _ one_ne_zero] at hz
    dsimp only
    rw [e,Complex.mul_conj',show ‖z‖ = 1 by simpa [mem_sphere] using hz]; simp
  have e := Complex.eqOn_of_eqOn_frontier isBounded_ball
    ⟨differentiableOn_id.mul d,continuousOn_id.mul k⟩
    ⟨differentiableOn_const (c := (1:ℂ)),continuousOn_const⟩ v (mem_ball_self one_pos)
  simp at e
abbrev NonapproximableCircleData := exercise_3_4_8

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03
