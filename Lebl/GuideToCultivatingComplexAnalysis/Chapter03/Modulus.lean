import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Cauchy
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Identity
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Roots
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Filter Set Metric Bornology Chapter02
open scoped Topology ComplexConjugate
variable {U : Set ℂ} {f : ℂ → ℂ} {p z : ℂ} {M r R : ℝ}

theorem exercise_3_3_14 (o : IsOpen U) (k : ContinuousOn f U)
    (e : ∀ x y z, Triangle x y z ⊆ U → x ∉ segment ℝ y z → y ∉ segment ℝ z x →
      z ∉ segment ℝ x y → conj (Around x y z (fun w => conj (f w))) = 0) :
    Holomorphic (fun w => conj (f w)) U :=
  theorem_3_3_5 o (continuous_conj.comp_continuousOn k)
    fun x y z s a b c => by simpa using congrArg (starRingEnd ℂ) (e x y z s a b c)
abbrev ConjugateMorera := @exercise_3_3_14

theorem exercise_3_3_15 (o : IsOpen U) (c : IsPreconnected U) (k : ContinuousOn f U)
    (x : triangleTests (fun z => ((f z).re : ℂ)) U)
    (y : triangleTests (fun z => ((f z).im : ℂ)) U) : ∃ a, ∀ z ∈ U, f z = a := by
  obtain ⟨a,ha⟩ := exercise_2_1_5 o c (theorem_3_3_5 o
    (continuous_ofReal.comp_continuousOn (continuous_re.comp_continuousOn k)) x) (by simp)
  obtain ⟨b,hb⟩ := exercise_2_1_5 o c (theorem_3_3_5 o
    (continuous_ofReal.comp_continuousOn (continuous_im.comp_continuousOn k)) y) (by simp)
  exact ⟨a+b*I,fun z hz => by rw [← ha z hz,← hb z hz]; exact (re_add_im _).symm⟩
abbrev SeparateMorera := @exercise_3_3_15

lemma propagate (o : IsOpen U) (c : IsPreconnected U) (d : DifferentiableOn ℂ f U)
    (hp : p ∈ U) (e : ∀ᶠ w in 𝓝 p, f w = f p) : ∀ w ∈ U, f w = f p :=
  fun _ hw => (d.analyticOnNhd o).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := f p)) c hp e hw

theorem theorem_3_3_6 (o : IsOpen U) (c : IsPreconnected U) (d : DifferentiableOn ℂ f U)
    (hp : p ∈ U) (h : IsLocalMax (norm ∘ f) p) : ∀ w ∈ U, f w = f p :=
  propagate o c d hp (Complex.eventually_eq_of_isLocalMax_norm
    ((o.eventually_mem hp).mono fun _ hw => d.differentiableAt (o.mem_nhds hw)) h)
abbrev InteriorMaximum := @theorem_3_3_6

theorem exercise_3_3_17 (b : IsBounded U) (n : U.Nonempty) (k : DiffContOnCl ℂ f U) :
    ∃ p ∈ frontier U, IsMaxOn (norm ∘ f) (closure U) p :=
  Complex.exists_mem_frontier_isMaxOn_norm b n k
abbrev BoundaryMaximumProof := @exercise_3_3_17

theorem corollary_3_3_7 (b : IsBounded U) (n : U.Nonempty) (k : DiffContOnCl ℂ f U) :
    ∃ p ∈ frontier U, ∀ z ∈ closure U, ‖f z‖ ≤ ‖f p‖ := by
  obtain ⟨p,hp,e⟩ := exercise_3_3_17 b n k
  exact ⟨p,hp,fun _ hz => e hz⟩
abbrev MaximumOnFrontier := @corollary_3_3_7

theorem exercise_3_3_18_a (o : IsOpen U) (c : IsPreconnected U)
    (d : DifferentiableOn ℂ f U) (hp : p ∈ U) (h : IsLocalMin (norm ∘ f) p)
    (v : f p ≠ 0) : ∀ w ∈ U, f w = f p :=
  propagate o c d hp ((Complex.eventually_eq_or_eq_zero_of_isLocalMin_norm
    ((o.eventually_mem hp).mono fun _ hw => d.differentiableAt (o.mem_nhds hw)) h).resolve_right v)
abbrev PositiveLocalMinimum := @exercise_3_3_18_a

theorem exercise_3_3_18_b : Differentiable ℂ (id : ℂ → ℂ) ∧
    IsLocalMin (norm ∘ (id : ℂ → ℂ)) 0 ∧ id (0:ℂ) ≠ id 1 :=
  ⟨differentiable_id,Eventually.of_forall fun z => by simpa using norm_nonneg z,zero_ne_one⟩
abbrev MinimumAtZero := exercise_3_3_18_b

def p078_l22 {α : Type*} (l : Filter α) (g : α → ℝ) (M : ℝ) :=
  ∀ B : ℝ, M < B → ∀ᶠ z in l, g z < B
abbrev UpperLimitAtMost := @p078_l22

theorem exercise_3_3_19 (o : IsOpen U) (d : DifferentiableOn ℂ f U)
    (h : ∀ p ∈ frontier U, p078_l22 (𝓝[U] p) (norm ∘ f) M)
    (i : ¬IsBounded U → p078_l22 (cobounded ℂ ⊓ 𝓟 U) (norm ∘ f) M)
    (hz : z ∈ U) : ‖f z‖ ≤ M := by
  by_contra! a
  obtain ⟨B,hB,b⟩ := exists_between a
  let V := U ∩ {w | B < ‖f w‖}
  have m : V ⊆ U := inter_subset_left
  have s : closure V ⊆ U := by
    intro p hp
    by_contra u
    have e := h p ⟨closure_mono m hp,fun v => u (interior_subset v)⟩ B hB
    obtain ⟨w,hw,k⟩ := (mem_closure_iff_frequently.mp hp).and_eventually
      (eventually_nhdsWithin_iff.mp e) |>.exists
    exact (k hw.1).not_ge hw.2.le
  have bd : IsBounded V := by
    by_cases j : IsBounded U
    · exact j.subset m
    change Vᶜ ∈ cobounded ℂ
    filter_upwards [eventually_inf_principal.mp (i j B hB)] with w hw a
    exact (hw a.1).not_ge a.2.le
  have q : DiffContOnCl ℂ f V := ⟨d.mono m,d.continuousOn.mono s⟩
  refine b.not_ge (Complex.norm_le_of_forall_mem_frontier_norm_le bd q ?_
    (subset_closure (show z ∈ V from ⟨hz,b⟩)))
  intro w hw
  by_contra! fB
  have j := o.mem_nhds (s hw.1)
  exact hw.2 (mem_interior_iff_mem_nhds.mpr
    (inter_mem j ((d.continuousOn.continuousAt j).norm.eventually (lt_mem_nhds fB))))
abbrev MaximumWithBoundaryLimits := @exercise_3_3_19

theorem exercise_3_3_20 (o : IsOpen U) (c : IsConnected U) (b : IsBounded U)
    (k : DiffContOnCl ℂ f U) (h : ∀ z ∈ frontier U, ‖f z‖ = M) :
    (∃ a, ∀ z ∈ U, f z = a) ∨ ∃ z ∈ U, f z = 0 := by
  obtain ⟨p,hp,t⟩ := b.isCompact_closure.exists_isMinOn
    c.nonempty.closure k.continuousOn.norm
  by_cases q : p ∈ U
  · by_cases a : f p = 0
    · exact Or.inr ⟨p,q,a⟩
    exact Or.inl ⟨f p,exercise_3_3_18_a o c.isPreconnected k.differentiableOn q
      ((o.eventually_mem q).mono fun _ hw => t (subset_closure hw)) a⟩
  obtain ⟨z,hz⟩ := c.nonempty
  left
  refine ⟨f z,theorem_3_3_6 o c.isPreconnected k.differentiableOn hz ?_⟩
  filter_upwards [o.mem_nhds hz] with w hw
  exact (Complex.norm_le_of_forall_mem_frontier_norm_le b k
    (fun u hu => (h u hu).le) (subset_closure hw)).trans
    ((h p ⟨hp,fun e => q (interior_subset e)⟩).ge.trans (t (subset_closure hz)))
abbrev ConstantBoundaryDichotomy := @exercise_3_3_20

theorem exercise_3_3_21 (o : IsOpen U) (c : IsPreconnected U) (d : DifferentiableOn ℂ f U)
    (a : ¬∃ x, ∀ w ∈ U, f w = x) (pos : 0 < M) :
    IsOpen (U ∩ {w | ‖f w‖ < M}) ∧
    closure (U ∩ {w | ‖f w‖ < M}) ∩ U = U ∩ {w | ‖f w‖ ≤ M} := by
  have k {w} (hw : w ∈ U) := (d.continuousOn.continuousAt (o.mem_nhds hw)).norm
  refine ⟨isOpen_iff_mem_nhds.mpr (fun w hw =>
    inter_mem (o.mem_nhds hw.1) ((k hw.1).eventually (gt_mem_nhds hw.2))),?_⟩
  ext w
  constructor
  · rintro ⟨e,u⟩
    refine ⟨u,show ‖f w‖ ≤ M from le_of_not_gt fun v => ?_⟩
    obtain ⟨z,hz,l⟩ := ((mem_closure_iff_frequently.mp e).and_eventually
      ((k u).eventually (lt_mem_nhds v))).exists
    exact lt_asymm hz.2 l
  rintro ⟨u,l⟩
  refine ⟨?_,u⟩
  by_contra e
  have b : IsLocalMin (norm ∘ f) w := by
    filter_upwards [o.mem_nhds u,isClosed_closure.isOpen_compl.mem_nhds e] with z hz v
    exact le_trans l (le_of_not_gt fun t => v (subset_closure ⟨hz,t⟩))
  exact a ⟨f w,exercise_3_3_18_a o c d u b (fun g => e (subset_closure
    ⟨u,by simp [g,pos]⟩))⟩
abbrev RelativeSublevelClosure := @exercise_3_3_21

def p079_l09 (f : ℂ → ℂ) (K : Set ℂ) := sSup ((norm ∘ f) '' K)
abbrev SupNorm := p079_l09

lemma maxValue {K : Set ℂ} (k : IsCompact K) (n : K.Nonempty) (h : ContinuousOn f K) :
    ∃ z ∈ K, SupNorm f K = ‖f z‖ ∧ ∀ w ∈ K, ‖f w‖ ≤ ‖f z‖ := by
  obtain ⟨z,hz,q⟩ := k.exists_isMaxOn n h.norm
  exact ⟨z,hz,(show IsGreatest ((norm ∘ f) '' K) ‖f z‖ from
    ⟨⟨z,hz,rfl⟩,by rintro _ ⟨w,hw,rfl⟩; exact q hw⟩).csSup_eq,fun _ hw => q hw⟩

theorem exercise_3_3_23 (d : DifferentiableOn ℂ f (ball p R))
    (a : ¬∃ x, ∀ w ∈ ball p R, f w = x) :
    StrictMonoOn (fun r => SupNorm f (sphere p r)) (Ico 0 R) := by
  intro r hr s hs rs
  have n {r : ℝ} (h : 0 ≤ r) : (sphere p r).Nonempty :=
    ⟨p+r,by simp [mem_sphere,dist_eq_norm,abs_of_nonneg h]⟩
  obtain ⟨z,hz,v,_⟩ := maxValue (isCompact_sphere p r) (n hr.1)
    (d.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hr.2)))
  obtain ⟨w,hw,u,t⟩ := maxValue (isCompact_sphere p s) (n hs.1)
    (d.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hs.2)))
  dsimp only
  rw [v,u]
  have hz' : z ∈ ball p s := (mem_sphere.mp hz).trans_lt rs
  by_contra! j
  apply a
  refine ⟨f z,theorem_3_3_6 isOpen_ball (convex_ball p R).isPreconnected d
    (ball_subset_ball hs.2.le hz') ?_⟩
  filter_upwards [isOpen_ball.mem_nhds hz'] with y hy
  apply le_trans _ j
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := p) (r := s))
    ⟨d.mono (ball_subset_ball hs.2.le),
     d.continuousOn.mono (closure_ball_subset_closedBall.trans (closedBall_subset_ball hs.2))⟩
    _ (subset_closure hy)
  rwa [frontier_ball _ (hr.1.trans_lt rs).ne']
abbrev IncreasingCircleMaximum := @exercise_3_3_23

theorem theorem_3_3_8 (d : DifferentiableOn ℂ f (closedBall p r)) (hr : 0 < r) (n : ℕ) :
    ‖taylor f p n‖ = ‖iteratedDeriv n f p‖ / (n.factorial : ℝ) ∧
    ‖taylor f p n‖ ≤ SupNorm f (sphere p r) / r^n := by
  have e : ‖taylor f p n‖ = ‖iteratedDeriv n f p‖ / (n.factorial : ℝ) := by
    simp [taylor,norm_div]
  refine ⟨e,?_⟩
  obtain ⟨w,_,q,t⟩ := maxValue (isCompact_sphere p r)
    ⟨p+r,by simp [mem_sphere,dist_eq_norm,abs_of_pos hr]⟩
    (d.continuousOn.mono sphere_subset_closedBall)
  rw [e,q,div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))]
  convert! Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr
    ⟨d.mono ball_subset_closedBall,d.continuousOn.mono closure_ball_subset_closedBall⟩ t using 1
  ring
abbrev CoefficientBound := @theorem_3_3_8

lemma unitEstimate (d : DifferentiableOn ℂ f (ball 0 1))
    (h : ∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ M) (n : ℕ) :
    ‖iteratedDeriv n f 0‖ ≤ n.factorial * M := by
  have e : Tendsto (fun t : ℝ => n.factorial * M / t^n) (𝓝[<] 1) (𝓝 (n.factorial*M)) :=
    by simpa using! ((continuousAt_const (y := (n.factorial:ℝ)*M)).div
      ((continuousAt_id (x := (1:ℝ))).pow n) (by simp)).continuousWithinAt (s := Iio 1) |>.tendsto
  apply ge_of_tendsto e
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  have q := d.mono (closedBall_subset_ball hr.2)
  exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr.1
    ⟨q.mono ball_subset_closedBall,q.continuousOn.mono closure_ball_subset_closedBall⟩
    (fun z hz => h z (closedBall_subset_ball hr.2 (sphere_subset_closedBall hz)))

theorem exercise_3_3_24 (d : DifferentiableOn ℂ f (ball 0 1))
    (h : ∀ M : ℝ, 0 < M → ∃ n, M ≤ ‖taylor f 0 n‖) :
    ¬IsBounded (f '' ball 0 1) := by
  intro b
  obtain ⟨M,k⟩ := isBounded_iff_forall_norm_le.mp b
  obtain ⟨n,t⟩ := h (|M|+1) (by positivity)
  simp only [taylor,norm_div,norm_natCast] at t
  have q := unitEstimate d (fun z hz => k _ (mem_image_of_mem _ hz)) n
  have p : 0 < (n.factorial:ℝ) := by positivity
  nlinarith [(le_div_iff₀ p).mp t,le_abs_self M]
abbrev LargeCoefficientsUnbounded := @exercise_3_3_24

theorem exercise_3_3_25_a (d : DifferentiableOn ℂ f (ball 0 1))
    (h : MapsTo f (ball 0 1) (ball 0 1)) (n : ℕ) :
    ‖iteratedDeriv n f 0‖ ≤ n.factorial := by
  simpa using unitEstimate d (fun z hz => (mem_ball_zero_iff.mp (h hz)).le) n
abbrev UnitDerivativeBound := @exercise_3_3_25_a

theorem exercise_3_3_25_b (n : ℕ) (hn : 0 < n) : ∃ f : ℂ → ℂ,
    DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) (ball 0 1) ∧
    ‖iteratedDeriv n f 0‖ = n.factorial := by
  refine ⟨(· ^ n),by fun_prop,fun z hz => ?_,by simp [iteratedDeriv_fun_pow_zero,Nat.descFactorial_self]⟩
  rw [mem_ball_zero_iff,norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz) hn.ne'
abbrev SharpPositiveOrders := exercise_3_3_25_b

theorem exercise_3_3_26 (d : DifferentiableOn ℂ f upper) (m : MapsTo f upper disc) :
    Tendsto (fun t : ℝ => deriv f (I*t)) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_id.atTop_div_const
    (by norm_num : (0:ℝ) < 2)))
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  have q : closedBall (I*t) (t/2) ⊆ upper := by
    intro z hz
    have e := abs_im_le_norm (z-I*t)
    rw [mem_closedBall,dist_eq_norm] at hz
    simp only [sub_im,mul_im,I_re,I_im,ofReal_re,ofReal_im,zero_mul,one_mul,zero_add] at e
    change 0 < z.im
    linarith [neg_le_abs (z.im-t)]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity)
    ⟨d.mono (ball_subset_closedBall.trans q),d.continuousOn.mono
      (closure_ball_subset_closedBall.trans q)⟩
    (fun w hw => (show ‖f w‖ < 1 from m (q (sphere_subset_closedBall hw))).le)
abbrev DerivativeAtVerticalInfinity := @exercise_3_3_26

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03
