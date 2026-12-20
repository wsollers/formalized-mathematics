import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Proper
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.MeanValue

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Function Filter Complex Metric MeasureTheory Real
open scoped Topology
variable {n : ℕ} {U D : Set (Space n)} {f g : Space n → ℂ} {a v : Space n} {r : ℝ}

def p040_l43 (U D : Set (Space n)) (f : Space n → ℂ) :=
  ∀ x ∈ U, ∃ M : ℝ, ∀ᶠ y in 𝓝[D] x, ‖f y‖ ≤ M
abbrev LocallyBoundedAcross := @p040_l43

def regularSet (U : Set (Space n)) (g : Space n → ℂ) := U ∩ g ⁻¹' {0}ᶜ

theorem p041_l37 (hu : Chapter00.p006_l08 U) (hg : definition_1_1_2 U g)
    (hne : ¬ EqOn g 0 U) : IsOpen (regularSet U g) ∧ U ⊆ closure (regularSet U g) := by
  refine ⟨(p015_l90 hu.1 hg).isOpen_inter_preimage hu.1 isClosed_singleton.isOpen_compl, ?_⟩
  intro x hx
  apply _root_.mem_closure_iff.mpr
  intro W hW hw
  by_contra h
  apply hne
  apply p025_l23 hu hg (of_joint hu.1 (differentiableOn_const _)) hx
  filter_upwards [hu.1.mem_nhds hx, hW.mem_nhds hw] with z hz hw'
  by_contra hz'
  exact h ⟨z, hw', hz, hz'⟩
abbrev NonzeroLocusDense := @p041_l37

theorem p041_l35 {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (hu : Chapter00.p006_l08 U) (hg : definition_1_1_2 U g)
    (hne : ¬ EqOn g 0 U) {F G : Space n → Y} (hF : ContinuousOn F U)
    (hG : ContinuousOn G U) (he : EqOn F G (regularSet U g)) :
    EqOn F G U :=
  he.of_subset_closure hF hG inter_subset_left (p041_l37 hu hg hne).2
abbrev UniqueContinuousExtension := @p041_l35

theorem p040_l37 (hu : Chapter00.p006_l08 U) (hg : definition_1_1_2 U g)
    (hne : ¬ EqOn g 0 U) (ha : a ∈ U) (hz : g a = 0) :
    (∀ M : ℝ, ∃ᶠ x in 𝓝[regularSet U g] a, M < ‖(g x)⁻¹‖) ∧
    ¬ ∃ F : Space n → ℂ, ContinuousAt F a ∧ EqOn F (fun x => (g x)⁻¹) (regularSet U g) := by
  haveI : (𝓝[regularSet U g] a).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp ((p041_l37 hu hg hne).2 ha)
  have he (M : ℝ) : ∀ᶠ x in 𝓝[regularSet U g] a, M < ‖(g x)⁻¹‖ := by
    have h := ((p015_l90 hu.1 hg).continuousAt (hu.1.mem_nhds ha)).norm.tendsto
    rw [hz, norm_zero] at h
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (h.eventually (gt_mem_nhds (show 0 < (|M|+1)⁻¹ by positivity)))] with x hx hx'
    rw [norm_inv]
    exact (show M < |M|+1 by linarith [le_abs_self M]).trans
      (by simpa [one_div] using one_div_lt_one_div_of_lt (norm_pos_iff.mpr
        (show g x ≠ 0 from hx.2)) (show ‖g x‖ < (|M|+1)⁻¹ from hx'))
  refine ⟨fun M => (he M).frequently, ?_⟩
  rintro ⟨F, hc, hF⟩
  obtain ⟨x, hx, hx', hx''⟩ := ((he (‖F a‖+1)).and
    ((eventually_mem_set.mpr self_mem_nhdsWithin).and
      ((hc.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (lt_add_one _))))).exists
  change ‖F x‖ < ‖F a‖+1 at hx''
  rw [hF hx'] at hx''
  exact hx.not_ge hx''.le
abbrev ReciprocalCannotExtend := @p040_l37

def line (x v : Space n) (t : ℂ) := x + t • v

lemma line_diff (x v : Space n) : Differentiable ℂ (line x v) := by unfold line; fun_prop

theorem p041_l03 (hu : Chapter00.p006_l08 U) (hg : definition_1_1_2 U g)
    (hne : ¬ EqOn g 0 U) (ha : a ∈ U) :
    ∃ v, ∀ᶠ t in 𝓝[≠] (0 : ℂ), line a v t ∈ regularSet U g := by
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp (hu.1.mem_nhds ha)
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp ((p041_l37 hu hg hne).2 ha)
    (ball a (s/2)) isOpen_ball (mem_ball_self (half_pos hs))
  let v := y - a
  have hm : MapsTo (line a v) (ball 0 2) U := by
    intro t ht
    apply hsub
    rw [mem_ball, dist_eq_norm_sub, line, add_sub_cancel_left, norm_smul]
    have hv : ‖v‖ < s/2 := mem_ball_iff_norm.mp hy
    nlinarith [mem_ball_zero_iff.mp ht, norm_nonneg t, norm_nonneg v]
  have hd := ((joint hu.1 hg).comp (line_diff a v).differentiableOn hm).analyticOnNhd isOpen_ball
  have h₀ : (0 : ℂ) ∈ ball 0 2 := mem_ball_self (by norm_num)
  refine ⟨v, ?_⟩
  have ht : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (g ∘ line a v) t ≠ 0 := by
    by_contra h
    have e := hd.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball _ _).isPreconnected h₀ (fun he => h he)
      (show (1 : ℂ) ∈ ball 0 2 by norm_num [mem_ball])
    apply (show g y ≠ 0 from hy'.2)
    simpa [line, v] using e
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds h₀), ht] with t ht ht'
  exact ⟨hm ht, ht'⟩
abbrev TransverseLine := @p041_l03

def p041_l22 (f : Space n → ℂ) (v : Space n) (r : ℝ) (x : Space n) :=
  circleAverage (f ∘ line x v) 0 r
abbrev TransverseCauchyValue := @p041_l22

theorem p041_l34 (hD : IsOpen D) (hf : definition_1_1_2 D f) (hr : 0 < r)
    (hm : MapsTo (line a v) (sphere 0 r) D) :
    DifferentiableAt ℂ (p041_l22 f v r) a := by
  have he : ∀ᶠ y in 𝓝 a, ∀ t ∈ sphere 0 r, line y v t ∈ D := by
    apply (isCompact_sphere (0 : ℂ) r).eventually_forall_of_forall_eventually
      (P := fun y t => line y v t ∈ D)
    intro t ht
    exact (show Continuous (fun p : Space n × ℂ => line p.1 v p.2) by
      unfold line; fun_prop).continuousAt.preimage_mem_nhds (hD.mem_nhds (hm ht))
  obtain ⟨s, hs, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  have hK := (isCompact_closedBall a s).prod (isCompact_sphere (0 : ℂ) r)
  have image : MapsTo (fun p : Space n × ℂ => line p.1 v p.2)
      (closedBall a s ×ˢ sphere 0 r) D := fun _ hp => hsub hp.1 _ hp.2
  have cont : Continuous (fun p : Space n × ℂ => line p.1 v p.2) := by unfold line; fun_prop
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    ((p015_l90 hD hf).comp cont.continuousOn image)
  have hc : definition_1_1_2 (ball a s) (p041_l22 f v r) := by
    refine ⟨fun x hx => ⟨M, ?_⟩, fun x hx i => ?_⟩
    · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      rw [p041_l22, circleAverage_def, norm_smul, Real.norm_eq_abs, abs_of_pos
        (inv_pos.mpr Real.two_pi_pos)]
      rw [inv_mul_le_iff₀ Real.two_pi_pos]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
        (fun θ _ => hM (y, circleMap 0 r θ)
          ⟨ball_subset_closedBall hy, circleMap_mem_sphere _ hr.le _⟩)).trans_eq ?_
      rw [sub_zero, abs_of_pos Real.two_pi_pos, mul_comm]
    let W := (fun z => update x i z) ⁻¹' ball a s
    have hw : W ∈ 𝓝 (x i) :=
      (isOpen_ball.preimage (update_diff x i).continuous).mem_nhds (by simpa)
    let L := fun u θ => line (update x i u) v (circleMap 0 r θ)
    have hL (u) (hu : u ∈ W) (θ) : L u θ ∈ D :=
      hsub (ball_subset_closedBall hu) _ (circleMap_mem_sphere _ hr.le _)
    have cl (u) : Continuous (L u) := by unfold L line; fun_prop
    have hpart := partial_holo hD hf i
    have H (q : Space n → ℂ) (hq : definition_1_1_2 D q) (u) (hu : u ∈ W) :
        Continuous (fun θ => q (L u θ)) :=
      continuous_iff_continuousAt.mpr fun θ =>
        ((p015_l90 hD hq).continuousAt (hD.mem_nhds (hL u hu θ))).comp (x := θ) (cl u).continuousAt
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
      ((p015_l90 hD hpart).comp cont.continuousOn image)
    have hd (u) (hu : u ∈ W) (θ) :
        HasDerivAt (fun z => f (L z θ)) (p015_l05 i f (L u θ)) u := by
      have e (z : ℂ) : L z θ = update (L u θ) i (z + circleMap 0 r θ * v i) := by
        funext j; by_cases hj : j = i <;> simp [L, line, hj, update_of_ne]
      have h := (hf.2 _ (hL u hu θ) i).hasDerivAt
      rw [← (p015_l36 hf (hL u hu θ) i).1,
        show L u θ i = u + circleMap 0 r θ * v i by simp [L, line]] at h
      have ht := h.comp u ((hasDerivAt_id' u).add_const (circleMap 0 r θ * v i))
      rw [show (fun z => f (L z θ)) = (slice f (L u θ) i) ∘
        (fun z => z + circleMap 0 r θ * v i) by funext z; exact congrArg f (e z)]
      simpa using ht
    have hI := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume) (a := 0) (b := 2 * Real.pi) (bound := fun _ => B)
      (F := fun u θ => f (L u θ)) (F' := fun u θ => p015_l05 i f (L u θ)) hw
      ((eventually_mem_set.mpr hw).mono fun u hu => (H f hf u hu).aestronglyMeasurable)
      ((H f hf _ (mem_of_mem_nhds hw)).intervalIntegrable _ _)
      (H _ hpart _ (mem_of_mem_nhds hw)).aestronglyMeasurable
      (Eventually.of_forall fun θ _ u hu => hB (_, _) ⟨ball_subset_closedBall hu,
        circleMap_mem_sphere _ hr.le θ⟩) intervalIntegrable_const
      (Eventually.of_forall fun θ _ u hu => hd u hu θ)
    exact hI.2.differentiableAt.const_smul ((2 * Real.pi)⁻¹)
  exact (total isOpen_ball hc (mem_ball_self hs)).differentiableAt
abbrev DifferentiateTransverseAverage := @p041_l34

-- The choice of values on the exceptional set is deliberately immaterial.
private lemma mean_avoiding {h q : ℂ → ℂ} (hr : 0 < r)
    (hq : ∀ t ∈ closedBall (0 : ℂ) r, DifferentiableAt ℂ q t)
    (hn : ∀ t ∈ sphere (0 : ℂ) r, q t ≠ 0) (h0 : q 0 ≠ 0)
    (hd : ∀ t ∈ closedBall (0 : ℂ) r, q t ≠ 0 → DifferentiableAt ℂ h t)
    (hb : ∀ t ∈ ball (0 : ℂ) r, ∃ M : ℝ, ∀ᶠ w in 𝓝 t, q w ≠ 0 → ‖h w‖ ≤ M) :
    circleAverage h 0 r = h 0 := by
  let H := fun t => if q t = 0 then limUnder (𝓝[≠] t) h else h t
  have eq (t) (ht : q t ≠ 0) : H t = h t := if_neg ht
  have ha : AnalyticOnNhd ℂ q (ball 0 r) :=
    (show DifferentiableOn ℂ q (ball 0 r) from fun _ ht =>
      (hq _ (ball_subset_closedBall ht)).differentiableWithinAt).analyticOnNhd isOpen_ball
  have hH (t) (ht : t ∈ closedBall (0 : ℂ) r) : DifferentiableAt ℂ H t := by
    by_cases ht' : q t = 0
    · have ht'' : t ∈ ball (0 : ℂ) r := lt_of_le_of_ne (mem_closedBall.mp ht)
        (fun e => hn t e ht')
      have he : ∀ᶠ w in 𝓝[≠] t, q w ≠ 0 := by
        by_contra hne
        exact h0 (ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
          (convex_ball _ _).isPreconnected ht'' (fun he => hne he) (mem_ball_self hr))
      obtain ⟨M, hM⟩ := hb t ht''
      obtain ⟨W, hw, he'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
        (he.and (mem_nhdsWithin_of_mem_nhds (inter_mem hM (isOpen_ball.mem_nhds ht''))))
      have hd' : DifferentiableOn ℂ h (W \ {t}) := fun w hw' =>
        (hd w (ball_subset_closedBall (he' hw').2.2) (he' hw').1).differentiableWithinAt
      have hbound : BddAbove ((norm ∘ h) '' (W \ {t})) := by
        refine ⟨M, ?_⟩
        rintro _ ⟨w, hw', rfl⟩
        exact (he' hw').2.1 (he' hw').1
      refine ((Complex.differentiableOn_update_limUnder_of_bddAbove hw hd' hbound
        ).differentiableAt hw).congr_of_eventuallyEq ?_
      filter_upwards [hw] with w hw'
      by_cases e : w = t
      · simp [e, H, ht']
      · rw [update_of_ne e, eq w (he' ⟨hw', e⟩).1]
    · exact (hd t ht ht').congr_of_eventuallyEq
        (((hq t ht).continuousAt.eventually (isOpen_ne.mem_nhds ht')).mono eq)
  have hm : DiffContOnCl ℂ H (ball 0 |r|) := by
    rw [abs_of_pos hr]
    refine ⟨fun t ht => (hH t (ball_subset_closedBall ht)).differentiableWithinAt, ?_⟩
    rw [closure_ball _ hr.ne']
    exact fun t ht => (hH t ht).continuousAt.continuousWithinAt
  have e : EqOn H h (sphere 0 |r|) := by rw [abs_of_pos hr]; exact fun t ht => eq t (hn t ht)
  rw [← circleAverage_congr_sphere e, hm.circleAverage, eq 0 h0]

theorem theorem_1_6_1 (hu : Chapter00.p006_l08 U) (hg : definition_1_1_2 U g)
    (hne : ¬ EqOn g 0 U) (hf : definition_1_1_2 (regularSet U g) f)
    (hb : p040_l43 U (regularSet U g) f) :
    ∃ F, definition_1_1_2 U F ∧ EqOn F f (regularSet U g) ∧
      ∀ G, ContinuousOn G U → EqOn G f (regularSet U g) → EqOn G F U := by
  let D := regularSet U g
  obtain ⟨hD, dense⟩ := p041_l37 hu hg hne
  let F (x) := limUnder (𝓝[D] x) f
  have hF : EqOn F f D := fun x hx => by
    haveI : NeBot (𝓝[D] x) := nhdsWithin_neBot_of_mem hx
    exact ((p015_l90 hD hf) x hx).tendsto.limUnder_eq
  suffices hd : DifferentiableOn ℂ F U from ⟨F, of_joint hu.1 hd, hF, fun G hc he =>
    p041_l35 hu hg hne hc hd.continuousOn (he.trans hF.symm)⟩
  intro a ha
  obtain ⟨v, hv⟩ := p041_l03 hu hg hne ha
  have hL : Continuous (fun p : Space n × ℂ => line p.1 v p.2) := by unfold line; fun_prop
  have h₀ : line a v 0 ∈ U := by simpa [line]
  obtain ⟨W, hW, he⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hv
  obtain ⟨r, hr, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hW ((line_diff a v).continuous.continuousAt.preimage_mem_nhds
      (hu.1.mem_nhds h₀)))
  have hm : MapsTo (line a v) (sphere 0 r) D := by
    intro t ht
    exact he ⟨(hs (sphere_subset_closedBall ht)).1, fun e => by
      change t = 0 at e; subst t; simp [mem_sphere, hr.ne] at ht⟩
  have tube {K : Set ℂ} {V : Set (Space n)} (hk : IsCompact K) (ho : IsOpen V)
      (h : MapsTo (line a v) K V) : ∀ᶠ y in 𝓝 a, ∀ t ∈ K, line y v t ∈ V :=
    hk.eventually_forall_of_forall_eventually fun t ht =>
      hL.continuousAt.preimage_mem_nhds (ho.mem_nhds (h ht))
  have ht := (tube (isCompact_closedBall 0 r) hu.1 (fun _ ht => (hs ht).2)).and
    (tube (isCompact_sphere 0 r) hD hm)
  apply DifferentiableAt.differentiableWithinAt
  refine (p041_l34 hD hf hr hm).congr_of_eventuallyEq ?_
  filter_upwards [hu.1.mem_nhds ha, eventually_eventually_nhds.mpr ht] with x hx hx'
  haveI : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense hx)
  apply Tendsto.limUnder_eq
  refine ((p041_l34 hD hf hr (fun t ht => hx'.self_of_nhds.2 t ht)).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hx'] with y hy hy'
  have hl := line_diff y v
  change circleAverage (f ∘ line y v) 0 r = f y
  have e : (f ∘ line y v) 0 = f y := by simp [line]
  refine Eq.trans (mean_avoiding (q := g ∘ line y v) hr
    (fun t ht => ((joint hu.1 hg).differentiableAt
      (hu.1.mem_nhds (hy'.1 t ht))).comp t (hl t))
    (fun t ht => (hy'.2 t ht).2) (by simpa [line] using (show g y ≠ 0 from hy.2))
    (fun t ht hn => ((joint hD hf).differentiableAt
      (hD.mem_nhds ⟨hy'.1 t ht, hn⟩)).comp t (hl t)) ?_) e
  intro t ht'
  obtain ⟨M, hM⟩ := hb _ (hy'.1 t (ball_subset_closedBall ht'))
  obtain ⟨V, hv', hb'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hM
  refine ⟨M, ?_⟩
  filter_upwards [(hl t).continuousAt.preimage_mem_nhds hv', isOpen_ball.mem_nhds ht']
    with w hw hw' using fun hn => hb' ⟨hw, hy'.1 w (ball_subset_closedBall hw'), hn⟩
abbrev RiemannExtension := @theorem_1_6_1

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
