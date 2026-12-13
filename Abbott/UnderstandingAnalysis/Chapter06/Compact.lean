import Abbott.UnderstandingAnalysis.Chapter06.Uniform

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}

theorem exercise_6_2_8 (h : TendstoUniformlyOn f F atTop A) (hc : ∀ n, ContinuousOn (f n) A)
    (ha : IsCompact A) (hp : ∀ x ∈ A, F x ≠ 0) :
    TendstoUniformlyOn (fun n x => 1/f n x) (fun x => 1/F x) atTop A := by
  have s := ha.image_of_continuousOn (h.continuousOn (Eventually.of_forall hc).frequently)
  intro u hu
  have k := s.uniformContinuousAt_of_continuousAt (fun x => 1/x)
    (by rintro _ ⟨y,hy,rfl⟩; exact continuousAt_const.div continuousAt_id (hp y hy)) hu
  filter_upwards [h _ k] with n hn using fun y hy => hn y hy (mem_image_of_mem _ hy)
abbrev ReciprocalLimit := @exercise_6_2_8

theorem exercise_6_2_9_c (h : TendstoUniformlyOn f F atTop A) (k : TendstoUniformlyOn g G atTop A)
    (m : ∀ n, ∀ x ∈ A, |f n x| ≤ b ∧ |g n x| ≤ b) :
    TendstoUniformlyOn (fun n x => f n x*g n x) (fun x => F x*G x) atTop A := by
  have s := (isCompact_Icc (a := -b) (b := b)).prod (isCompact_Icc (a := -b) (b := b))
  intro u hu
  have r := s.uniformContinuousAt_of_continuousAt (fun z => z.1*z.2)
    (fun _ _ => (continuous_fst.mul continuous_snd).continuousAt) hu
  obtain ⟨δ,hd,w⟩ := Metric.mem_uniformity_dist.mp r
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ hd,Metric.tendstoUniformlyOn_iff.mp k δ hd]
    with n hn kn
  intro y hy
  have p : (F y,G y) ∈ Icc (-b) b ×ˢ Icc (-b) b := by
    apply s.isClosed.mem_of_tendsto ((h.tendsto_at hy).prodMk_nhds (k.tendsto_at hy))
    exact Eventually.of_forall fun i => ⟨abs_le.mp (m i y hy).1,abs_le.mp (m i y hy).2⟩
  exact w (a := (F y,G y)) (b := (f n y,g n y)) (max_lt (hn y hy) (kn y hy)) p
abbrev UniformProduct := @exercise_6_2_9_c

theorem exercise_6_2_10 (h : Pointwise f F A) (ha : IsCompact A) (hc : ContinuousOn F A)
    (hm : ∀ n, MonotoneOn (f n) A) : TendstoUniformlyOn f F atTop A := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact ha,Metric.tendstoLocallyUniformlyOn_iff]
  intro ε he y hy
  obtain ⟨δ,hd,p⟩ := Metric.continuousWithinAt_iff.mp (hc y hy) (ε/3) (by positivity)
  let B := A ∩ closedBall y (δ/2)
  have s : IsCompact B := ha.inter_right isClosed_closedBall
  have t : B ∈ 𝓝[A] y := inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds y (half_pos hd)))
  have ne : B.Nonempty := ⟨y,hy,mem_closedBall_self (half_pos hd).le⟩
  obtain ⟨l,hl,lo⟩ := s.exists_isMinOn ne continuousOn_id
  obtain ⟨r,hr,hi⟩ := s.exists_isMaxOn ne continuousOn_id
  have close : ∀ z ∈ B, |F z-F y| < ε/3 := fun z hz => by
    rw [← Real.dist_eq]; exact p hz.1 ((mem_closedBall.mp hz.2).trans_lt (half_lt_self hd))
  refine ⟨B,t,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (h l hl.1) (ε/3) (by positivity),
    Metric.tendsto_nhds.mp (h r hr.1) (ε/3) (by positivity)] with n hn kn
  intro z hz
  have u := hm n hl.1 hz.1 (lo hz)
  have v := hm n hz.1 hr.1 (hi hz)
  rw [Real.dist_eq] at hn kn ⊢
  rw [abs_lt]; constructor <;> linarith [(abs_lt.mp hn).1,(abs_lt.mp kn).2,
    (abs_lt.mp (close z hz)).1,(abs_lt.mp (close z hz)).2,
    (abs_lt.mp (close l hl)).1,(abs_lt.mp (close r hr)).2]
abbrev MonotoneArguments := @exercise_6_2_10

end Abbott.UnderstandingAnalysis.Chapter06
