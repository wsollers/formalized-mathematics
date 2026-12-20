import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Lines

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Set Metric Complex Filter InnerProductSpace
open scoped Topology

private def spike (a u z : ℂ) := ((u + (z - a)) / (u - (z - a))).re

-- Move a pole just outside a circle. On any closed part of the circle
-- missing the limiting pole, its real part tends uniformly to zero.
private lemma circle_peak {a y : ℂ} {r : ℝ} (hr : 0 < r) (hy : y ∈ sphere a r)
    (W : Set ℂ) (o : IsOpen W) (m : y ∈ W) :
    ∃ g : ℂ → ℝ, ContinuousOn g (closedBall a r) ∧ HarmonicOnNhd g (ball a r) ∧
      g a < 0 ∧ ∀ z ∈ sphere a r, z ∉ W → 0 ≤ g z := by
  have yr : ‖y - a‖ = r := by simpa [dist_eq_norm] using mem_sphere.mp hy
  let u (t : ℝ) := t • (y - a)
  have un : u 1 = y - a := one_smul _ _
  have lim : ∀ᶠ t in 𝓝 (1:ℝ), ∀ z ∈ sphere a r \ W, spike a (u t) z < 1/2 := by
    apply ((isCompact_sphere a r).diff o).eventually_forall_of_forall_eventually
    rintro z ⟨hz,hw⟩
    have nz : u 1 - (z - a) ≠ 0 := by
      rw [un,sub_ne_zero,ne_eq,sub_left_inj]
      exact fun e => hw (e ▸ m)
    have c : ContinuousAt (fun q : ℝ × ℂ => spike a (u q.1) q.2) (1,z) := by
      unfold spike u; fun_prop (disch := exact nz)
    have zr : ‖z-a‖ = r := by simpa [dist_eq_norm] using mem_sphere.mp hz
    have h : spike a (u 1) z = 0 := by
      rw [spike,div_re,un]
      have d : normSq (y-a) = normSq (z-a) := by rw [normSq_eq_norm_sq,normSq_eq_norm_sq,yr,zr]
      rw [normSq_apply,normSq_apply] at d
      simp only [add_re,add_im,sub_re,sub_im] at d ⊢
      rw [← add_div]
      apply div_eq_zero_iff.mpr
      exact Or.inl (by linarith)
    exact c.eventually (gt_mem_nhds (show spike a (u 1) z < 1/2 by rw [h]; norm_num))
  obtain ⟨t,ht,w⟩ := ((show ∀ᶠ t in 𝓝[>] (1:ℝ), 1 < t from self_mem_nhdsWithin).and
    (lim.filter_mono nhdsWithin_le_nhds)).exists
  have b : r < ‖u t‖ := by
    rw [show u t = t • (y-a) from rfl,norm_smul,yr,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans ht)]
    exact lt_mul_of_one_lt_left hr ht
  have d : DifferentiableOn ℂ (fun z => (u t + (z-a))/(u t - (z-a))) (closedBall a r) := by
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) (fun z hz => sub_ne_zero.mpr ?_)
    intro e
    exact b.not_ge (by rw [e,← dist_eq_norm]; exact hz)
  refine ⟨fun z => 1/2 - spike a (u t) z,continuousOn_const.sub (Complex.continuous_re.comp_continuousOn d.continuousOn),
    (harmonicOnNhd_const _).sub (Chapter00.p010_l16 isOpen_ball (d.mono ball_subset_closedBall)).1,
    ?_,fun z hz h => sub_nonneg.mpr (w z ⟨hz,h⟩).le⟩
  have hn := norm_pos_iff.mp (hr.trans b)
  norm_num [spike,hn]

private lemma plateau {U : Set ℂ} {f : ℂ → EReal} {a y : ℂ}
    (o : IsOpen U) (hf : p078_l30 U f) (ha : a ∈ U) (m : IsMaxOn f U a)
    (s : closedBall a (dist y a) ⊆ U) : f y = f a := by
  have hy : y ∈ sphere a (dist y a) := mem_sphere.mpr rfl
  have yu := s (sphere_subset_closedBall hy)
  refine (m yu).eq_or_lt.resolve_right ?_
  intro bad
  have hr : 0 < dist y a := dist_pos.mpr (fun e => bad.ne (congrArg f e))
  let M := (f a).toReal
  have e : (M : EReal) = f a := EReal.coe_toReal (hf.1 a ha) bad.ne_bot
  obtain ⟨b,lb,ub⟩ := EReal.exists_between_coe_real bad
  have bm : b < M := EReal.coe_lt_coe_iff.mp (by rw [e]; exact ub)
  have hh := hf.2.1 y yu b lb
  rw [o.nhdsWithin_eq yu] at hh
  obtain ⟨W,w,ow,yw⟩ := _root_.mem_nhds_iff.mp hh
  obtain ⟨g,c,d,ga,q⟩ := circle_peak hr hy W ow yw
  obtain ⟨B,hB⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn c
  let t := (M-b)/(|B|+1)
  have ht : 0 < t := div_pos (sub_pos.mpr bm) (by positivity)
  have k := hf.2.2 _ _ hr s (fun z => M + t * g z)
    (continuousOn_const.add (continuousOn_const.mul c))
    ((harmonicOnNhd_const M).add (d.const_smul (c := t)))
  have v : f a ≤ ↑(M + t * g a) := by
    apply k _ a (mem_ball_self hr)
    intro z hz
    by_cases h : z ∈ W
    · apply (show f z < b from w h).le.trans
      apply EReal.coe_le_coe
      have p : -(|B|+1) ≤ g z := by
        have j := hB z (sphere_subset_closedBall hz)
        rw [Real.norm_eq_abs] at j
        linarith [neg_le_abs (g z),le_abs_self B]
      have a : t * (|B|+1) = M-b := div_mul_cancel₀ _ (by positivity)
      linarith [mul_le_mul_of_nonneg_left p ht.le]
    · exact (m (s (sphere_subset_closedBall hz))).trans (by
        rw [← e]; exact EReal.coe_le_coe (le_add_of_nonneg_right (mul_nonneg ht.le (q z hz h))))
  rw [← e,EReal.coe_le_coe_iff] at v
  linarith [mul_neg_of_pos_of_neg ht ga]

private lemma constant_of_local {E : Type*} [NormedAddCommGroup E] {U : Set E}
    {f : E → EReal} {a : E} (h : Chapter00.p006_l08 U) (c : UpperSemicontinuousOn f U)
    (ha : a ∈ U) (m : IsMaxOn f U a)
    (l : ∀ x ∈ U, f x = f a → ∀ᶠ y in 𝓝 x, f y = f x) :
    EqOn f (fun _ => f a) U := by
  let A := {x ∈ U | f x = f a}
  have o : IsOpen A := isOpen_iff_mem_nhds.mpr fun x hx =>
    ((eventually_mem_set.mpr (h.1.mem_nhds hx.1)).and (l x hx.1 hx.2)).mono
      fun _ hy => ⟨hy.1,hy.2.trans hx.2⟩
  have s : U ⊆ A := by
    apply h.2.isPreconnected.subset_of_closure_inter_subset o ⟨a,ha,ha,rfl⟩
    rintro x ⟨xc,xu⟩
    refine ⟨xu,(m xu).eq_or_lt.resolve_right ?_⟩
    intro ht
    have b := c x xu _ ht
    rw [h.1.nhdsWithin_eq xu] at b
    obtain ⟨y,hy,ye⟩ := mem_closure_iff_nhds.mp xc _ b
    exact (show f y < f a from hy).ne ye.2
  exact fun _ hz => (s hz).2

theorem proposition_2_4_4 {U : Set ℂ} {f : ℂ → EReal} {a : ℂ}
    (h : Chapter00.p006_l08 U) (hf : p078_l30 U f) (ha : a ∈ U) (m : IsMaxOn f U a) :
    EqOn f (fun _ => f a) U := by
  apply constant_of_local h hf.2.1 ha m
  intro x hx e
  obtain ⟨r,hr,s⟩ := Metric.isOpen_iff.mp h.1 x hx
  filter_upwards [ball_mem_nhds x hr] with y hy
  exact plateau h.1 hf hx (fun z hz => (m hz).trans_eq e.symm)
    ((closedBall_subset_ball (mem_ball.mp hy)).trans s)
abbrev SubharmonicMaximum := @proposition_2_4_4

theorem exercise_2_4_21 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : Set E} {f : E → EReal} {a : E}
    (h : Chapter00.p006_l08 U) (hf : p084_l03 U f) (ha : a ∈ U) (m : IsMaxOn f U a) :
    EqOn f (fun _ => f a) U := by
  apply constant_of_local h hf.2.1 ha m
  intro x hx e
  obtain ⟨r,hr,s⟩ := Metric.isOpen_iff.mp h.1 x hx
  filter_upwards [ball_mem_nhds x hr] with y hy
  let g := line x (y-x)
  have a0 : g 0 = x := by simp [g,line]
  have a1 : g 1 = y := by simp [g,line]
  have p : 0 ∈ g ⁻¹' U := by simpa [a0] using hx
  have t : IsMaxOn (f ∘ g) (g ⁻¹' U) 0 := fun z hz =>
    (m hz).trans_eq (by change f a = f (g 0); rw [a0,e])
  have i : closedBall 0 (dist (1 : ℂ) 0) ⊆ g ⁻¹' U := by
    intro z hz
    apply s
    have b : ‖z‖ ≤ 1 := by simpa using hz
    unfold g; rw [mem_ball,dist_eq_norm,line,add_sub_cancel_left,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) b).trans_lt
      (by simpa [dist_eq_norm] using mem_ball.mp hy)
  simpa only [Function.comp_apply,line,zero_smul,one_smul,add_zero,add_sub_cancel] using
    plateau (h.1.preimage (line_diff x (y-x)).continuous) (hf.2.2 x (y-x)) p t i
abbrev PlurisubharmonicMaximum := @exercise_2_4_21

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
