import Bartle.RealAnalysis.Chapter06.MeanValue

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Set Filter Topology Real Chapter04 Chapter05
variable {f g D : ℝ → ℝ} {a b c d : ℝ}

theorem exercise_6_2_8 (C : ContinuousOn f (Icc a b)) (h : Slopes f D a b)
    (t : Tendsto D (𝓝[>] a) (𝓝 d)) : HasDerivWithinAt f d (Icc a b) a := by
  rw [p170_l39,radius]
  intro ε p
  obtain ⟨δ,u,H⟩ := Metric.tendsto_nhdsWithin_nhds.mp t ε p
  refine ⟨δ,u,fun x hx z l => ?_⟩
  have v := lt_of_le_of_ne hx.1 z.symm
  obtain ⟨y,hy,e⟩ := exists_hasDerivAt_eq_slope f D v (C.mono (Icc_subset_Icc le_rfl hx.2))
    (fun y hy => h y ⟨hy.1,hy.2.trans_le hx.2⟩)
  rw [← e,← Real.dist_eq]
  apply H hy.1
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hy.1)]
  linarith [le_abs_self (x-a),hy.2]

theorem tailMean (h : ∀ x > 0, HasDerivAt f (D x) x) (p : 0 < a) (l : a < b) :
    ∃ z ∈ Ioo a b, D z = (f b-f a)/(b-a) :=
  exists_hasDerivAt_eq_slope f D l
    (fun x hx => (h _ (p.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => h _ (p.trans hx.1))

theorem exercise_6_2_16_a (h : ∀ x > 0, HasDerivAt f (D x) x)
    (t : Tendsto D atTop (𝓝 b)) (p : 0 < c) :
    Tendsto (fun x => (f (x+c)-f x)/c) atTop (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨M,H⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp t ε he)
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop M] with x u v
  obtain ⟨z,hz,e⟩ := tailMean h u (show x < x+c by linarith)
  simpa [e] using H z (v.trans hz.1.le)

theorem exercise_6_2_16_b (h : ∀ x > 0, HasDerivAt f (D x) x)
    (t : Tendsto D atTop (𝓝 b)) (u : Tendsto f atTop (𝓝 a)) : b = 0 := by
  have H : Tendsto (fun x : ℝ => x+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_id
  exact tendsto_nhds_unique (exercise_6_2_16_a h t zero_lt_one)
    (by simpa [Function.comp_def] using (u.comp H).sub u)

theorem removeOffset {F : Filter ℝ} (Z : ∀ᶠ x in F, g x ≠ 0)
    (u : ∀ k : ℝ, Tendsto (fun x => k/g x) F (𝓝 0))
    (t : ∀ ε > 0, ∃ c, ∀ᶠ x in F, g x ≠ g c ∧ |(f x-f c)/(g x-g c)-b| < ε) :
    Tendsto (fun x => f x/g x) F (𝓝 b) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨z,h⟩ := t (ε/4) (by positivity)
  have e := Metric.tendsto_nhds.mp (u (f z-b*g z)) (ε/2) (by positivity)
  have v := Metric.tendsto_nhds.mp (u (g z)) 1 zero_lt_one
  filter_upwards [h,e,v,Z] with x hx l r q
  simp only [Real.dist_eq,sub_zero] at l r ⊢
  have k := sub_ne_zero.mpr hx.1
  rw [show f x/g x-b = ((f x-f z)/(g x-g z)-b)*(1-g z/g x)+(f z-b*g z)/g x by field_simp; ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul]
  have R : |1-g z/g x| < 2 := abs_lt.mpr (by constructor <;> linarith [abs_lt.mp r])
  nlinarith [mul_lt_mul_of_pos_right R (show 0 < ε/4 by positivity),
    mul_le_mul_of_nonneg_right hx.2.le (abs_nonneg (1-g z/g x))]

theorem exercise_6_2_16_c (h : ∀ x > 0, HasDerivAt f (D x) x)
    (t : Tendsto D atTop (𝓝 b)) : Tendsto (fun x => f x/x) atTop (𝓝 b) := by
  refine removeOffset (g := id) ((eventually_gt_atTop 0).mono fun _ q => q.ne')
    (fun _ => tendsto_const_nhds.div_atTop tendsto_id) ?_
  intro ε he
  obtain ⟨M,H⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp t ε he)
  let z := max M 1
  refine ⟨z,?_⟩
  filter_upwards [eventually_gt_atTop z] with x hx
  obtain ⟨v,hv,e⟩ := tailMean h (show 0 < z from lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hx
  exact ⟨hx.ne',by simpa [Real.dist_eq,e] using H v ((le_max_left M 1).trans hv.1.le)⟩

theorem exercise_6_2_17 (h : Differentiable ℝ f) (k : Differentiable ℝ g) (z : f 0 = g 0)
    (s : ∀ x ≥ 0, deriv f x ≤ deriv g x) (x : ℝ) (hx : 0 ≤ x) : f x ≤ g x := by
  rcases hx.eq_or_lt with rfl|l
  · exact z.le
  obtain ⟨c,hc,e⟩ := theorem_6_2_4 l (k.continuous.sub h.continuous).continuousOn
    (D := fun t => deriv g t - deriv f t) (fun t _ => (k t).hasDerivAt.sub (h t).hasDerivAt)
  simp only [Pi.sub_apply] at e
  nlinarith [s c hc.1.le]

theorem exercise_6_2_18 (hc : c ∈ Icc a b) (h : HasDerivWithinAt f d (Icc a b) c)
    (ε : ℝ) (he : 0 < ε) : ∃ δ > 0, ∀ x y, 0 < |x-y| → |x-y| < δ →
      a ≤ x → x ≤ c → c ≤ y → y ≤ b → |(f x-f y)/(x-y)-d| < ε := by
  obtain ⟨δ,p,H⟩ := exercise_6_1_17 hc h (half_pos he)
  refine ⟨δ,p,fun x y u v l i j r => ?_⟩
  have t := lt_of_le_of_ne (i.trans j) (p110_l44.mp u)
  rw [abs_of_neg (sub_neg.mpr t)] at v
  have B := H x ⟨l,i.trans hc.2⟩ y ⟨hc.1.trans j,r⟩ (by linarith) i j (by linarith)
  rw [show (f x-f y)/(x-y)-d = (f y-f x-(y-x)*d)/(y-x) by
    rw [← neg_sub (f y),← neg_sub y,neg_div_neg_eq]; field_simp; ring,
    abs_div,abs_of_pos (sub_pos.mpr t),div_lt_iff₀ (sub_pos.mpr t)]
  nlinarith

def exercise_6_2_19_definition (f D : ℝ → ℝ) (I : Set ℝ) :=
  Relative f D I ∧ ∀ ε > 0, ∃ δ > 0, ∀ x ∈ I, ∀ y ∈ I, 0 < |x-y| →
    |x-y| < δ → |(f x-f y)/(x-y)-D x| < ε

theorem exercise_6_2_19 {I : Set ℝ} (h : exercise_6_2_19_definition f D I) : ContinuousOn D I := by
  intro x hx
  rw [definition_5_1_1 hx]
  intro ε p
  obtain ⟨δ,q,H⟩ := h.2 (ε/2) (half_pos p)
  refine ⟨δ,q,fun y hy l => ?_⟩
  by_cases e : x = y
  · simpa [e]
  have u := H y hy x hx (p110_l44.mpr e.symm) l
  have v := H x hx y hy (p110_l44.mpr e) (by rwa [abs_sub_comm])
  rw [← neg_sub (f y),← neg_sub y,neg_div_neg_eq] at v
  rw [abs_lt]; constructor <;> linarith [abs_lt.mp u,abs_lt.mp v]

section
variable (C : ContinuousOn f (Icc 0 2)) (H : Slopes f D 0 2)
    (z : f 0 = 0) (u : f 1 = 1) (v : f 2 = 1)
include C H u
include z in
theorem exercise_6_2_20_a : ∃ x ∈ Ioo (0:ℝ) 1, D x = 1 := by
  obtain ⟨x,h,e⟩ := theorem_6_2_4 zero_lt_one (C.mono (Icc_subset_Icc le_rfl (by norm_num)))
    (D := D) (fun t ht => H t ⟨ht.1,by linarith [ht.2]⟩)
  exact ⟨x,h,by linarith⟩
include v in
theorem exercise_6_2_20_b : ∃ x ∈ Ioo (1:ℝ) 2, D x = 0 := by
  obtain ⟨x,h,e⟩ := theorem_6_2_4 (by norm_num : (1:ℝ) < 2)
    (C.mono (Icc_subset_Icc zero_le_one le_rfl)) (D := D)
    (fun t ht => H t ⟨by linarith [ht.1],ht.2⟩)
  exact ⟨x,h,by linarith⟩
include z v in
theorem exercise_6_2_20_c : ∃ x ∈ Ioo (0:ℝ) 2, D x = 1/3 := by
  obtain ⟨x,⟨a,b⟩,p⟩ := exercise_6_2_20_a C H z u
  obtain ⟨y,⟨c,d⟩,q⟩ := exercise_6_2_20_b C H u v
  obtain ⟨t,h,e⟩ := theorem_6_2_12 (b.trans c).le (D := D)
    (fun t ht => (H t ⟨a.trans_le ht.1,ht.2.trans_lt d⟩).hasDerivWithinAt) (k := 1/3)
    (Or.inr (by rw [p,q]; norm_num))
  exact ⟨t,⟨a.trans h.1,h.2.trans d⟩,e⟩
end

abbrev EndpointDerivativeLimit := @exercise_6_2_8
abbrev FixedWidthLimit := @exercise_6_2_16_a
abbrev LimitForcesFlat := @exercise_6_2_16_b
abbrev AverageGrowth := @exercise_6_2_16_c
abbrev CompareFromOrigin := @exercise_6_2_17
abbrev ShortStraddlingSecants := @exercise_6_2_18
abbrev UniformDerivativeTest := @exercise_6_2_19_definition
abbrev UniformDerivativeContinuity := @exercise_6_2_19
abbrev UnitSlope := @exercise_6_2_20_a
abbrev ZeroSlope := @exercise_6_2_20_b
abbrev ThirdSlope := @exercise_6_2_20_c

end
end Bartle.RealAnalysis.Chapter06
