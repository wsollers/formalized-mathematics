import Abbott.UnderstandingAnalysis.Chapter05.MeanValue

namespace Abbott.UnderstandingAnalysis.Chapter05
open Set Filter Metric
open scoped Topology

variable {f g D G : ℝ → ℝ} {a b c d e L : ℝ} {A B : Set ℝ}

theorem theorem_P169L042 {F : Filter ℝ} (hf : Tendsto f F (𝓝 a)) (ha : a ≠ 0)
    (hg : Tendsto g F (𝓝 0)) (hn : ∀ᶠ x in F, g x ≠ 0) :
    Tendsto (fun x => |f x/g x|) F atTop := by
  have t : Tendsto (fun x => |g x|) F (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hg.abs,hn.mono fun _ h => abs_pos.mpr h⟩
  simpa only [abs_mul,abs_inv,Function.comp_apply,div_eq_mul_inv] using
    hf.abs.pos_mul_atTop (abs_pos.mpr ha) (tendsto_inv_nhdsGT_zero.comp t)
abbrev NonzeroOverZero := @theorem_P169L042

theorem theorem_5_3_8 (h : a < b) (hf : ∀ x ∈ Ioo a b, HasDerivAt f (D x) x)
    (hg : ∀ x ∈ Ioo a b, HasDerivAt g (G x) x) (hn : ∀ x ∈ Ioo a b, G x ≠ 0)
    (hw : Tendsto g (𝓝[>] a) atTop ∨ Tendsto g (𝓝[>] a) atBot)
    (hr : Tendsto (fun x => D x/G x) (𝓝[>] a) (𝓝 L)) :
    Tendsto (fun x => f x/g x) (𝓝[>] a) (𝓝 L) := by
  have hi : Tendsto (fun x => (g x)⁻¹) (𝓝[>] a) (𝓝 0) ∧ ∀ᶠ x in 𝓝[>] a, g x ≠ 0 := by
    rcases hw with u|u
    · exact ⟨tendsto_inv_atTop_zero.comp u,(u.eventually (eventually_gt_atTop 0)).mono fun _ p => p.ne'⟩
    exact ⟨tendsto_inv_atBot_zero.comp u,(u.eventually (eventually_lt_atBot 0)).mono fun _ p => p.ne⟩
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,hd,k⟩ := Metric.tendsto_nhdsWithin_nhds.mp hr (ε/4) (by positivity)
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min h (show a < a+δ by linarith))
  have small : ∀ r : ℝ, Tendsto (fun x => r/g x) (𝓝[>] a) (𝓝 0) :=
    fun r => by simpa [div_eq_mul_inv] using hi.1.const_mul r
  filter_upwards [Ioo_mem_nhdsGT ht,hi.2,(Metric.tendsto_nhds.mp (small (g t)) 1 zero_lt_one),
    Metric.tendsto_nhds.mp (small (f t-L*g t)) (ε/2) (half_pos he)] with x hx hx0 u v
  have s : Icc x t ⊆ Ioo a b := fun y hy =>
    ⟨hx.1.trans_le hy.1,hy.2.trans_lt (lt_min_iff.mp ht').1⟩
  have i : Ioo x t ⊆ Ioo a b := Ioo_subset_Icc_self.trans s
  have kc : ContinuousOn g (Icc x t) := fun y hy => (hg y (s hy)).continuousAt.continuousWithinAt
  have kd := fun y hy => hg y (i hy)
  have kn := fun y hy => hn y (i hy)
  obtain ⟨y,hy,r⟩ := theorem_P169L021 hx.2
    (fun z hz => (hf z (s hz)).continuousAt.continuousWithinAt)
    (fun z hz => hf z (i hz)) kc kd kn
  have m := k (show y ∈ Ioi a from (i hy).1) (by
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr (i hy).1)]; linarith [hy.2,(lt_min_iff.mp ht').2])
  simp only [Real.dist_eq,sub_zero] at u v m ⊢
  have ne := sub_ne_zero.mpr (distinctEnds hx.2 kc kd kn).symm
  rw [show f x/g x-L = (D y/G y-L)*(1-g t/g x)+(f t-L*g t)/g x by rw [r]; field_simp; ring]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul]
  have w : |1-g t/g x| ≤ 2 := abs_le.mpr (by constructor <;> linarith [(abs_lt.mp u).1,(abs_lt.mp u).2])
  linarith [mul_le_mul_of_nonneg_left w (abs_nonneg (D y/G y-L))]
abbrev InfiniteDenominator := @theorem_5_3_8

theorem exercise_5_3_12 (h : ∀ᶠ x in 𝓝 a, HasDerivAt f (D x) x) (k : HasDerivAt D d a) :
    Tendsto (fun t => (f (a+t)-2*f a+f (a-t))/t^2) (𝓝[≠] 0) (𝓝 d) := by
  have p : Tendsto (fun t : ℝ => a+t) (𝓝[≠] 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add
      (show Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds)
  have q : Tendsto (fun t : ℝ => a-t) (𝓝[≠] 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).sub
      (show Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds)
  have c := (h.self_of_nhds).continuousAt.tendsto
  refine theorem_5_3_6 (f := fun t => f (a+t)-2*f a+f (a-t)) (g := fun t => t^2)
    (D := fun t => D (a+t)-D (a-t)) (G := fun t => 2*t) ?_ ?_ ?_ ?_ ?_ (exercise_5_2_6_b k)
  · filter_upwards [p.eventually h,q.eventually h] with t ht hu
    convert! (((ht.comp t ((hasDerivAt_id' t).const_add a)).sub_const (2*f a)).add
      (hu.comp t ((hasDerivAt_id' t).const_sub a))) using 1
    ring
  · exact Eventually.of_forall fun t => by simpa using hasDerivAt_pow 2 t
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero two_ne_zero ht
  · convert! ((c.comp p).sub_const (2*f a)).add (c.comp q) using 2
    ring
  · simpa using (show Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) from nhdsWithin_le_nhds).pow 2
abbrev SymmetricSecondDifference := @exercise_5_3_12

end Abbott.UnderstandingAnalysis.Chapter05
