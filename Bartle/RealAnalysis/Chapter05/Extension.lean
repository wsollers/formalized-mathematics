import Bartle.RealAnalysis.Chapter05.Uniform
import Bartle.RealAnalysis.Chapter03.Cauchy
import Mathlib.Topology.ExtendFrom

namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Filter Topology Chapter03 Chapter04 Real
variable {A : Set ℝ} {a b K : ℝ} {f : ℝ → ℝ} {u v : SeqR}

theorem hint_5_4_11 (h : ∀ x ∈ Icc (0:ℝ) 1, |√x| ≤ K*|x|) (n : ℕ) (hn : 1 ≤ n) : (n:ℝ) ≤ K := by
  have m : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have t : 1/(n:ℝ) ≤ 1 := one_div_le_one_div_of_le zero_lt_one m |>.trans (by norm_num)
  have e := h ((1/(n:ℝ))^2) ⟨sq_nonneg _,pow_le_one₀ (by positivity) t⟩
  rw [sqrt_sq (by positivity),abs_of_pos (by positivity),abs_of_pos (by positivity)] at e
  field_simp at e
  linarith
theorem exercise_5_4_11 : (¬ ∃ K : ℝ, ∀ x ∈ Icc (0:ℝ) 1, |√x| ≤ K*|x|) ∧
    UniformContinuousOn sqrt (Icc 0 1) ∧ ¬ Lip sqrt (Icc 0 1) := by
  have e : ¬ ∃ K : ℝ, ∀ x ∈ Icc (0:ℝ) 1, |√x| ≤ K*|x| := by
    rintro ⟨K,H⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (max K 1)
    obtain ⟨r,s⟩ := max_lt_iff.mp hn
    exact r.not_ge (hint_5_4_11 H n (by exact_mod_cast s.le))
  refine ⟨e,theorem_5_4_3 continuous_sqrt.continuousOn,?_⟩
  rintro ⟨K,_,H⟩
  exact e ⟨K,fun x hx => by simpa using H x hx 0 (by norm_num)⟩
theorem example_5_4_6_b : UniformContinuousOn sqrt (Icc 0 2) ∧ ¬ Lip sqrt (Icc 0 2) := by
  refine ⟨theorem_5_4_3 continuous_sqrt.continuousOn,?_⟩
  rintro ⟨K,h,H⟩
  have s : Icc (0:ℝ) 1 ⊆ Icc 0 2 := Icc_subset_Icc le_rfl (by norm_num)
  exact exercise_5_4_11.2.2 ⟨K,h,fun x hx y hy => H x (s hx) y (s hy)⟩

theorem p151_l55 (p : UniformContinuousOn f (Icc 0 (a+1))) (q : UniformContinuousOn f (Ici a)) :
    UniformContinuousOn f (Ici 0) := by
  apply definition_5_4_1.mpr
  intro ε he
  obtain ⟨d,hd,D⟩ := definition_5_4_1.mp p ε he
  obtain ⟨r,hr,R⟩ := definition_5_4_1.mp q ε he
  refine ⟨min 1 (min d r),by positivity,fun x hx y hy h => ?_⟩
  obtain ⟨l,m,n⟩ := (by simpa [lt_min_iff] using h :
    |x-y| < 1 ∧ |x-y| < d ∧ |x-y| < r)
  rw [abs_lt] at l
  by_cases H : a ≤ x ∧ a ≤ y
  · exact R x H.1 y H.2 n
  exact D x ⟨hx,by grind⟩ y ⟨hy,by grind⟩ m
theorem exercise_5_4_12 (_ : 0 < a) (p : ContinuousOn f (Ici 0)) (q : UniformContinuousOn f (Ici a)) :
    UniformContinuousOn f (Ici 0) := p151_l55 (theorem_5_4_3 (p.mono Icc_subset_Ici_self)) q
theorem p151_l48 (x : ℝ) (hx : 1 ≤ x) (y : ℝ) (hy : 1 ≤ y) :
    |√x-√y| = |x-y|/(√x+√y) ∧ |√x-√y| ≤ 1/2*|x-y| := by
  have u : 1 ≤ √x := by simpa using sqrt_le_sqrt hx
  have v : 1 ≤ √y := by simpa using sqrt_le_sqrt hy
  have h : 0 < √x+√y := by linarith
  have e : √x-√y = (x-y)/(√x+√y) := (eq_div_iff h.ne').mpr (by
    nlinarith [sq_sqrt (zero_le_one.trans hx),sq_sqrt (zero_le_one.trans hy)])
  rw [e,abs_div,abs_of_pos h,div_le_iff₀ h]
  exact ⟨rfl,by nlinarith [mul_nonneg (abs_nonneg (x-y)) (show 0 ≤ √x+√y-2 by linarith)]⟩
theorem example_5_4_6_c : Lip sqrt (Ici 1) ∧ UniformContinuousOn sqrt (Ici 1) ∧
    UniformContinuousOn sqrt (Ici 0) := by
  have l : Lip sqrt (Ici 1) := ⟨1/2,by norm_num,fun x hx y hy => (p151_l48 x hx y hy).2⟩
  exact ⟨l,theorem_5_4_5 l,exercise_5_4_12 zero_lt_one continuous_sqrt.continuousOn (theorem_5_4_5 l)⟩

theorem theorem_5_4_7 (p : UniformContinuousOn f A) (i : ∀ n ≥ 1, u n ∈ A) (t : CauchySeq u) :
    CauchySeq (f ∘ u) := by
  apply definition_3_5_1.mpr
  intro ε he
  obtain ⟨d,hd,D⟩ := definition_5_4_1.mp p ε he
  obtain ⟨N,H⟩ := definition_3_5_1.mp t d hd
  exact ⟨max N 1,fun m hm n hn => D _ (i m (by omega)) _ (i n (by omega)) (H m (by omega) n (by omega))⟩
theorem p152_l18_counterexample : reciprocal 1 = 1 ∧ reciprocal 1 ∉ Ioo (0:ℝ) 1 := by norm_num [reciprocal]
theorem p152_l18_corrected :
    let v := fun n : ℕ => reciprocal (n+1)
    (∀ n ≥ 1, v n ∈ Ioo (0:ℝ) 1) ∧ CauchySeq v ∧ ¬ CauchySeq (recip ∘ v) := by
  refine ⟨fun n hn => ⟨(reciprocalPath.2 _ (by omega : 1 ≤ n+1)).1,?_⟩,
    (example_3_1_6_a.comp (tendsto_add_atTop_nat 1)).cauchySeq,p093_l36.mpr ⟨1,zero_lt_one,
      fun n => ⟨n,le_rfl,n+1,by omega,?_⟩⟩⟩
  · change 1/((n+1:ℕ):ℝ) < 1
    rw [div_lt_iff₀ (by positivity)]; push_cast; linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  · simp [recip,p114_l51.2]
theorem p151_l65 : ContinuousOn recip (Ioo 0 1) ∧ ¬ UniformContinuousOn recip (Ioo 0 1) :=
  ⟨exercise_5_3_19.1,fun h => p152_l18_corrected.2.2 (theorem_5_4_7 h
    p152_l18_corrected.1 p152_l18_corrected.2.1)⟩

theorem p152_l32 (p : UniformContinuousOn f A) (i : ∀ n ≥ 1, u n ∈ A) (j : ∀ n ≥ 1, v n ∈ A)
    (e : Lim (u-v) 0) (h : Lim (f ∘ v) b) :
    Lim ((f ∘ u)-(f ∘ v)) 0 ∧ Lim (f ∘ u) b := by
  have t : Lim ((f ∘ u)-(f ∘ v)) 0 := by
    apply p108_l47.mpr
    intro ε he
    obtain ⟨d,hd,D⟩ := definition_5_4_1.mp p ε he
    filter_upwards [eventually_ge_atTop 1,p108_l47.mp e d hd] with n hn w
    simpa using D _ (i n hn) _ (j n hn) (by simpa using w)
  exact ⟨t,by simpa [Lim,Function.comp_def,Pi.sub_def] using t.add h⟩

theorem p152_l27 (p : UniformContinuousOn f A) (h : a ∈ closure A) :
    ∃ L, Tendsto f (𝓝[A] a) (𝓝 L) ∧ ∀ u : SeqR, (∀ n ≥ 1, u n ∈ A) → Lim u a → Lim (f ∘ u) L := by
  obtain ⟨v,hv,t⟩ := mem_closure_iff_seq_limit.mp h
  obtain ⟨L,q⟩ := theorem_3_5_5.mpr (theorem_5_4_7 p (fun n _ => hv n) t.cauchySeq)
  have T : Tendsto f (𝓝[A] a) (𝓝 L) := by
    apply Metric.tendsto_nhdsWithin_nhds.mpr
    intro ε he
    obtain ⟨d,hd,D⟩ := Metric.uniformContinuousOn_iff.mp p (ε/2) (half_pos he)
    obtain ⟨n,l,r⟩ := ((Metric.tendsto_nhds.mp t _ (half_pos hd)).and
      (Metric.tendsto_nhds.mp q _ (half_pos he))).exists
    change dist (f (v n)) L < ε/2 at r
    refine ⟨d/2,half_pos hd,fun x hx k => ?_⟩
    have s := D x hx _ (hv n) (by linarith [dist_triangle_right x (v n) a])
    linarith [dist_triangle (f x) (f (v n)) L]
  exact ⟨L,T,fun u i t => T.comp (tendsto_nhdsWithin_iff.mpr ⟨t,(eventually_ge_atTop 1).mono i⟩)⟩

theorem extendClosure (p : UniformContinuousOn f A) : ContinuousOn (extendFrom A f) (closure A) :=
  continuousOn_extendFrom Subset.rfl fun _ h => (p152_l27 p h).imp fun _ t => t.1
theorem theorem_5_4_8 (l : a < b) : UniformContinuousOn f (Ioo a b) ↔
    ∃ F : ℝ → ℝ, EqOn F f (Ioo a b) ∧ ContinuousOn F (Icc a b) := by
  constructor
  · intro p
    exact ⟨_,fun x hx => extendFrom_extends p.continuousOn x hx,
      by simpa [closure_Ioo l.ne] using extendClosure p⟩
  · rintro ⟨F,e,p⟩
    apply definition_5_4_1.mpr
    intro ε he
    obtain ⟨d,hd,H⟩ := definition_5_4_1.mp (theorem_5_4_3 p) ε he
    exact ⟨d,hd,fun x hx y hy t => by
      rw [← e hx,← e hy]; exact H _ (Ioo_subset_Icc_self hx) _ (Ioo_subset_Icc_self hy) t⟩

theorem p152_l43 (hb : 0 < b) : ¬ UniformContinuousOn waves (Ioc 0 b) ∧
    UniformContinuousOn (fun x => x*waves x) (Ioc 0 b) := by
  constructor
  · intro p
    obtain ⟨L,t,_⟩ := p152_l27 p (by rw [closure_Ioc hb.ne]; exact left_mem_Icc.mpr hb.le)
    have H (u : SeqR) (q : PathTo (Ioi 0) 0 u) : Lim (waves ∘ u) L :=
      t.comp (tendsto_nhdsWithin_iff.mpr ⟨q.1,((eventually_ge_atTop 1).and
        (q.1.eventually (gt_mem_nhds hb))).mono fun n hn => ⟨(q.2 n hn.1).1,hn.2.le⟩⟩)
    have e : L = 0 := tendsto_nhds_unique (H _ p115_l40.1) (constImage fun n _ => p115_l40.2 n)
    have r : L = 1 := tendsto_nhds_unique (H _ p115_l42.1) (constImage fun n _ => p115_l42.2 n)
    linarith
  · apply UniformContinuousOn.mono _ Ioc_subset_Icc_self
    apply theorem_5_4_3
    intro x hx
    by_cases e : x = 0
    · subst x; exact example_5_1_8_b.continuousWithinAt
    · exact continuousWithinAt_id.mul (continuous_sin.continuousAt.comp_continuousWithinAt (continuousWithinAt_const.div continuousWithinAt_id e))

theorem exercise_5_4_10 (p : UniformContinuousOn f A) (h : Bornology.IsBounded A) : Bounded f A := by
  obtain ⟨M,hm,H⟩ := (p142_l59_corrected isClosed_closure h.closure (extendClosure p)).1
  exact ⟨M,hm,fun x hx => by rw [← extendFrom_extends p.continuousOn x hx]; exact H x (subset_closure hx)⟩

abbrev CoalescingImages := @p152_l32
abbrev RootSlopes := @hint_5_4_11
abbrev RootNotLipschitz := @exercise_5_4_11
abbrev UniformWithoutSlope := @example_5_4_6_b
abbrev OverlapModulus := @p151_l55
abbrev UniformTail := @exercise_5_4_12
abbrev RootTailEstimate := @p151_l48
abbrev RootRay := @example_5_4_6_c
abbrev PreserveCauchy := @theorem_5_4_7
abbrev FirstReciprocalExcluded := @p152_l18_counterexample
abbrev InteriorReciprocals := @p152_l18_corrected
abbrev OpenUnitFailure := @p151_l65
abbrev CommonEndpointLimit := @p152_l27
abbrev ContinuousExtension := @theorem_5_4_8
abbrev WavesAtBoundary := @p152_l43
abbrev BoundedUniformImage := @exercise_5_4_10

end
end Bartle.RealAnalysis.Chapter05
