import Bartle.RealAnalysis.Chapter08.Interchange
import Bartle.RealAnalysis.Chapter05.FinePartitions
import Bartle.RealAnalysis.Chapter07.Discontinuities

namespace Bartle.RealAnalysis.Chapter08
noncomputable section
open Set Filter Topology Chapter03 Chapter05 Chapter07
variable {A : Set ℝ} {F : Family} {f : ℝ → ℝ} {a b x : ℝ}

def Decreasing (F : Family) (A : Set ℝ) :=
  ∀ m ≥ 1, ∀ n ≥ m, ∀ x ∈ A, F n x ≤ F m x

theorem p250_l19 (l : a < b) (C : ∀ n ≥ 1, ContinuousOn (F n) (Icc a b))
    (c : ContinuousOn f (Icc a b)) (h : Pointwise F f (Icc a b))
    {ε : ℝ} (p : 0 < ε) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ x ∈ Icc a b, ∃ k ∈ Icc 1 K, |F k x-f x| < ε := by
  have H (t) (ht : t ∈ Icc a b) : ∃ k : ℕ, 1 ≤ k ∧ ∃ d > 0,
      ∀ x ∈ Icc a b, |x-t| ≤ d → |F k x-f x| < ε := by
    obtain ⟨k,q,r⟩ := lemma_8_1_3.mp h (ε/2) (by positivity) t ht
    obtain ⟨d,u,v⟩ := (definition_5_1_1 ht).mp (((C k q).sub c) t ht) (ε/2) (by positivity)
    refine ⟨k,q,d/2,by positivity,fun x hx w => ?_⟩
    have z := abs_lt.mp (v x hx (by linarith))
    simp only [Pi.sub_apply] at z
    have y := abs_lt.mp (r k le_rfl)
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  choose! k q δ d r using H
  obtain ⟨P,u,v⟩ := theorem_5_5_5 l d
  classical
  refine ⟨max 1 (P.toFinset.sup fun i => k i.tag),le_max_left _ _,fun x hx => ?_⟩
  obtain ⟨i,hi,_,w⟩ := lemma_5_5_3 u v hx
  have z := tagIn u hi
  exact ⟨k i.tag,⟨q _ z,(Finset.le_sup (f := fun j : Panel => k j.tag)
    (List.mem_toFinset.mpr hi)).trans (le_max_right _ _)⟩,r _ z x hx w⟩
abbrev FineTagsForDini := @p250_l19

theorem theorem_8_2_6 (C : ∀ n ≥ 1, ContinuousOn (F n) (Icc a b))
    (c : ContinuousOn f (Icc a b)) (h : Pointwise F f (Icc a b))
    (m : Decreasing F (Icc a b) ∨ Decreasing (fun n x => -F n x) (Icc a b)) :
    UniformLimit F f (Icc a b) := by
  apply p241_l60.mpr
  intro ε p
  by_cases l : a < b
  · obtain ⟨K,q,r⟩ := p250_l19 l C c h p
    refine ⟨K,q,fun n hn x hx => ?_⟩
    obtain ⟨k,⟨u,v⟩,w⟩ := r x hx
    have y := abs_lt.mp w
    rcases m with m|m
    · have z : f x ≤ F n x := le_of_tendsto (h x hx)
        ((eventually_ge_atTop n).mono fun i hi => m n (q.trans hn) i hi x hx)
      rw [abs_of_nonneg (sub_nonneg.mpr z)]
      linarith [m k u n (v.trans hn) x hx]
    have z : F n x ≤ f x := ge_of_tendsto (h x hx)
      ((eventually_ge_atTop n).mono fun i hi => neg_le_neg_iff.mp (m n (q.trans hn) i hi x hx))
    rw [abs_of_nonpos (sub_nonpos.mpr z)]
    linarith [m k u n (v.trans hn) x hx]
  rcases (le_of_not_gt l).eq_or_lt with rfl|e
  · obtain ⟨k,q,r⟩ := lemma_8_1_3.mp h ε p _ (left_mem_Icc.mpr le_rfl)
    exact ⟨k,q,fun n hn x hx => by
      have t := le_antisymm hx.2 hx.1
      rw [t]; exact r n hn⟩
  exact ⟨1,le_rfl,fun _ _ _ hx => (e.not_ge (hx.1.trans hx.2)).elim⟩
abbrev DiniOnClosedInterval := @theorem_8_2_6

lemma leftJump (z : ∀ x ∈ Ioo (0:ℝ) 1, f x = 0) (p : f 1 ≠ 0)
    (s : Ioo 0 1 ⊆ A) : ¬ ContinuousWithinAt f A 1 := by
  intro h
  have t : Tendsto f (𝓝[<] 1) (𝓝 0) := tendsto_const_nhds.congr'
    (by filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
          (Ioi_mem_nhds zero_lt_one)] with x hx hx'; exact (z x ⟨hx',hx⟩).symm)
  have u : 𝓝[<] (1:ℝ) ≤ 𝓝[A] 1 := le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds zero_lt_one)] with x hx hx'; exact s ⟨hx',hx⟩))
  exact p (tendsto_nhds_unique (h.mono_left u) t)

lemma originJump (z : ∀ x ∈ Ioo (0:ℝ) a, f x = b) (p : f 0 ≠ b) (q : 0 < a)
    (s : Ioo 0 a ⊆ A) : ¬ ContinuousWithinAt f A 0 := by
  intro h
  have e : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo 0 a := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds q)] with x hx hx'; exact ⟨hx,hx'⟩
  have u : 𝓝[>] (0:ℝ) ≤ 𝓝[A] 0 := le_inf nhdsWithin_le_nhds
    (le_principal_iff.mpr (e.mono fun _ i => s i))
  exact p (tendsto_nhds_unique (h.mono_left u)
    (tendsto_const_nhds.congr' (e.mono fun x i => (z x i).symm)))

theorem example_8_2_1_a : (∀ n, ContinuousOn (powers n) (Icc 0 1)) ∧
    Pointwise powers tip (Icc 0 1) ∧ ¬ ContinuousWithinAt tip (Icc 0 1) 1 ∧
    ¬ UniformLimit powers tip (Icc 0 1) :=
  ⟨fun n => by unfold powers; fun_prop,fun x hx =>
    example_8_1_2_b.1 x ⟨by linarith [hx.1],hx.2⟩,
    leftJump (fun x h => if_neg h.2.ne) (by simp [tip]) Ioo_subset_Icc_self,example_8_1_9_b.2⟩
abbrev PowerLimitEndpointJump := @example_8_2_1_a

theorem example_8_2_1_b : (∀ n, ContDiff ℝ 1 (powers n)) ∧
    ¬ DifferentiableWithinAt ℝ tip (Icc 0 1) 1 :=
  ⟨fun n => by unfold powers; fun_prop,fun d => example_8_2_1_a.2.2.1 d.continuousWithinAt⟩
abbrev SmoothPowersSingularLimit := @example_8_2_1_b

theorem p246_l38 :
    (∀ n, Continuous (fun x => Real.cos (Real.pi*x)^(2*n))) ∧
    ∃ f, Pointwise (fun n x => Real.cos (Real.pi*x)^(2*n)) f univ ∧
      ∀ z : ℤ, ¬ ContinuousAt f z := by
  classical
  let g (x : ℝ) : ℝ := if ∃ k : ℤ, x = k then 1 else 0
  refine ⟨fun n => by fun_prop,g,fun x _ => exercise_8_1_10 x,fun z h => ?_⟩
  have ht : ContinuousWithinAt (fun t => g (z+t)) univ 0 := by
    apply ContinuousAt.continuousWithinAt
    exact (show ContinuousAt g (z+(0:ℝ)) by simpa using h).comp (by fun_prop)
  apply originJump (a := 1) (b := 0) _ _ one_pos (subset_univ _) ht
  · intro x hx
    apply if_neg
    rintro ⟨k,e⟩
    have l : (z:ℝ) < k := by linarith [hx.1]
    have r : (k:ℝ) < z+1 := by linarith [hx.2]
    have : z < k := by exact_mod_cast l
    have : k < z+1 := by exact_mod_cast r
    omega
  · simp [g]
abbrev InfinitelyManyLimitJumps := @p246_l38

theorem exercise_8_2_1 :
    let F : Family := fun n x => ratio (x^n)
    Pointwise F threshold (Icc 0 2) ∧ ¬ ContinuousOn threshold (Icc 0 2) ∧
      ¬ UniformLimit F threshold (Icc 0 2) := by
  have t : ¬ ContinuousOn threshold (Icc 0 2) := fun c =>
    leftJump (A := Icc (0:ℝ) 2) (fun x hx => if_pos hx.2) (by norm_num [threshold])
      (fun x hx => ⟨hx.1.le,by linarith [hx.2]⟩) (c 1 (by norm_num))
  refine ⟨fun x hx => exercise_8_1_4 x hx.1,t,fun h => t (theorem_8_2_2 ?_ h)⟩
  intro n _
  exact (continuousOn_id.pow n).div (continuousOn_const.add (continuousOn_id.pow n))
    (fun x hx => (add_pos_of_pos_of_nonneg one_pos (pow_nonneg hx.1 _)).ne')
abbrev DiscontinuousThresholdTest := @exercise_8_2_1

theorem exercise_8_2_3 :
    let D : Family := fun n x => dirichlet x/n
    (∀ n ≥ 1, ∀ x ∈ Icc (0:ℝ) 1, ¬ ContinuousWithinAt (D n) (Icc 0 1) x) ∧
    UniformLimit D (fun _ => 0) (Icc 0 1) ∧ Continuous (fun _ : ℝ => (0:ℝ)) := by
  refine ⟨fun n p x hx h => example_7_3_13_d.1 x hx ?_,majorize example_3_1_6_a ?_,continuous_const⟩
  · convert h.mul_const (n:ℝ) using 1
    ext t; rw [div_mul_cancel₀ _ (by positivity)]
  exact Eventually.of_forall fun n x _ => by
    change |dirichlet x / (n:ℝ) - 0| ≤ 1/n
    simp only [sub_zero,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    exact div_le_div_of_nonneg_right (by unfold dirichlet Chapter05.splitRat; split <;> norm_num)
      (Nat.cast_nonneg n)
abbrev VanishingDirichletCopies := @exercise_8_2_3

theorem hint_8_2_4 (F : Family) (f : ℝ → ℝ) (n : ℕ) (x a : ℝ) :
    |F n x-f a| ≤ |F n x-f x|+|f x-f a| := abs_sub_le _ _ _
abbrev DiagonalTriangle := @hint_8_2_4

theorem exercise_8_2_4 (C : ∀ n ≥ 1, ContinuousOn (F n) A) (h : UniformLimit F f A)
    (u : SeqR) (v : ∀ n ≥ 1, u n ∈ A) (l : Lim u a) (w : a ∈ A) :
    Lim (fun n => F n (u n)) (f a) := by
  have t := (theorem_8_2_2 C h a w).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨l,(eventually_ge_atTop 1).mono v⟩)
  apply definition_3_1_3.mpr
  intro ε p
  obtain ⟨i,q,r⟩ := p241_l60.mp h (ε/2) (by positivity)
  obtain ⟨j,_,s⟩ := definition_3_1_3.mp t (ε/2) (by positivity)
  refine ⟨max i j,q.trans (le_max_left _ _),fun n hn => ?_⟩
  obtain ⟨k,m⟩ := max_le_iff.mp hn
  exact (hint_8_2_4 F f n (u n) a).trans_lt
    ((add_lt_add (r n k _ (v n (q.trans k))) (s n m)).trans_eq (add_halves ε))
abbrev MovingArgumentLimit := @exercise_8_2_4

theorem exercise_8_2_5 (h : UniformContinuous f) :
    UniformLimit (fun n x => f (x+1/n)) f univ := h.comp_tendstoUniformlyOn exercise_8_1_22.1
abbrev UniformSmallTranslations := @exercise_8_2_5

theorem exercise_8_2_6 :
    let F : Family := fun n x => 1/(1+x)^n
    Pointwise F origin (Icc 0 1) ∧ ¬ UniformLimit F origin (Icc 0 1) := by
  constructor
  · intro x hx
    rcases hx.1.eq_or_lt with h|h
    · subst x; change Tendsto (fun n : ℕ => 1/(1+(0:ℝ))^n) atTop (𝓝 (origin 0)); simp [origin]
    simpa [origin,h.ne',one_div,inv_pow,Lim,p239_l35] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1+x)⁻¹ by positivity)
        (inv_lt_one_of_one_lt₀ (by linarith)))
  intro h
  have C := theorem_8_2_2 (fun n _ => continuousOn_const.div
    ((continuousOn_const.add continuousOn_id).pow n)
    (fun x hx => pow_ne_zero n (by dsimp; linarith [hx.1]))) h
  exact originJump (fun x hx => if_neg hx.1.ne') (by simp [origin]) one_pos
    Ioo_subset_Icc_self (C 0 (by simp))
abbrev ReciprocalPowerSpike := @exercise_8_2_6

theorem exercise_8_2_7 (h : UniformLimit F f A) (b : ∀ n ≥ 1, B (F n) A) :
    B f A ∧ ∃ M > 0, ∀ n ≥ 1, ∀ x ∈ A, |F n x| ≤ M := by
  obtain ⟨M,p,t,r⟩ := hint_8_2_7 h b
  exact ⟨⟨M,p,t⟩,M,p,r⟩
abbrev BoundOnUniformLimit := @exercise_8_2_7

theorem p384_l43_counterexample : ∃ u : SeqR, Lim u 1 ∧ (∀ n ≥ 1, |u n-1| < 1) ∧
    |u 1|+1 < |u 2| := by
  refine ⟨fun n => if n = 1 then 1/4 else if n = 2 then 7/4 else 1,?_,?_,by norm_num⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 2] with n hn
    simp [show n ≠ 1 by omega,hn.ne']
  intro n _
  dsimp only
  split_ifs <;> norm_num
abbrev UnitTailRadiusIsNotDiameter := @p384_l43_counterexample

theorem p384_l43_corrected (h : UniformLimit F f A) :
    ∃ k ≥ 1, ∀ n ≥ k, ∀ x ∈ A, |F n x| ≤ |F k x|+1 := by
  obtain ⟨k,p,r⟩ := p244_l21.mp ⟨f,h⟩ 1 one_pos
  exact ⟨k,p,fun n hn x hx => by
    linarith [abs_sub_abs_le_abs_sub (F n x) (F k x),r n hn k le_rfl x hx]⟩
abbrev UnitDiameterTailBound := @p384_l43_corrected

theorem exercise_8_2_17 :
    let H : Family := fun n => elementary (Ioo 0 (1/n))
    Decreasing H (Icc 0 1) ∧ (∀ n ≥ 1, ¬ ContinuousWithinAt (H n) (Icc 0 1) 0) ∧
      Pointwise H (fun _ => 0) (Icc 0 1) ∧ Continuous (fun _ : ℝ => (0:ℝ)) ∧
      ¬ UniformLimit H (fun _ => 0) (Icc 0 1) := by
  have z (n : ℕ) (p : 1 ≤ n) : 1/(n:ℝ) ≤ 1 := by
    rw [div_le_iff₀ (by positivity),one_mul]; exact_mod_cast p
  refine ⟨?_,?_,?_,continuous_const,moving one_pos (fun n => (1/(n:ℝ))/2) ?_⟩
  · intro m p n q x _
    have h : 1/(n:ℝ) ≤ 1/m := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast q)
    simp only [elementary,indicator,mem_Ioo]
    split_ifs <;> grind
  · intro n p
    exact originJump (a := 1/(n:ℝ)) (b := 1) (fun x hx => indicator_of_mem hx _)
      (by simp [elementary]) (by positivity) (fun x hx => ⟨hx.1.le,hx.2.le.trans (z n p)⟩)
  · intro x hx
    rcases hx.1.eq_or_lt with h|h
    · subst x; change Tendsto (fun n : ℕ => elementary (Ioo 0 (1/(n:ℝ))) 0) atTop (𝓝 0); simp [elementary]
    apply tendsto_const_nhds.congr'
    filter_upwards [example_3_1_6_a.eventually (gt_mem_nhds h)] with n hn
    exact (indicator_of_notMem (show x ∉ Ioo (0:ℝ) (1/n) from fun t => hn.not_ge t.2.le) _).symm
  intro n hn
  have t : 0 < 1/(n:ℝ) := by positivity
  have i : (1/(n:ℝ))/2 ∈ Ioo (0:ℝ) (1/n) := ⟨by positivity,by linarith⟩
  exact ⟨⟨i.1.le,i.2.le.trans (z n hn)⟩,by simp only [elementary,indicator_of_mem i,sub_zero,abs_one,le_refl]⟩
abbrev DiniWithoutTermContinuity := @exercise_8_2_17

theorem exercise_8_2_18 : Decreasing powers (Icc 0 1) ∧
    (∀ n, ContinuousOn (powers n) (Icc 0 1)) ∧ Pointwise powers tip (Icc 0 1) ∧
    ¬ ContinuousWithinAt tip (Icc 0 1) 1 ∧ ¬ UniformLimit powers tip (Icc 0 1) :=
  ⟨fun _ _ _ h _ hx => pow_le_pow_of_le_one hx.1 hx.2 h,example_8_2_1_a⟩
abbrev DiniWithoutLimitContinuity := @exercise_8_2_18

theorem exercise_8_2_19 :
    let F : Family := fun n x => x/n
    Decreasing F (Ici 0) ∧ (∀ n, ContinuousOn (F n) (Ici 0)) ∧
    Pointwise F (fun _ => 0) (Ici 0) ∧ Continuous (fun _ : ℝ => (0:ℝ)) ∧
    ¬ UniformLimit F (fun _ => 0) (Ici 0) :=
  ⟨fun m p n h x hx => div_le_div_of_nonneg_left hx (by positivity) (by exact_mod_cast h),
    fun n => by fun_prop,fun x _ => exercise_3_1_4 x,continuous_const,
    moving one_pos (fun n => n) fun n p => ⟨mem_Ici.mpr (Nat.cast_nonneg _),by simp [show n ≠ 0 by omega]⟩⟩
abbrev DiniWithoutBoundedness := @exercise_8_2_19

theorem exercise_8_2_20 : Decreasing powers (Ico 0 1) ∧
    (∀ n, ContinuousOn (powers n) (Ico 0 1)) ∧ Pointwise powers (fun _ => 0) (Ico 0 1) ∧
    Continuous (fun _ : ℝ => (0:ℝ)) ∧ ¬ UniformLimit powers (fun _ => 0) (Ico 0 1) := by
  refine ⟨fun m p n q x hx => exercise_8_2_18.1 m p n q x (Ico_subset_Icc_self hx),
    fun n => by unfold powers; fun_prop,fun x hx => tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 hx.2,
    continuous_const,moving (show (0:ℝ) < 1/2 by norm_num) halfRoot fun n p => ?_⟩
  obtain ⟨h,q,_⟩ := halfRoot_spec n p
  exact ⟨⟨h.1.le,h.2⟩,by norm_num [powers,q]⟩
abbrev DiniWithoutClosedness := @exercise_8_2_20

end
end Bartle.RealAnalysis.Chapter08
