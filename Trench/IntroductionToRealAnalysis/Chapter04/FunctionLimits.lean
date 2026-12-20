import Trench.IntroductionToRealAnalysis.Chapter04.Uniform

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Set Filter Real Lebl.BasicAnalysis1.Chapter02 Lebl.BasicAnalysis1.Chapter06
open scoped Topology
variable {x r t : ℝ}

lemma divideIndex (x : ℝ) : Lim (fun n => x/(n:ℝ)) 0 := tendsto_const_div_atTop_nhds_zero_nat x
lemma scaledPower (p : |x| < 1) : Lim (fun n => (n:ℝ)*x^n) 0 := by
  simpa using (summable_pow_mul_geometric_of_norm_lt_one 1
    (r := x) (by rwa [Real.norm_eq_abs])).tendsto_atTop_zero
lemma invPower (p : 1 < |x|) : Lim (fun n => (x^n)⁻¹) 0 := by
  simpa using (example_4_1_8 x⁻¹).1 (by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ p)
lemma killPower {F : ℕ → ℝ} (h : Lim F t) (p : 1 < |x|) :
    Lim (fun n => F n / x^n) 0 := by simpa [div_eq_mul_inv] using h.mul (invPower p)
lemma unitSq (h : |x| = 1) : x^2 = 1 := by rw [← sq_abs,h,one_pow]
lemma outSq (h : 1 < |x|) : 1-x^2 ≠ 0 := by nlinarith [sq_abs x]
-- @263:58-60 PowerWithVanishingEndpointFactor
theorem exercise_4_4_1_a (x : ℝ) :
    (conv (fun n => x^n*(1-x^2)) ↔ |x| ≤ 1) ∧
    (|x| ≤ 1 → Lim (fun n => x^n*(1-x^2)) 0) := by
  have t : |x| ≤ 1 → Lim (fun n => x^n*(1-x^2)) 0 := by
    intro h
    rcases h.eq_or_lt with e|e
    · simp [unitSq e,Lim]
    simpa using ((example_4_1_8 x).1 e).mul_const (1-x^2)
  refine ⟨⟨?_,fun h => ⟨_,t h⟩⟩,t⟩
  rintro ⟨s,u⟩
  by_contra! h
  have k := killPower u h
  have q := abs_pos.mp (one_pos.trans h)
  have e : Lim (fun _ => 1-x^2) 0 := by simpa [q] using k
  exact outSq h (tendsto_nhds_unique tendsto_const_nhds e)
-- @263:61-61 WeightedPowerWithEndpointFactor
theorem exercise_4_4_1_b (x : ℝ) :
    (conv (fun n => (n:ℝ)*x^n*(1-x^2)) ↔ |x| ≤ 1) ∧
    (|x| ≤ 1 → Lim (fun n => (n:ℝ)*x^n*(1-x^2)) 0) := by
  have t : |x| ≤ 1 → Lim (fun n => (n:ℝ)*x^n*(1-x^2)) 0 := by
    intro h
    rcases h.eq_or_lt with e|e
    · simp [unitSq e,Lim]
    simpa using (scaledPower e).mul_const (1-x^2)
  refine ⟨⟨?_,fun h => ⟨_,t h⟩⟩,t⟩
  rintro ⟨s,u⟩
  apply (exercise_4_4_1_a x).1.mp
  refine ⟨s*0,(u.mul invN).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp
lemma minusOneFails {F : ℕ → ℝ} (e : ∀ n, F (odds n) = t)
    (p : ∀ n, F (evens n) = r) (q : t ≠ r) : ¬ conv F := by
  rintro ⟨s,h⟩
  have l : Lim (fun _ => t) s := by simpa only [Function.comp_def,e] using h.comp oddsStrict.tendsto_atTop
  have k : Lim (fun _ => r) s := by simpa only [Function.comp_def,p] using h.comp evensStrict.tendsto_atTop
  exact q ((tendsto_nhds_unique tendsto_const_nhds l).trans (tendsto_nhds_unique k tendsto_const_nhds))
-- @264:3-3 PowerMinusSquare
theorem exercise_4_4_1_c (x : ℝ) :
    (conv (fun n => x^n*(1-x^n)) ↔ x ∈ Ioc (-1:ℝ) 1) ∧
    (x ∈ Ioc (-1:ℝ) 1 → Lim (fun n => x^n*(1-x^n)) 0) := by
  have t : x ∈ Ioc (-1:ℝ) 1 → Lim (fun n => x^n*(1-x^n)) 0 := by
    rintro ⟨h,k⟩
    rcases k.eq_or_lt with e|e
    · subst x; simp [Lim]
    have u := (example_4_1_8 x).1 (abs_lt.mpr ⟨h,e⟩)
    simpa using u.mul (u.const_sub 1)
  refine ⟨⟨?_,fun h => ⟨_,t h⟩⟩,t⟩
  intro c
  by_cases z : x = -1
  · subst x
    exact (minusOneFails (t := 0) (r := -2) (F := fun n => (-1:ℝ)^n*(1-(-1:ℝ)^n))
      (by simp [odds,pow_mul]) (by intro n; norm_num [evens,pow_succ,pow_mul]) (by norm_num) c).elim
  suffices h : |x| ≤ 1 from ⟨lt_of_le_of_ne (abs_le.mp h).1 (Ne.symm z),(abs_le.mp h).2⟩
  by_contra! h
  obtain ⟨s,u⟩ := c
  have q := abs_pos.mp (one_pos.trans h)
  have w := killPower (killPower u h) h
  have e : Lim (fun n => x^n*(1-x^n)/x^n/x^n) (0-1) := by
    refine ((invPower h).sub_const 1).congr' (Eventually.of_forall fun n => ?_)
    field_simp
  exact (by norm_num : (0:ℝ) ≠ 0-1) (tendsto_nhds_unique w e)
-- @264:4-9 TiltedSinePointwise
theorem exercise_4_4_1_d (x : ℝ) : Lim (fun n => sin ((1+1/(n:ℝ))*x)) (sin x) := by
  simpa [Function.comp_def] using (continuous_sin.tendsto ((1+0)*x)).comp
    ((invN.const_add 1).mul_const x)
-- @264:10-11 SaturatedPowerPointwise
theorem exercise_4_4_1_e (x : ℝ) :
    (conv (fun n => (1+x^n)/(1+x^(2*n))) ↔ x ≠ -1) ∧
    (x ≠ -1 → Lim (fun n => (1+x^n)/(1+x^(2*n))) (if |x| ≤ 1 then 1 else 0)) := by
  have t : x ≠ -1 → Lim (fun n => (1+x^n)/(1+x^(2*n))) (if |x| ≤ 1 then 1 else 0) := by
    intro h
    simp_rw [mul_comm 2,pow_mul]
    split
    next e =>
      by_cases l : x = 1
      · subst x; norm_num [Lim]
      have p := (example_4_1_8 x).1 (abs_lt.mpr
        ⟨lt_of_le_of_ne (abs_le.mp e).1 h.symm,lt_of_le_of_ne (abs_le.mp e).2 l⟩)
      simpa [Pi.pow_def] using! (p.const_add 1).div ((p.pow 2).const_add 1) (by norm_num)
    next e =>
      have p := invPower (lt_of_not_ge e)
      have q := abs_pos.mp (one_pos.trans (lt_of_not_ge e))
      have k := ((p.pow 2).add p).div ((p.pow 2).add_const 1) (by norm_num)
      norm_num [Pi.div_def,Pi.add_def,Pi.pow_def] at k
      refine k.congr' (Eventually.of_forall fun n => ?_)
      have hp : 0 < 1+(x^n)^2 := by positivity
      field_simp <;> ring
  refine ⟨⟨?_,fun h => ⟨_,t h⟩⟩,t⟩
  rintro c rfl
  exact minusOneFails (F := fun n => (1+(-1:ℝ)^n)/(1+(-1:ℝ)^(2*n))) (t := 1) (r := 0)
    (by intro n; norm_num [odds,pow_mul]) (by intro n; norm_num [evens,pow_mul,pow_succ]) one_ne_zero c
-- @264:12-13 ScaledSinePointwise
theorem exercise_4_4_1_f (x : ℝ) : Lim (fun n => (n:ℝ)*sin (x/n)) x := by
  by_cases h : x = 0
  · subst x; simp [Lim]
  have k := ((continuous_sinc.tendsto 0).comp (divideIndex x)).const_mul x
  rw [sinc_zero,mul_one] at k
  refine k.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,sinc_of_ne_zero (div_ne_zero h (by positivity : (n:ℝ) ≠ 0))]
  field_simp
-- @264:14-17 ScaledCosineDeficit
theorem exercise_4_4_1_g (x : ℝ) : Lim (fun n => (n:ℝ)^2*(1-cos (x/n))) (x^2/2) := by
  have t := ((exercise_4_4_1_f (x/2)).pow 2).const_mul 2
  rw [show 2*(x/2)^2 = x^2/2 by ring] at t
  refine t.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [show x/n = 2*(x/2/n) by ring,cos_two_mul_eq_one_sub]; ring
-- @264:18-18 MovingGaussianPointwise
theorem exercise_4_4_1_h (x : ℝ) : Lim (fun n => n*x*exp (-(n:ℝ)*x^2)) 0 := by
  by_cases e : x = 0
  · subst x; simp [Lim]
  have k := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ (sq_pos_of_ne_zero e)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa [Function.comp_def,mul_comm,mul_left_comm,mul_assoc] using k.mul_const x
-- @264:19-20 NormalizedQuadraticPointwise
theorem exercise_4_4_1_i (x : ℝ) : Lim (fun n => (x+n)^2/(x^2+(n:ℝ)^2)) 1 := by
  have k := (((divideIndex x).add_const 1).pow 2).div
    (((divideIndex x).pow 2).add_const 1) (by norm_num)
  norm_num [Pi.div_def,Pi.add_def,Pi.pow_def] at k
  refine k.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp <;> ring

-- @264:56-59 WholeClosedUnitUniformity
theorem exercise_4_4_7_a : UC (fun n x => x^n*(1-x^2)) (fun _ => 0) (Icc (-1) 1) := by
  apply exercise_6_2_11 (by intro n; fun_prop) continuousOn_const
    (fun x hx => (exercise_4_4_1_a x).2 (abs_le.mpr hx))
  intro x hx
  right
  intro m n h
  simp only [sub_zero,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (abs_nonneg _) (abs_le.mpr hx) h)
    (abs_nonneg _)
-- @264:60-63 UniformityByCompactLocality
theorem exercise_4_4_8 {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (u : ∀ x ∈ Icc a b, ∃ I ∈ 𝓝 x, UC F f (I ∩ Icc a b)) : UC F f (Icc a b) := by
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
  intro V hV x hx
  obtain ⟨I,hI,t⟩ := u x hx
  exact ⟨I ∩ Icc a b,by rw [inter_comm]; exact inter_mem_nhdsWithin _ hI,t V hV⟩
-- @265:6-11 ExteriorPointNotControlled
theorem exercise_4_4_13_a_counterexample :
    ∃ F : ℕ → ℝ → ℝ, UC F (fun _ => 0) (Ioo 1 2) ∧
    (∀ n, Tendsto (F n) (𝓝[≠] 0) (𝓝 (n:ℝ))) ∧ ¬ conv (fun n => (n:ℝ)) := by
  refine ⟨fun n x => if x < 1 then (n:ℝ) else 0,?_,?_,?_⟩
  · exact p229_l35.mpr fun ε he =>
      ⟨0,fun n _ x hx => by simp [not_lt.mpr hx.1.le,he]⟩
  · intro n
    exact tendsto_const_nhds.congr' (((eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))).mono
        (fun _ e => (if_pos e).symm))
  · rintro ⟨s,h⟩
    exact not_tendsto_nhds_of_tendsto_atTop tendsto_natCast_atTop_atTop s h

-- @265:12-13 InterchangeAtSupportedApproachFilters
theorem exercise_4_4_13_b {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {S : Set ℝ} {l : Filter ℝ}
    [l.NeBot] {z : ℕ → ℝ} (hs : S ∈ l) (u : UC F f S)
    (h : ∀ n, Tendsto (F n) l (𝓝 (z n))) : ∃ L, Lim z L ∧ Tendsto f l (𝓝 L) := by
  have t : conv z := by
    apply theorem_4_1_13.mpr
    intro ε he
    obtain ⟨N,w⟩ := p229_l35.mp u (ε/3) (by linarith)
    refine ⟨N,fun m hm n hn => lt_of_le_of_lt ?_ (by linarith : ε/3+ε/3 < ε)⟩
    apply le_of_tendsto ((h m).sub (h n)).abs
    filter_upwards [hs] with x hx
    exact (abs_sub_le _ (f x) _).trans (add_le_add (w m hm x hx).le
      (by rw [abs_sub_comm]; exact (w n hn x hx).le))
  obtain ⟨L,t⟩ := t
  refine ⟨L,t,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨N,w⟩ := p229_l35.mp u (ε/3) (by linarith)
  obtain ⟨n,hn,e⟩ := ((eventually_ge_atTop N).and
    (Metric.tendsto_nhds.mp t (ε/3) (by linarith))).exists
  filter_upwards [hs,Metric.tendsto_nhds.mp (h n) (ε/3) (by linarith)] with x hx k
  rw [Real.dist_eq] at e k ⊢
  have m := abs_sub_le (f x) (F n x) L
  rw [abs_sub_comm (f x) (F n x)] at m
  linarith [w n hn x hx,abs_sub_le (F n x) (z n) L]
-- @265:6-11 CorrectedInteriorInterchange
abbrev exercise_4_4_13_a_corrected := @exercise_4_4_13_b

abbrev PowerWithVanishingEndpointFactor := @exercise_4_4_1_a -- 263:58-60
abbrev WeightedPowerWithEndpointFactor := @exercise_4_4_1_b -- 263:61-61
abbrev PowerMinusSquare := @exercise_4_4_1_c -- 264:3-3
abbrev TiltedSinePointwise := @exercise_4_4_1_d -- 264:4-9
abbrev SaturatedPowerPointwise := @exercise_4_4_1_e -- 264:10-11
abbrev ScaledSinePointwise := @exercise_4_4_1_f -- 264:12-13
abbrev ScaledCosineDeficit := @exercise_4_4_1_g -- 264:14-17
abbrev MovingGaussianPointwise := @exercise_4_4_1_h -- 264:18-18
abbrev NormalizedQuadraticPointwise := @exercise_4_4_1_i -- 264:19-20
abbrev WholeClosedUnitUniformity := @exercise_4_4_7_a -- 264:56-59
abbrev UniformityByCompactLocality := @exercise_4_4_8 -- 264:60-63
abbrev ExteriorPointNotControlled := @exercise_4_4_13_a_counterexample -- 265:6-11
abbrev InterchangeAtSupportedApproachFilters := @exercise_4_4_13_b -- 265:12-13
abbrev CorrectedInteriorInterchange := @exercise_4_4_13_a_corrected -- 265:6-11

end Trench.IntroductionToRealAnalysis.Chapter04
