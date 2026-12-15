import Bartle.RealAnalysis.Chapter10.Moments
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

namespace Bartle.RealAnalysis.Chapter10
noncomputable section
open Chapter05 Chapter06 Chapter07 Set Real Filter Topology MeasureTheory
open scoped Classical
variable {a b c M r : ℝ} {f g : ℝ → ℝ}

theorem Ray.congr (H : Ray f a) (z : EqOn f g (Ici a)) : Ray g a := by
  obtain ⟨L,h⟩ := H; obtain ⟨k,T⟩ := theorem_10_3_2.mp h
  have A (x) (i : a < x) := ((k _ i).val i.le).congr (z.mono Icc_subset_Ici_self)
  exact ⟨L,theorem_10_3_2.mpr ⟨fun _ i => ⟨_,A _ i⟩,T.congr' ((eventually_gt_atTop a).mono
    fun _ i => ((A _ i).val i.le).symm)⟩⟩

theorem Ray.prefix (H : Ray f a) : Prefix f a := (theorem_10_3_2.mp H.choose_spec).1

theorem primitiveBound (i : a < b) (H : G f a b) (m : MonotoneOn g (Icc a b)) (p : 0 < M) (q : 0 < r)
    (B : ∀ t ∈ Icc a b, |g t| ≤ M) (D : ∀ t ∈ Icc a b, |GI f a t| ≤ r) :
    |GI (fun x => f x*g x) a b| ≤ 5*M*r := by
  obtain ⟨A,⟨k,U⟩,w⟩ := H.control i q
  obtain ⟨δ,d,V⟩ := localGauge U
  obtain ⟨γ,h,W⟩ := (strictG i).mp ((monoProduct i H m).val i.le) _ (mul_pos p q)
  obtain ⟨u,v⟩ := example_5_5_4_b d h; obtain ⟨P,t,z⟩ := theorem_5_5_5 i u
  obtain ⟨l,j⟩ := v P t z
  have S := weighted (B := A) t m M r B D (by
    intro I y; obtain ⟨o,s,E⟩ := panelIn t I y
    have x := left_mem_Icc.mpr o.le; have y' := right_mem_Icc.mpr o.le
    exact p294_l15 s.1 s.2 (k (E x) (E s) s.1) (k (E s) (E y') s.2)
      (V _ (E s) _ (E x) (inWindow.mp (l I y x))) (V _ (E s) _ (E y') (inWindow.mp (l I y y'))))
  rw [giSelf,zero_mul,sub_zero] at S
  have Y := mul_le_mul_of_nonneg_left (show g b-g a ≤ 2*M by
    linarith [(abs_le.mp (B a (left_mem_Icc.mpr i.le))).1,(abs_le.mp (B b (right_mem_Icc.mpr i.le))).2]) q.le
  have X := mul_le_mul (D _ (right_mem_Icc.mpr i.le)) (B _ (right_mem_Icc.mpr i.le)) (abs_nonneg _) q.le
  rw [← abs_mul] at X
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp S,abs_lt.mp (W _ t j),abs_le.mp X,mul_lt_mul_of_pos_left w p])

theorem variationBound (i : a < b) (H : G f a b) (m : p161_l32 g (Icc a b)) (p : 0 < M) (q : 0 < r)
    (B : ∀ t ∈ Icc a b, |g t| ≤ M) (D : ∀ t ∈ Icc a b, |GI f a t| ≤ r) :
    |GI (fun x => f x*g x) a b| ≤ 5*M*r := by
  rcases m with m|m
  · exact primitiveBound i H m p q B D
  have W := primitiveBound i H m.neg p q (fun x j => by simpa using B x j) D
  have X := (((theorem_10_1_14 i H (.inr m)).val i.le).scale (-1)).val i.le
  simp only [neg_one_mul] at X; simpa [mul_neg,X] using W

theorem restrictMono (m : p161_l32 g (Ici a)) (j : a ≤ b) (c : ℝ) : p161_l32 g (Icc b c) :=
  m.imp (fun k => k.mono (fun _ h => j.trans h.1)) (fun k => k.mono (fun _ h => j.trans h.1))

theorem p313_l25 (H : Ray f a) (m : p161_l32 g (Ici a)) (h : ∃ B, ∀ x ≥ a, |g x| ≤ B) :
    Ray (fun t => f t*g t) a := by
  obtain ⟨B,U⟩ := h; have n : 0 < B+1 := by linarith [(abs_nonneg _).trans (U _ le_rfl)]
  apply (exercise_10_3_2 fun x i => theorem_10_1_14 i (H.prefix x i) (restrictMono m le_rfl _)).mpr
  intro e p; have q : 0 < e/(6*(B+1)) := by positivity
  obtain ⟨K,i,W⟩ := (exercise_10_3_2 H.prefix).mp H _ q
  refine ⟨K,i,fun x j y l => ?_⟩; have k := i.trans j
  apply lt_of_le_of_lt (variationBound l ((H.prefix y (k.trans_lt l)).subinterval k l.le le_rfl)
    (restrictMono m k _) n q (fun t u => (U t (k.trans u.1)).trans (by linarith)) ?_) _
  swap
  · have A := div_mul_cancel₀ e (by positivity : 6*(B+1) ≠ 0); nlinarith [mul_pos n q]
  intro t u; rcases u.1.eq_or_lt with rfl|r
  · simpa using q.le
  exact (W _ j _ r).le

theorem p313_l36 (H : Prefix f a) (B : ∃ M, ∀ x ≥ a, |GI f a x| ≤ M) (m : p161_l32 g (Ici a))
    (T : Tendsto g atTop (𝓝 0)) : Ray (fun t => f t*g t) a := by
  obtain ⟨M,U⟩ := B; have n : 0 < 2*M+1 := by linarith [(abs_nonneg _).trans (U _ le_rfl)]
  apply (exercise_10_3_2 fun x i => theorem_10_1_14 i (H x i) (restrictMono m le_rfl _)).mpr
  intro e p; have q : 0 < e/(6*(2*M+1)) := by positivity
  obtain ⟨K,W⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp T _ q)
  refine ⟨max a K,le_max_left ..,fun x j y l => ?_⟩; obtain ⟨k,i⟩ := max_le_iff.mp j
  apply lt_of_le_of_lt (variationBound l ((H y (k.trans_lt l)).subinterval k l.le le_rfl)
    (restrictMono m k _) q n (fun t u => by simpa [Real.dist_eq] using (W _ (i.trans u.1)).le) ?_) _
  swap
  · have A := div_mul_cancel₀ e (by positivity : 6*(2*M+1) ≠ 0); nlinarith [mul_pos n q]
  intro t u; have A := ((H _ (k.trans_lt l)).increment k u.1 u.2).val u.1
  rw [A]; exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (U x k),abs_le.mp (U t (k.trans u.1))])

theorem sineControl (a : ℝ) : Prefix sin a ∧ ∀ x ≥ a, |GI sin a x| ≤ 2 := by
  have A (x) (i : a < x) := interiorFTC (F := fun t => -cos t) (f := sin) i (by fun_prop)
    fun t _ => by simpa [Pi.neg_def] using (hasDerivAt_cos t).neg
  refine ⟨fun x i => ⟨_,A _ i⟩,fun x i => ?_⟩; rcases i.eq_or_lt with rfl|i
  · simp
  rw [(A _ i).val i.le]; exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (abs_cos_le_one a),abs_le.mp (abs_cos_le_one x)])

theorem cosineControl (a : ℝ) : Prefix cos a ∧ ∀ x ≥ a, |GI cos a x| ≤ 2 := by
  have A (x) (i : a < x) := interiorFTC (F := sin) (f := cos) i continuous_sin.continuousOn fun t _ => hasDerivAt_sin t
  refine ⟨fun x i => ⟨_,A _ i⟩,fun x i => ?_⟩; rcases i.eq_or_lt with rfl|i
  · simp
  rw [(A _ i).val i.le]; exact abs_le.mpr (by constructor <;> linarith [abs_le.mp (abs_sin_le_one a),abs_le.mp (abs_sin_le_one x)])

theorem inversePowerTail {r : ℝ} (p : 0 < r) (H : Prefix f 1) (B : ∀ x ≥ 1, |GI f 1 x| ≤ 2) :
    Ray (fun t => f t*t^(-r)) 1 :=
  p313_l36 H ⟨_,B⟩ (.inr ((antitoneOn_rpow_Ioi_of_exponent_nonpos (neg_nonpos.mpr p.le)).mono
    (fun _ i => mem_Ioi.mpr (zero_lt_one.trans_le i)))) (tendsto_rpow_neg_atTop p)

theorem sincEq {x : ℝ} (i : 0 < x) : sin x*x^(-(1:ℝ)) = sinc x := by
  rw [sinc_of_ne_zero i.ne',rpow_neg i.le,rpow_one,div_eq_mul_inv]

theorem exercise_10_3_18_a : Ray sinc 0 := by
  apply (splitRay zero_lt_one).mpr; exact ⟨p289_l36 zero_lt_one (.inr (.inl continuous_sinc.continuousOn)),
    (inversePowerTail zero_lt_one (sineControl 1).1 (sineControl 1).2).congr fun x i => sincEq (zero_lt_one.trans_le i)⟩

theorem exercise_10_3_18_b : Ray (fun x => 1/log x*sin x) 2 := by
  apply (p313_l36 (g := fun x => 1/log x) (sineControl 2).1 ⟨_,(sineControl 2).2⟩
    (.inr fun x i y _ k => one_div_le_one_div_of_le (log_pos (lt_of_lt_of_le (by norm_num : (1:ℝ)<2) i))
      (log_le_log (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) i) k)) (by simpa [one_div,Pi.inv_def] using tendsto_log_atTop.inv_tendsto_atTop)).congr
  exact fun _ _ => mul_comm ..

theorem rootFactor {x : ℝ} (p : 0 < x) : x^(-(1/2:ℝ)) = 1/√x := by simp [rpow_neg p.le,sqrt_eq_rpow,one_div]

theorem rootTrig {g : ℝ → ℝ} (C : Continuous g) (B : ∀ t, |g t| ≤ 1) : G (fun t => 1/√t*g t) 0 1 :=
  (dominated (by fun_prop) rootL fun x i => by
    rw [abs_mul,abs_of_pos (one_div_pos.mpr (sqrt_pos.mpr i.1))]; exact mul_le_of_le_one_right (by positivity) (B x)).1

theorem exercise_10_3_18_c : Ray (fun t => 1/√t*cos t) 0 := by
  refine (splitRay zero_lt_one).mpr ⟨rootTrig continuous_cos abs_cos_le_one,
    (inversePowerTail (by norm_num : (0:ℝ)<1/2) (cosineControl 1).1 (cosineControl 1).2).congr ?_⟩
  intro x i; dsimp only; rw [rootFactor (zero_lt_one.trans_le i),mul_comm]

theorem ratioTail : Tendsto (fun x : ℝ => x/(x+1)) atTop (𝓝 1) := by
  have T := (tendsto_atTop_add_const_right atTop 1 tendsto_id).inv_tendsto_atTop.const_sub (1:ℝ)
  rw [sub_zero] at T; apply T.congr'; filter_upwards [eventually_gt_atTop (0:ℝ)] with x i; change 1 - (x+1)⁻¹ = x/(x+1); field_simp; ring

theorem exercise_10_3_18_d : Tendsto (fun x : ℝ => x/(x+1)) atTop (𝓝 1) ∧
    ¬ Tendsto (fun x : ℝ => x/(x+1)) atTop (𝓝 0) :=
  ⟨ratioTail,fun h => one_ne_zero (tendsto_nhds_unique ratioTail h)⟩

abbrev AbelIntegralTest := @p313_l25
abbrev ChartierDirichletTest := @p313_l36
abbrev SincByDirichlet := @exercise_10_3_18_a
abbrev LogSineByDirichlet := @exercise_10_3_18_b
abbrev CosineRootByDirichlet := @exercise_10_3_18_c
abbrev RatioDoesNotDecay := @exercise_10_3_18_d

end
end Bartle.RealAnalysis.Chapter10
