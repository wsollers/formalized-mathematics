import Trench.IntroductionToRealAnalysis.Chapter04.Geometric
import Trench.IntroductionToRealAnalysis.Chapter04.Endpoints
import Mathlib.Data.Nat.Choose.Central

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02
open scoped Topology
variable {u v : ℕ → ℝ} {a b r p : ℝ}

lemma peakRate (t : Lim v a) (h : ∀ᶠ n in atTop, |u n| ≤ v n ^ n ∧ 0 ≤ v n)
    (φ : ℕ → ℕ) (m : StrictMono φ) (e : ∀ᶠ n in atTop, |u (φ n+1)| = v (φ n+1)^(φ n+1)) :
    rootRate u = a := by
  have l := EReal.tendsto_coe.mpr (t.comp (tendsto_add_atTop_nat 1))
  have k (n : ℕ) (q : 0 ≤ v (n+1)) : (v (n+1)^(n+1)) ^ reciprocal n = v (n+1) := by
    simpa [reciprocal,idx,one_div] using Real.pow_rpow_inv_natCast q (Nat.succ_ne_zero n)
  have w := (tendsto_add_atTop_nat 1).eventually h
  apply le_antisymm
  · refine le_trans (limsup_le_limsup ?_) l.limsup_eq.le
    filter_upwards [w] with n hn
    exact EReal.coe_le_coe_iff.mpr ((rpow_le_rpow (abs_nonneg _) hn.1
      (show 0 ≤ reciprocal n by unfold reciprocal idx; positivity)).trans_eq (k n hn.2))
  · have z : Tendsto (liftSeq (roots (Tail u 1)) ∘ φ) atTop (𝓝 (a:EReal)) := by
      refine (l.comp m.tendsto_atTop).congr' ?_
      filter_upwards [e,m.tendsto_atTop.eventually w] with n hn q
      simp only [Function.comp_apply,liftSeq,Tail,definition_2_1_14,roots,hn,k _ q.2]
    exact z.limsup_eq.symm.trans_le m.tendsto_atTop.limsup_comp_le_limsup

lemma rootLimit (t : Lim v a) (e : ∀ᶠ n in atTop, |u n| = v n^n ∧ 0 ≤ v n) :
    rootRate u = a :=
  peakRate t (e.mono fun _ h => ⟨h.1.le,h.2⟩) id strictMono_id
    (((tendsto_add_atTop_nat 1).eventually e).mono fun _ h => h.1)

lemma peakSin (d : ℕ) (p : 0 < d) (i : ℕ) (h : 2*(i+1) = d) :
    rootRate (fun n => (2+sin (n*π/d))^n) = 3 ∧
    ¬seriesConv (fun n => (2+sin (n*π/d))^n*(1/3)^n) := by
  let φ := fun n => 2*d*n+i
  have m : StrictMono φ := fun _ _ k => Nat.add_lt_add_right
    (Nat.mul_lt_mul_of_pos_left k (by omega)) _
  have w (n) : sin (↑(φ n+1)*π/d) = 1 := by
    rw [show φ n+1 = 2*d*n+(i+1) by simp [φ,add_assoc],angle d p,sin_add_nat_mul_two_pi,
      show (↑(i+1:ℕ):ℝ)*π/d = π/2 by rw [← h]; push_cast; field_simp,sin_pi_div_two]
  constructor
  · apply peakRate (v := fun _ => 3) tendsto_const_nhds _ φ m
    · filter_upwards with n; rw [w]; norm_num
    · filter_upwards with n
      rw [abs_pow]
      exact ⟨pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (by
        constructor <;> linarith [neg_one_le_sin (n*π/d),sin_le_one (n*π/d)])) _,by norm_num⟩
  · intro s
    have l := (proposition_2_5_9 s).comp ((tendsto_add_atTop_nat 1).comp m.tendsto_atTop)
    have t : Lim (fun _ => (1:ℝ)) 0 := by
      simp only [Function.comp_def,w,← mul_pow,show ((2:ℝ)+1)*(1/3) = 1 by norm_num,one_pow] at l
      exact l
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds t)

-- @225:54-74 EighthTurnRootThreshold
theorem example_4_3_16 (p : 0 < r) :
    seriesConv (fun n => (2+sin (n*π/4))^n*r^n) ↔ r < 1/3 := by
  obtain ⟨u,v⟩ := peakSin 4 (by decide) 1 rfl
  have h := (proposition_2_6_11 _).2.2 3 (by norm_num) u
  refine ⟨fun k => ?_,fun k => proposition_2_5_15 (h.2.1 r (by rwa [abs_of_pos p]))⟩
  by_contra! e
  rcases e.eq_or_lt with z|z
  · exact v (z.symm ▸ k)
  exact h.2.2 r (by rwa [abs_of_pos p]) k

-- @286:3-9 SquaredExponentWithParityPeaks
theorem exercise_4_5_2_a :
    Radius (Power (fun n => (((n:ℝ)+1)/n)^(n^2)*(2+(-1)^n)^n)) (1/(3*exp 1)) := by
  apply (proposition_2_6_11 _).2.2 _ (by positivity)
  apply peakRate (example_4_1_7.const_mul 3) _ evens evensStrict
  · filter_upwards with n
    have e : 0 < evens n+1 := Nat.succ_pos _
    have k : (-1:ℝ)^(evens n+1) = 1 := by simp [evens,pow_succ,pow_mul]
    rw [k,show (((↑(evens n+1:ℕ):ℝ)+1)/↑(evens n+1:ℕ)) =
      1+1/↑(evens n+1:ℕ) by field_simp,sq,pow_mul,mul_pow,abs_of_nonneg (by positivity)]
    norm_num; ring
  · filter_upwards [eventually_gt_atTop 0] with n hn
    rw [show ((n:ℝ)+1)/n = 1+1/n by field_simp,sq,pow_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((1+1/(n:ℝ))^n)^n),abs_pow,mul_pow,mul_comm (3^n)]
    have k : |2+(-1:ℝ)^n| ≤ 3 := by
      simpa [abs_pow,show (2:ℝ)+1 = 3 by norm_num] using abs_add_le (2:ℝ) ((-1)^n)
    exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) k _) (by positivity),by positivity⟩

lemma slowExp (g : ℕ → ℝ) (h : Lim (fun n => log (g n)/√(n:ℝ)) 0)
    (q : ∀ᶠ n in atTop, 0 < g n) : Radius (Power (fun n => g n ^ √(n:ℝ))) 1 := by
  have t : Lim (fun n => exp (log (g n)/√(n:ℝ))) 1 := by simpa using h.rexp
  suffices z : rootRate (fun n : ℕ => g n ^ √(n:ℝ)) = 1 from by
    simpa using (proposition_2_6_11 _).2.2 1 one_pos (by simpa using z)
  apply rootLimit t
  filter_upwards [q,eventually_gt_atTop 0] with n p hn
  rw [abs_of_pos (rpow_pos_of_pos p _),rpow_def_of_pos p,← exp_nat_mul]
  refine ⟨congrArg exp ?_,(exp_pos _).le⟩
  rw [← mul_div_assoc,eq_div_iff (by positivity),mul_assoc,← sq,sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  ring

-- @286:10-11 RootExponentWithFixedBase
theorem exercise_4_5_2_b : Radius (Power (fun n => (2:ℝ)^√(n:ℝ))) 1 := by
  apply slowExp _ _ (Eventually.of_forall fun _ => by norm_num)
  simpa [div_eq_mul_inv] using! rootInv.const_mul (log 2)

-- @286:12-17 TwelfthTurnPeaks
theorem exercise_4_5_2_c : Radius (Power (fun n => (2+sin (n*π/6))^n)) (1/3) :=
  (proposition_2_6_11 _).2.2 3 (by norm_num) (peakSin 6 (by decide) 2 rfl).1

-- @286:18-19 SubexponentialSelfBase
theorem exercise_4_5_2_d : Radius (Power (fun n => (n:ℝ)^√(n:ℝ))) 1 := by
  apply slowExp (fun n => n) _ ((eventually_gt_atTop 0).mono fun i h => by exact_mod_cast h)
  simpa [Function.comp_def,sqrt_eq_rpow] using
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))

-- @221:41-51 EveryRealPowerHasUnitRatioLimit
theorem p221_l41 (p : ℝ) : Lim (ratio (fun n => (n:ℝ)^p)) 1 := by
  have w := (invN.const_add 1).rpow_const (p := p) (.inl (by norm_num))
  norm_num at w
  refine w.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [ratio,Nat.cast_add,Nat.cast_one,abs_of_pos (rpow_pos_of_pos (by positivity : 0 < (n:ℝ)+1) p),
    abs_of_pos (rpow_pos_of_pos (by positivity : 0 < (n:ℝ)) p)]
  rw [show 1+(n:ℝ)⁻¹ = (n+1)/n by field_simp,div_rpow (by positivity) (by positivity)]

lemma weightedRadius (p : ℝ) : Radius (Power (fun n => (n:ℝ)^p)) 1 := by
  have k : ∀ᶠ n : ℕ in atTop, (n:ℝ)^p ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn; positivity
  simpa using (theorem_4_5_3 (u := fun n => (n:ℝ)^p) k).2.2 1 one_pos (p221_l41 p)

-- @241:29-31 ExponentialWithArbitraryPolynomialWeight
theorem exercise_4_3_18_b (h : 0 < r) (p : ℝ) :
    seriesConv (fun n => (n:ℝ)^p*r^n) ↔ r < 1 ∨ r = 1 ∧ p < -1 := by
  have k := weightedRadius p
  rcases lt_trichotomy r 1 with e|e|e
  · exact iff_of_true (proposition_2_5_15 (k.2.1 r (by rwa [abs_of_pos h]))) (.inl e)
  · subst r
    simp only [one_pow,mul_one,lt_self_iff_false,false_or,true_and]
    rw [proposition_2_5_6 1]
    have w : Tail (fun n => (n:ℝ)^p) 1 = pTerm (-p) := by
      ext n; simp [Tail,definition_2_1_14,pTerm,idx,rpow_neg (by positivity : 0 ≤ (n:ℝ)+1)]
    rw [w,proposition_2_5_17]; constructor <;> intro q <;> linarith
  exact iff_of_false (k.2.2 r (by rwa [abs_of_pos h])) (by simp [e.ne',e.not_gt])

-- @286:71-71 DoubledPolynomialCoefficients
theorem exercise_4_5_8_b (p : ℝ) : Radius (Power (fun n => 2^n*(n:ℝ)^p)) (1/2) := by
  have k := weightedRadius p
  have e (x : ℝ) : Power (fun n => 2^n*(n:ℝ)^p) x = Power (fun n => (n:ℝ)^p) (2*x) := by
    ext n; simp [Power,p106_l65,mul_pow]; ring
  refine ⟨by norm_num,fun x hx => ?_,fun x hx => ?_⟩ <;> rw [e]
  · apply k.2.1; rw [abs_mul]; norm_num; linarith
  · apply k.2.2; rw [abs_mul]; norm_num; linarith

-- @286:72-79 AlternatingCentralBinomialRadius
theorem exercise_4_5_8_c :
    Radius (Power (fun n => (-1:ℝ)^n*Nat.centralBinom n)) (1/4) := by
  apply (theorem_4_5_3 (Eventually.of_forall fun n =>
    mul_ne_zero (by positivity) (Nat.cast_ne_zero.mpr (Nat.centralBinom_pos n).ne'))).2.2 4 (by norm_num)
  have h := (exercise_4_1_14_a (1/2) one_pos).const_mul 4
  norm_num at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp [ratio,abs_mul,abs_pow]
  have p := Nat.centralBinom_pos n
  have u := congrArg (Nat.cast : ℕ → ℝ) (Nat.succ_mul_centralBinom_succ n)
  push_cast at u
  field_simp; nlinarith

-- @286:84-86 SelfPowerOverFactorialRadius
theorem exercise_4_5_8_e :
    Radius (Power (fun n => (n:ℝ)^n/n.factorial)) (1/exp 1) := by
  apply (theorem_4_5_3 (u := fun n => (n:ℝ)^n/n.factorial) ?_).2.2 _ (exp_pos _)
  · refine example_4_1_7.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [ratio,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity),Nat.factorial_succ,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ,show 1+1/(n:ℝ) = (n+1)/n by field_simp,
      div_pow]; field_simp
  · filter_upwards [eventually_gt_atTop 0] with n hn; positivity

-- @286:87-90 NonterminatingRisingRadius
theorem exercise_4_5_8_f_corrected (h : ∀ i : ℕ, a+i ≠ 0) (k : ∀ i : ℕ, b+i ≠ 0) :
    Radius (Power (fun n => rising a n/rising b n)) 1 := by
  have z (n) : rising a n ≠ 0 ∧ rising b n ≠ 0 :=
    ⟨Finset.prod_ne_zero_iff.mpr fun _ _ => h _,Finset.prod_ne_zero_iff.mpr fun _ _ => k _⟩
  have t : Lim (ratio (fun n => rising a n/rising b n)) 1 := by
    have w := (((divideIndex a).add_const 1).div ((divideIndex b).add_const 1) (by norm_num)).abs
    norm_num at w
    refine w.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [ratio,← abs_div,show rising a (n+1) = rising a n*(a+n) from Finset.prod_range_succ _ _,
      show rising b (n+1) = rising b n*(b+n) from Finset.prod_range_succ _ _]
    congr 1; field_simp [(z n).1,(z n).2,k n,show b/n+1 ≠ 0 by
      rw [show b/n+1 = (b+n)/n by field_simp]; exact div_ne_zero (k n) (by positivity)]
  simpa using (theorem_4_5_3 (Eventually.of_forall fun n =>
    div_ne_zero (z n).1 (z n).2)).2.2 1 one_pos t

-- @286:87-90 ZeroRisingParameterException
theorem exercise_4_5_8_f_counterexample :
    rising 0 1 = 0 ∧ entire (Power (fun n => rising 0 n/rising 1 n)) := by
  refine ⟨by simp [rising],fun x => ?_⟩
  have z (n : ℕ) (h : 1 ≤ n) : rising 0 n = 0 :=
    Finset.prod_eq_zero (Finset.mem_range.mpr h) (by simp)
  exact ⟨_,p212_l03 1 (fun n h => by simp [Power,p106_l65,z n h])⟩

abbrev EighthTurnRootThreshold := @example_4_3_16 -- 225:54-74
abbrev SquaredExponentWithParityPeaks := @exercise_4_5_2_a -- 286:3-9
abbrev RootExponentWithFixedBase := @exercise_4_5_2_b -- 286:10-11
abbrev TwelfthTurnPeaks := @exercise_4_5_2_c -- 286:12-17
abbrev SubexponentialSelfBase := @exercise_4_5_2_d -- 286:18-19
abbrev EveryRealPowerHasUnitRatioLimit := @p221_l41 -- 221:41-51
abbrev ExponentialWithArbitraryPolynomialWeight := @exercise_4_3_18_b -- 241:29-31
abbrev DoubledPolynomialCoefficients := @exercise_4_5_8_b -- 286:71-71
abbrev AlternatingCentralBinomialRadius := @exercise_4_5_8_c -- 286:72-79
abbrev SelfPowerOverFactorialRadius := @exercise_4_5_8_e -- 286:84-86
abbrev NonterminatingRisingRadius := @exercise_4_5_8_f_corrected -- 286:87-90
abbrev ZeroRisingParameterException := @exercise_4_5_8_f_counterexample -- 286:87-90

end Trench.IntroductionToRealAnalysis.Chapter04
