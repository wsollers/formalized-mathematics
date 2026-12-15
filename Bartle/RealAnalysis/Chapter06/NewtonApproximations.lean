import Bartle.RealAnalysis.Chapter06.NewtonPolynomials

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Set Real Filter Topology Finset Chapter05

abbrev logResidual (t : ℝ) := log t-t+2
abbrev logSlope (t : ℝ) := t⁻¹-1
abbrev logStep := p201_l18 logResidual logSlope

theorem logDerivatives {t : ℝ} (p : 0 < t) :
    HasDerivAt logResidual (logSlope t) t ∧ HasDerivAt logSlope (-(t^2)⁻¹) t :=
  ⟨((Real.hasDerivAt_log p.ne').sub (hasDerivAt_id' t)).add_const 2,
    by simpa [logSlope] using (hasDerivAt_inv p.ne').sub_const 1⟩

theorem logBrackets :
    logResidual 0.158594339 < 0 ∧ 0 < logResidual 0.158594340 ∧
    0 < logResidual 3.146193220 ∧ logResidual 3.146193221 < 0 := by
  have B (t : ℝ) (h : |(t-2)/2| ≤ 1) :
      let z := (t-2)/2
      let c := ∑ i ∈ range 14, z^i/(i.factorial:ℝ)
      let e := |z|^14*(15/((14:ℕ).factorial*14:ℝ))
      c-e ≤ exp z ∧ exp z ≤ c+e := by
    obtain ⟨l,r⟩ := abs_le.mp (Real.exp_bound h (by decide : 0 < 14))
    dsimp; norm_num at *; constructor <;> linarith
  have L (t : ℝ) (p : 0 < t) (h : t < exp ((t-2)/2)^2) : logResidual t < 0 := by
    rw [sq,← exp_add,show (t-2)/2+(t-2)/2 = t-2 by ring] at h
    unfold logResidual; linarith [(log_lt_iff_lt_exp p).mpr h]
  have U (t : ℝ) (p : 0 < t) (h : exp ((t-2)/2)^2 < t) : 0 < logResidual t := by
    rw [sq,← exp_add,show (t-2)/2+(t-2)/2 = t-2 by ring] at h
    unfold logResidual; linarith [(lt_log_iff_exp_lt p).mpr h]
  refine ⟨L _ (by norm_num) ?_,U _ (by norm_num) ?_,U _ (by norm_num) ?_,L _ (by norm_num) ?_⟩
  · have T := B 0.158594339 (by norm_num)
    norm_num [sum_range_succ,Nat.factorial] at T ⊢
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) T.1 2)
  · have T := B 0.158594340 (by norm_num)
    norm_num [sum_range_succ,Nat.factorial] at T ⊢
    exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le T.2 2) (by norm_num)
  · have T := B 3.146193220 (by norm_num)
    norm_num [sum_range_succ,Nat.factorial] at T ⊢
    exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos _).le T.2 2) (by norm_num)
  have T := B 3.146193221 (by norm_num)
  norm_num [sum_range_succ,Nat.factorial] at T ⊢
  exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) T.1 2)

theorem logZeroUnique {x y : ℝ} (h : 0 < x) (k : 0 < y) (p : logResidual x = 0)
    (q : logResidual y = 0) (s : x ≤ 1 ∧ y ≤ 1 ∨ 1 ≤ x ∧ 1 ≤ y) : x = y := by
  have T (u v : ℝ) (m : 0 < u) (a : logResidual u = 0) (b : logResidual v = 0)
      (d : u ≤ 1 ∧ v ≤ 1 ∨ 1 ≤ u ∧ 1 ≤ v) (l : u < v) : False := by
    obtain ⟨t,w,e⟩ := theorem_6_2_3 l (f := logResidual) (D := logSlope)
      (fun _ z => (logDerivatives (m.trans_le z.1)).1.continuousAt.continuousWithinAt)
      (fun _ z => (logDerivatives (m.trans z.1)).1) a b
    have E := sub_eq_zero.mp e
    have R : t = 1 := by simpa using congrArg Inv.inv E
    rcases d with ⟨_,z⟩|⟨z,_⟩ <;> linarith [w.1,w.2]
  exact le_antisymm (le_of_not_gt (T y x k q p (by tauto))) (le_of_not_gt (T x y h p q s))

theorem logStepBound {x r : ℝ} (z : logResidual r = 0)
    (p : x ∈ Icc (0.15:ℝ) 0.17 ∧ r ∈ Icc (0.15:ℝ) 0.17 ∨
         x ∈ Icc (3:ℝ) 3.2 ∧ r ∈ Icc (3:ℝ) 3.2) :
    |logStep x-r| ≤ 50*|x-r|^2 := by
  have T (a b : ℝ) (u : 0.15 ≤ a) (m : x ∈ Icc a b) (v : r ∈ Icc a b)
      (w : 0.5 ≤ |logSlope x|) : |logStep x-r| ≤ 50*|x-r|^2 := by
    have l (t : ℝ) (h : t ∈ Icc a b) := logDerivatives (by linarith [h.1] : 0 < t)
    rw [show (50:ℝ) = 50/(2*0.5) by norm_num]
    refine p202_l38 ordConnected_Icc (fun _ h => (l _ h).1.hasDerivWithinAt)
      (fun _ h => (l _ h).2.hasDerivWithinAt) m v z (by norm_num) w ?_
    intro t h
    have q : 0 < t := by linarith [h.1]
    rw [abs_neg,abs_of_pos (by positivity),← one_div]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [h.1])
  rcases p with ⟨m,v⟩|⟨m,v⟩
  · apply T _ _ le_rfl m v
    apply le_trans _ (le_abs_self _)
    unfold logSlope; rw [← one_div]
    linarith [(le_div_iff₀ (show 0 < x by linarith [m.1])).mpr (show 1.5*x ≤ 1 by linarith [m.2])]
  apply T _ _ (by norm_num) m v
  apply le_trans _ (neg_le_abs _)
  unfold logSlope; rw [← one_div]
  linarith [(div_le_iff₀ (show 0 < x by linarith [m.1])).mpr (show 1 ≤ 0.5*x by linarith [m.1])]

theorem exercise_6_4_22 :
    ∃ r s : ℝ, 0 < r ∧ r < 1 ∧ 1 < s ∧ (∀ x > 0, log x = x-2 ↔ x = r ∨ x = s) ∧
      |r-0.15859434| < 0.000000005 ∧ |s-3.14619322| < 0.000000005 ∧
      |logStep 0.15859-r| < 0.000000002 ∧ |logStep 3.1462-s| < 0.000000003 ∧
      logStep (1/2) < 0 := by
  obtain ⟨A,B,C,D⟩ := logBrackets
  obtain ⟨r,⟨u,v⟩,p⟩ := theorem_5_3_5 (f := logResidual)
    (by norm_num : (0.158594339:ℝ) ≤ 0.158594340)
    (fun t m => (logDerivatives (by linarith [m.1] : 0 < t)).1.continuousAt.continuousWithinAt)
    (.inl ⟨A,B⟩)
  obtain ⟨s,⟨w,z⟩,q⟩ := theorem_5_3_5 (f := logResidual)
    (by norm_num : (3.146193220:ℝ) ≤ 3.146193221)
    (fun t m => (logDerivatives (by linarith [m.1] : 0 < t)).1.continuousAt.continuousWithinAt)
    (.inr ⟨C,D⟩)
  refine ⟨r,s,by linarith,by linarith,by linarith,fun x hx => ⟨fun e => ?_,?_⟩,
    abs_lt.mpr ⟨by linarith,by linarith⟩,abs_lt.mpr ⟨by linarith,by linarith⟩,?_,?_,?_⟩
  · have H : logResidual x = 0 := by unfold logResidual; linarith
    rcases le_total x 1 with h|h
    · exact .inl (logZeroUnique hx (by linarith) H p (.inl ⟨h,by linarith⟩))
    exact .inr (logZeroUnique hx (by linarith) H q (.inr ⟨h,by linarith⟩))
  · unfold logResidual at p q; rintro (rfl|rfl) <;> linarith
  · have L := logStepBound (x := 0.15859) p (.inl ⟨by norm_num,⟨by linarith,by linarith⟩⟩)
    rw [sq_abs] at L; nlinarith
  · have L := logStepBound (x := 3.1462) q (.inr ⟨by norm_num,⟨by linarith,by linarith⟩⟩)
    rw [sq_abs] at L; nlinarith
  unfold logStep p201_l18 logResidual logSlope
  rw [one_div,log_inv]; norm_num; linarith [log_two_lt_d9]

abbrev cubicC (x : ℝ) := 8*x^3-8*x^2+1
abbrev slopeC (x : ℝ) := 24*x^2-16*x
abbrev jumpC := p201_l18 cubicC slopeC

theorem exercise_6_4_23 :
    ∃ r ∈ Ioo (0.8:ℝ) 0.82, |r-0.80901699| < 0.000000005 ∧
      ∀ x ∈ Icc (0:ℝ) 1, cubicC x = 0 ↔ x = 1/2 ∨ x = r := by
  have q := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have p := Real.sqrt_nonneg 5
  let r := (1+√5)/4
  have T : |r-0.80901699| < 0.000000005 := by unfold r; rw [abs_lt]; constructor <;> nlinarith
  have u := abs_lt.mp T
  have e : 4*r^2-2*r-1 = 0 := by unfold r; nlinarith
  refine ⟨r,⟨by linarith [u.1],by linarith [u.2]⟩,T,fun x h => ?_⟩
  rw [show cubicC x = (2*x-1)*(4*x^2-2*x-1) by unfold cubicC; ring,mul_eq_zero]
  apply or_congr (by constructor <;> intro <;> linarith)
  constructor
  · intro H
    have V : (x-r)*(4*(x+r)-2) = 0 := by linear_combination H-e
    exact sub_eq_zero.mp ((mul_eq_zero.mp V).resolve_right (by linarith [u.1,h.1]))
  exact fun H => H.symm ▸ e

theorem exercise_6_4_23_a {r : ℝ} (m : r ∈ Ioo (0.8:ℝ) 0.82) (z : cubicC r = 0) :
    jumpC (1/8) = 35/52 ∧ 2 < jumpC^[2] (1/8) ∧ Tendsto (runNewton cubicC slopeC (1/8)) atTop (𝓝 r) := by
  have H : 2 < jumpC^[2] (1/8) := by norm_num [jumpC,p201_l18,cubicC,slopeC,Function.iterate_succ_apply']
  refine ⟨by norm_num [jumpC,p201_l18,cubicC,slopeC],H,shiftNewton 2 ?_⟩
  apply (contractOrbit (g := jumpC) (I := Ici r) (r := r)
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
    (show r ≤ jumpC^[2] (1/8) by linarith [m.2]) ?_).2
  intro x (h : r ≤ x)
  obtain ⟨u,v⟩ := m
  have p : 0 < 3*x^2-2*x := by nlinarith
  have P : 0 < 24*x^2-16*x := by linarith
  have e : jumpC x-r = (x-r)^2*(2*x+r-1)/(3*x^2-2*x) := by
    unfold jumpC p201_l18 cubicC slopeC; unfold cubicC at z
    rw [show 24*x^2-16*x = 8*(3*x^2-2*x) by ring]
    rw [eq_div_iff p.ne',← div_div,sub_mul,sub_mul,div_mul_cancel₀ _ p.ne']
    nlinarith [z]
  have A : r ≤ jumpC x := sub_nonneg.mp (by rw [e]; exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) p.le)
  refine ⟨A,?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr A),abs_of_nonneg (sub_nonneg.mpr h),e,div_le_iff₀ p]
  have L : (x-r)*(2*x+r-1) ≤ 3/4*(3*x^2-2*x) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left L (sub_nonneg.mpr h)]

theorem exercise_6_4_23_b (n : ℕ) : jumpC^[n+1] (1/4) = 1/2 := by
  induction n with
  | zero => norm_num [jumpC,p201_l18,cubicC,slopeC]
  | succ n ih => rw [Function.iterate_succ_apply',ih]; norm_num [jumpC,p201_l18,cubicC,slopeC]

theorem cosNumeric (t : ℝ) (h : |t| ≤ 1) :
    |cos t-(1-t^2/2+t^4/24-t^6/720+t^8/40320-t^10/3628800+t^12/479001600)| ≤
      1/6227020800 := by
  have T := errorBound cosOrders 12 (a := 0) (x := t) zero_le_one
    (fun c _ => abs_iteratedDeriv_cos_le_one _ c)
  have B := pow_le_one₀ (abs_nonneg t) h (n := 13)
  norm_num [p196_l30,p196_l21,cosJet,iteratedDeriv_succ,sum_range_succ,Nat.factorial] at T
  rw [abs_le] at T ⊢
  constructor <;> linarith [T.1,T.2]

theorem exercise_6_4_24 :
    ∃ r : ℝ, |r-0.73908513| < 0.000000005 ∧ ∀ x, x = cos x ↔ x = r := by
  let F := fun x => x-cos x
  have A := abs_le.mp (cosNumeric 0.739085125 (by norm_num))
  have B := abs_le.mp (cosNumeric 0.739085135 (by norm_num))
  obtain ⟨r,⟨u,v⟩,e⟩ := theorem_5_3_5 (f := F) (by norm_num : (0.739085125:ℝ) ≤ 0.739085135)
    (by unfold F; fun_prop) (.inl ⟨by unfold F; linarith [A.1],by unfold F; linarith [B.2]⟩)
  have P : StrictMonoOn F (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold F; fun_prop)
    intro t ht
    rw [interior_Icc] at ht
    have j := sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans (by linarith [pi_gt_three]))
    rw [show deriv F t = _ from ((hasDerivAt_id' t).sub (Real.hasDerivAt_cos t)).deriv]
    linarith
  refine ⟨r,abs_lt.mpr ⟨by linarith,by linarith⟩,fun x => ⟨fun h => ?_,?_⟩⟩
  · have b : |x| ≤ 1 := h.symm ▸ abs_cos_le_one x
    have p := example_6_4_3_a x
    have w := pow_le_one₀ (abs_nonneg x) b (n := 2)
    rw [sq_abs] at w
    exact P.injOn ⟨by linarith,(abs_le.mp b).2⟩ ⟨by linarith,by linarith⟩
      ((sub_eq_zero.mpr h).trans e.symm)
  rintro rfl; exact sub_eq_zero.mp e

abbrev TwoLogRoots := @exercise_6_4_22
abbrev TwoUnitRoots := @exercise_6_4_23
abbrev FartherRootBasin := @exercise_6_4_23_a
abbrev ExactHalfBasin := @exercise_6_4_23_b
abbrev CosineFixedPoint := @exercise_6_4_24

end
end Bartle.RealAnalysis.Chapter06
