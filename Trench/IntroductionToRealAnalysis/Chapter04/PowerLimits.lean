import Trench.IntroductionToRealAnalysis.Chapter04.Radii
import Trench.IntroductionToRealAnalysis.Chapter04.Order

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02 Lebl.BasicAnalysis1.Chapter06
open scoped Topology
variable {u : ℕ → ℝ} {a b r R x : ℝ}

lemma remainderOrdered (h : OrderedSum u a) (n : ℕ) :
    OrderedSum (Tail u n) (a-prefixSum u n) := by
  rw [p089_l24]; simpa using h

-- @286:34-47 UniformGeometricRemainder
theorem exercise_4_5_5 (p : 0 < r) (q : r < b) (h : seriesConv (Power u b)) (a : ℝ) :
    ∃ N, ∀ k ≥ N, ∀ x, |x-a| ≤ r →
      |value u a x - prefixSum (Power u (x-a)) (k+1)| ≤
        (r/b)^(k+1)*b/(b-r) := by
  have z := p.trans q
  have w : |r/b| < 1 := by rw [abs_of_pos (by positivity),div_lt_one z]; exact q
  obtain ⟨N,t⟩ := definition_2_1_2.mp (proposition_2_5_9 h) 1 one_pos
  refine ⟨N,fun k hk x hx => ?_⟩
  have j := p240_l142 (innerOfConv h) (show |x-a| < |b| by rw [abs_of_pos z]; exact hx.trans_lt q)
  have s := remainderOrdered j.2 (k+1)
  have g := p091_l100 w (k+1)
  have e : (r/b)^(k+1)*b/(b-r) = (r/b)^(k+1)/(1-r/b) := by
    have : 0 < 1-r/b := sub_pos.mpr (lt_of_abs_lt w)
    field_simp [sub_pos.mpr q] <;> ring
  rw [e]
  apply le_of_tendsto_of_tendsto s.abs g
  filter_upwards with n
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  let m := i+(k+1)
  have l : |u m| * b^m ≤ 1 := by
    have v := t m (by unfold m; omega)
    simp only [Power,p106_l65,sub_zero,abs_mul,abs_pow,abs_of_pos z] at v
    exact v.le
  change |u m*(x-a)^m| ≤ _
  rw [show k+1+i = m by unfold m; omega,abs_mul,abs_pow,div_pow,
    le_div_iff₀ (pow_pos z m),mul_right_comm]
  exact (mul_le_of_le_one_left (by positivity) l).trans
    (pow_le_pow_left₀ (abs_nonneg _) hx m)

-- @286:80-83 AlternatingQuadraticOverGeometric
theorem exercise_4_5_8_d :
    Radius (Power (fun n => (-1:ℝ)^n*((n:ℝ)^2+1)/(n*4^n))) 4 := by
  let f := fun n : ℕ => (-1:ℝ)^n*((n:ℝ)^2+1)/(n*4^n)
  have h : ∀ᶠ n in atTop, f n ≠ 0 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_ne_zero (mul_ne_zero (by simp) (by positivity)) (by positivity)
  have t : Lim (ratio f) (1/4) := by
    have v := ((((invN.add_const 1).pow 2).add (invN.pow 2)).div
      ((((invN.pow 2).add_const 1).mul (invN.add_const 1)).mul_const 4) (by norm_num))
    norm_num [Pi.div_def,Pi.mul_def,Pi.pow_def,Pi.add_def] at v
    refine v.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [ratio,f,abs_div,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
      Nat.cast_add,Nat.cast_one,abs_of_pos (by positivity : 0 < (n:ℝ)),
      abs_of_pos (by positivity : 0 < (n:ℝ)+1),abs_of_pos (by norm_num : (0:ℝ) < 4)]
    rw [abs_of_pos (by positivity),abs_of_pos (by positivity),pow_succ]; field_simp; ring
  simpa using (theorem_4_5_3 h).2.2 _ (by norm_num : (0:ℝ) < 1/4) t

-- @287:23-33 TwiceDifferentiatedGeometric
theorem exercise_4_5_10 (h : |x| < 1) :
    OrderedSum (fun n => (n:ℝ)^2*x^n) (x*(1+x)/(1-x)^3) := by
  let v := fun n : ℕ => (n:ℝ)
  have t : inside v 1 := exercise_2_6_5_b.2.1
  have w (y : ℝ) (p : |y| < 1) : value v 0 y = y/(1-y)^2 := by
    have e := (p240_l142 t (show |y-0| < 1 by simpa using p)).2
    apply tendsto_nhds_unique e
    rw [sub_zero]
    have k := (example_4_5_6 (abs_lt.mp p)).2
    have j : OrderedSum (Tail (Power v y) 1) (y/(1-y)^2) := by
      rw [show Tail (Power v y) 1 = (fun i : ℕ => ((i:ℝ)+1)*y^(i+1)) by
        funext i; simp [Tail,definition_2_1_14,Power,p106_l65,v]]
      simpa [idx] using k
    simpa [prefixSum,v,Power,p106_l65] using! (p089_l24 1).mp j
  have k := theorem_4_5_4 t (show |x-0| < 1 by simpa using h)
  have e : value v 0 =ᶠ[𝓝 x] fun y => y/(1-y)^2 :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds h)).mono w
  have q : 0 < 1-x := sub_pos.mpr (lt_of_abs_lt h)
  have d := ((hasDerivAt_id' x).div (((hasDerivAt_id' x).const_sub 1).pow 2) (by simpa using pow_ne_zero 2 q.ne'))
  have z : value (dc v) 0 x = (1+x)/(1-x)^3 := by
    rw [← (k.1.congr_of_eventuallyEq e.symm).deriv]
    convert! d.deriv.trans ?_ using 1
    norm_num; field_simp; ring
  have j := scaleOrdered x k.2
  rw [sub_zero,z,← weightTail] at j
  simpa [prefixSum,v,Power,p106_l65,sq,mul_div_assoc] using! (p089_l24 1).mp j

lemma removeConstant (h : inside u R) :
    inside (Tail u 1) R ∧ ∀ x, |x-a| < R →
      value u a x = u 0+(x-a)*value (Tail u 1) a x := by
  have e (z : ℝ) : Tail (Power u z) 1 = fun n => z*Power (Tail u 1) z n := by
    ext n; simp [Tail,definition_2_1_14,Power,p106_l65,pow_succ]; ring
  have k : inside (Tail u 1) R := by
    intro z hz
    by_cases w : z = 0
    · subst z; exact (p106_l73 _).1
    have t : Summable (Tail (Power u z) 1) := (summable_nat_add_iff 1).mpr (absoluteBridge.mp (h z hz))
    rw [e] at t
    exact absoluteBridge.mpr (by simpa [← mul_assoc,w] using t.mul_left z⁻¹)
  refine ⟨k,fun x hx => ?_⟩
  have d := scaleOrdered (x-a) (p240_l142 k hx).2
  rw [← e,p089_l24] at d
  simpa [prefixSum,Power,p106_l65] using tendsto_nhds_unique (p240_l142 h hx).2 d

-- @287:81-90 AccumulatingZerosAtCenter
theorem exercise_4_5_14 (h : inside u R) (p : 0 < R)
    {t : ℕ → ℝ} (l : Lim t a) (w : ∀ n, t n ≠ a) (z : ∀ n, value u a (t n) = 0) :
    ∀ x, |x-a| < R → value u a x = 0 := by
  have b : ∀ᶠ n in atTop, |t n-a| < R := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp l R p
  have k (n : ℕ) : inside (Tail u n) R ∧ ∀ᶠ i in atTop, value (Tail u n) a (t i) = 0 := by
    induction n with
    | zero => exact ⟨h,Eventually.of_forall z⟩
    | succ n ih =>
      have y := removeConstant (a := a) ih.1
      have c := (theorem_4_5_4 ih.1 (show |a-a| < R by simpa using p)).1.continuousAt.tendsto.comp l
      have d : (Tail u n) 0 = 0 := by
        rw [← centerValue (Tail u n) a]
        exact tendsto_nhds_unique c (tendsto_const_nhds.congr' (EventuallyEq.symm ih.2))
      rw [show Tail u (n+1) = Tail (Tail u n) 1 by
        ext i; simp [Tail,definition_2_1_14]; congr 1; omega]
      refine ⟨y.1,?_⟩
      filter_upwards [b,ih.2] with i hi e
      rw [y.2 _ hi,d,zero_add] at e
      exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (w i))
  have zero (n) : u n = 0 := by
    have c := (theorem_4_5_4 (k n).1 (show |a-a| < R by simpa using p)).1.continuousAt.tendsto.comp l
    have d := tendsto_nhds_unique c (tendsto_const_nhds.congr' (EventuallyEq.symm (k n).2))
    simpa [centerValue,Tail,definition_2_1_14] using d
  intro x _
  simp [value,Power,p106_l65,zero]

-- @290:26-40 NonnegativeAbelFiniteOrInfinite
theorem exercise_4_5_33 (h : inside u 1) (p : ∀ n, 0 ≤ u n) :
    ∃ s : EReal, p211_l03 u s ∧ Tendsto (fun x => (value u 0 x : EReal)) (𝓝[<] 1) (𝓝 s) := by
  by_cases k : seriesConv u
  · obtain ⟨s,t⟩ := k
    refine ⟨s,EReal.tendsto_coe.mpr t,EReal.tendsto_coe.mpr ?_⟩
    simpa using theorem_4_5_12_a (u := u) (a := 0) one_pos
      (show OrderedSum (Power u 1) s by rw [show Power u 1 = u by funext i; simp [Power,p106_l65]]; exact t)
  have v := (theorem_4_3_8 p).2.1 k
  refine ⟨⊤,EReal.tendsto_coe_nhds_top_iff.mpr v,EReal.tendsto_coe_nhds_top_iff.mpr ?_⟩
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨n,hn⟩ := (v.eventually (eventually_gt_atTop b)).exists
  have d : Continuous (fun x => prefixSum (Power u x) n) := by
    unfold prefixSum Power p106_l65; fun_prop
  have g : b < prefixSum (Power u 1) n := by rw [show Power u 1 = u by funext i; simp [Power,p106_l65]]; exact hn
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one,
    d.continuousWithinAt.eventually (lt_mem_nhds g)] with x hx e
  have s := (p240_l142 h (show |x-0| < 1 by rw [sub_zero,abs_of_pos hx.1]; exact hx.2)).2
  rw [sub_zero] at s
  exact e.le.trans (((p092_l30 (x := Power u x) fun i =>
    mul_nonneg (p i) (pow_nonneg hx.1.le _)).2.1 _ s).1 (mem_range_self n))

abbrev UniformGeometricRemainder := @exercise_4_5_5 -- 286:34-47
abbrev AlternatingQuadraticOverGeometric := @exercise_4_5_8_d -- 286:80-83
abbrev TwiceDifferentiatedGeometric := @exercise_4_5_10 -- 287:23-33
abbrev AccumulatingZerosAtCenter := @exercise_4_5_14 -- 287:81-90
abbrev NonnegativeAbelFiniteOrInfinite := @exercise_4_5_33 -- 290:26-40

end Trench.IntroductionToRealAnalysis.Chapter04
