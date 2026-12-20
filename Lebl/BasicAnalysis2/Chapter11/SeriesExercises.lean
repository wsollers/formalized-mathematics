import Lebl.BasicAnalysis2.Chapter11.Differentiation

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Set Filter Metric Complex
open FormalMultilinearSeries
open scoped Topology ENNReal NNReal

def p161_l40 (k m : ℕ) : ℝ :=
  if k = m then 1 else if k < m then -(1/2 : ℝ)^(m-k) else 0
abbrev TriangularArray := p161_l40 -- 161:40-50 Indices shifted together; geometric upper triangle and unit diagonal.

private theorem rowTail (k : ℕ) (n : ℕ) :
    TriangularArray k (n+(k+1)) = -((1/2 : ℝ)^n*(1/2)) := by
  unfold TriangularArray p161_l40
  rw [if_neg (by omega),if_pos (by omega),show n+(k+1)-k = n+1 by omega,pow_succ]
private theorem diagonal (k : ℕ) (g : ℝ → ℝ) (z : g 0 = 0) :
    (∑ m ∈ Finset.range (k+1), g (TriangularArray k m)) = g 1 := by
  rw [Finset.sum_range_succ,Finset.sum_eq_zero]
  · simp [TriangularArray,p161_l40]
  · intro i hi; have l := Finset.mem_range.mp hi
    simp [TriangularArray,p161_l40,l.ne',not_lt.mpr l.le,z]
private theorem half : HasSum (fun n : ℕ => (1/2 : ℝ)^n*(1/2)) 1 := by
  convert! (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).mul_right (1/2) using 1; norm_num

theorem exercise_11_3_1_a (k : ℕ) : HasSum (fun m => |TriangularArray k m|) 2 := by
  rw [← hasSum_nat_add_iff' (k+1),diagonal k abs abs_zero]
  have e (n : ℕ) : |(1/2 : ℝ)^n*(1/2)| = (1/2)^n*(1/2) := abs_of_nonneg (by positivity)
  simp_rw [rowTail,abs_neg,e]
  norm_num; exact half
abbrev AbsoluteRow := exercise_11_3_1_a -- 161:51-55 Each absolute row totals two.

private theorem column (m : ℕ) :
    HasSum (fun k => TriangularArray k m) ((1/2 : ℝ)^m) ∧
    HasSum (fun k => |TriangularArray k m|) (2-(1/2 : ℝ)^m) := by
  have e : ∀ k, m < k → TriangularArray k m = 0 := by
    intro k h; simp [TriangularArray,p161_l40,h.ne',not_lt.mpr h.le]
  have t : (∑ k ∈ Finset.range m, (1/2 : ℝ)^(m-k)) = 1-(1/2 : ℝ)^m := by
    rw [← Finset.sum_range_reflect]
    calc
      _ = ∑ k ∈ Finset.range m, (1/2 : ℝ)^k*(1/2) := Finset.sum_congr rfl fun k hk => by
        have := Finset.mem_range.mp hk
        rw [show m-(m-1-k) = k+1 by omega,pow_succ]
      _ = _ := by rw [← Finset.sum_mul,geom_sum_eq (by norm_num : (1/2 : ℝ) ≠ 1)]; ring
  have j (k : ℕ) (hk : k ∈ Finset.range m) : TriangularArray k m = -(1/2 : ℝ)^(m-k) := by
    have l := Finset.mem_range.mp hk
    simp [TriangularArray,p161_l40,l.ne,l]
  constructor
  · convert! hasSum_sum_of_ne_finset_zero (s := Finset.range (m+1)) (f := fun k => TriangularArray k m)
      (fun k h => e k (by simp at h; omega)) using 1
    rw [Finset.sum_range_succ,Finset.sum_congr rfl j,Finset.sum_neg_distrib,t]
    simp [TriangularArray,p161_l40] <;> ring
    all_goals infer_instance
  · convert! hasSum_sum_of_ne_finset_zero (s := Finset.range (m+1)) (f := fun k => |TriangularArray k m|)
      (fun k h => by rw [e k (by simp at h; omega),abs_zero]) using 1
    rw [Finset.sum_range_succ,Finset.sum_congr rfl (fun k hk => by
      rw [j k hk,abs_neg,abs_of_nonneg (by positivity)]),t]
    simp [TriangularArray,p161_l40] <;> ring
    all_goals infer_instance
theorem exercise_11_3_1_b (m : ℕ) : HasSum (fun k => |TriangularArray k m|) (2-(1/2 : ℝ)^m) :=
  (column m).2
abbrev AbsoluteColumn := exercise_11_3_1_b -- 161:56-60 Absolute column m+1 totals two minus 2 to the power −m.
theorem exercise_11_3_1_c : ¬ Summable (fun k => ∑' m, |TriangularArray k m|) := by
  simp_rw [(exercise_11_3_1_a _).tsum_eq]; intro h; have e := tendsto_nhds_unique h.tendsto_atTop_zero tendsto_const_nhds; norm_num at e
abbrev InfiniteTotalVariation := exercise_11_3_1_c -- 161:61-68 Absolute double summation fails.
theorem exercise_11_3_1_d : HasSum (fun k => ∑' m, TriangularArray k m) 0 := by
  have t (k : ℕ) : HasSum (fun m => TriangularArray k m) 0 := by
    rw [← hasSum_nat_add_iff' (k+1)]
    have e : (∑ i ∈ Finset.range (k+1), TriangularArray k i) = 1 := diagonal k id rfl
    simpa [rowTail,e,Pi.neg_def] using half.neg
  simp_rw [(t _).tsum_eq]; exact hasSum_zero
abbrev RowsFirst := exercise_11_3_1_d -- 161:69-76 Summing rows first gives zero.
theorem exercise_11_3_1_e : HasSum (fun m => ∑' k, TriangularArray k m) 2 := by
  simp_rw [(column _).1.tsum_eq]
  convert! hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) using 1
  norm_num
abbrev ColumnsFirst := exercise_11_3_1_e -- 161:77-85 Summing columns first gives two, so Fubini cannot be used.

theorem p161_l85 : (∑' k, ∑' m, TriangularArray k m) ≠ (∑' m, ∑' k, TriangularArray k m) ∧
    ¬ Summable (fun k => ∑' m, |TriangularArray k m|) := by
  rw [exercise_11_3_1_d.tsum_eq,exercise_11_3_1_e.tsum_eq]
  exact ⟨by norm_num,exercise_11_3_1_c⟩
abbrev IterationDisagrees := p161_l85 -- 161:85-85 The two orders have unequal totals and the absolute summability hypothesis fails.

def reciprocalCoeff (a : ℝ) (n : ℕ) : ℂ :=
  (1/(1-I*a)^(n+1)*I^n + 1/(1-(-I)*a)^(n+1)*(-I)^n)/2
theorem exercise_11_3_2_a (a : ℝ) (x : ℂ) (h : ‖x-a‖ < 1) :
    HasSum (fun n => reciprocalCoeff a n*(x-a)^n) (1/(1+x^2)) := by
  have s (w : ℂ) (hw : ‖w‖ = 1) (k : w.re = 0) :
      HasSum (fun n : ℕ => 1/(1-w*a)^(n+1)*w^n*(x-a)^n) (1/(1-w*x)) := by
    have l : 1 ≤ ‖1-w*a‖ := by simpa [k] using re_le_norm (1-w*a)
    have z : w*a ≠ 1 := fun e => by rw [e,sub_self,norm_zero] at l; linarith
    have t := (example_11_3_3 z).2.2 (w*x) (by rw [← mul_sub,norm_mul,hw,one_mul]; exact h.trans_le l)
    simpa only [← mul_sub,mul_pow,mul_assoc] using t
  convert! ((s I norm_I I_re).add (s (-I) (by simp) (by simp))).div_const 2 using 1
  · funext n; unfold reciprocalCoeff; ring
  have p : 1+x^2 = (1-I*x)*(1- -I*x) := by linear_combination x^2*I_sq
  have ne (w : ℂ) (e : w.re = 0) (n : ‖w‖ = 1) : 1-w*x ≠ 0 := by
    intro q
    have k := re_le_norm (1-w*a)
    rw [show 1-w*a = w*(x-a) by rw [mul_sub,← sub_eq_zero.mp q],norm_mul,n,one_mul] at k
    have j : (w*(x-a)).re = 1 := by rw [mul_sub,← sub_eq_zero.mp q]; simp [e]
    linarith
  rw [p]
  have i := ne I I_re norm_I
  have j := ne (-I) (by simp) (by simp)
  simp only [neg_mul,sub_neg_eq_add] at j ⊢
  field_simp; ring
abbrev LorentzianExpansions := exercise_11_3_2_a -- 161:86-89 Split the rational function into conjugate poles to obtain a series at each real point.

theorem exercise_11_3_2_b : Radius (reciprocalCoeff 0) = 1 := by
  apply le_antisymm
  · by_contra! h
    have t := (insideDisk (c := reciprocalCoeff 0) (z := 1) (by simpa using h)).tendsto_atTop_zero
    have T := t.comp (show Tendsto (fun n : ℕ => 4*n) atTop atTop from
      tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id)
    have e : I^4 = 1 := by rw [show 4 = 2*2 by decide,pow_mul,I_sq]; norm_num
    have d : (-I)^4 = 1 := by rw [show 4 = 2*2 by decide,pow_mul,neg_sq,I_sq]; norm_num
    simp [Function.comp_def,reciprocalCoeff,pow_mul,e,d] at T
  · simpa using radiusLower (c := reciprocalCoeff 0) (r := 1) fun z hz =>
      ⟨_,by simpa using! (exercise_11_3_2_a 0 z (by simpa using hz)).tendsto_sum_nat⟩
abbrev LorentzianUnitRadius := exercise_11_3_2_b -- 161:90-90 Along indices divisible by four the unit-radius term test fails.

theorem p160_l41 :
    AnalyticOnNhd ℝ (fun t : ℝ => (1:ℂ)/(1+(t:ℂ)^2)) univ ∧ Radius (reciprocalCoeff 0) = 1 := by
  refine ⟨fun t _ => ?_,exercise_11_3_2_b⟩
  have h := (proposition_11_3_4 (a := (t:ℂ)) (f := fun z => 1/(1+z^2))
    (c := reciprocalCoeff t) zero_lt_one (fun z hz => (exercise_11_3_2_a t z
      (by simpa [mem_ball,dist_eq_norm] using hz)).tendsto_sum_nat)).1
  exact ((h _ (mem_ball_self zero_lt_one)).restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt _)
abbrev AnalyticWithFiniteRadius := p160_l41 -- 160:41-49 Local analytic expansions on the whole line need not give infinite radius at zero.

theorem exercise_11_3_3_counterexample : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) univ ∧
    ({z : ℂ | (0 : ℂ) = 0} ∩ ball 0 1).Infinite := by
  exact ⟨fun _ _ => analyticAt_const,by simpa using (infinite_of_mem_nhds (0:ℂ) (ball_mem_nhds _ one_pos))⟩
abbrev ZeroEntireCounterexample := exercise_11_3_3_counterexample -- 162:3-4 The constant zero function has infinitely many zeros already in the first disk.

theorem exercise_11_3_3_corrected (f : ℂ → ℂ) (h : AnalyticOnNhd ℂ f univ)
    (e : ∃ z, f z ≠ 0) (n : ℕ) : ({z | f z = 0} ∩ ball 0 n).Finite := by
  by_contra j
  obtain ⟨x,_,k⟩ := Set.Infinite.exists_accPt_of_subset_isCompact j (isCompact_closedBall (0 : ℂ) n)
    (fun _ hz => ball_subset_closedBall hz.2)
  obtain ⟨z,v⟩ := e
  exact v (h.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ x)
    ((accPt_iff_frequently_nhdsNE.mp k).mono fun _ hz => hz.1) (mem_univ z))
abbrev EntireZerosLocallyFinite := exercise_11_3_3_corrected -- 162:3-4 Excluding the identically zero function restores finiteness by compactness.

theorem exercise_11_3_8 {U : Set ℂ} (u : IsOpen U) (v : IsConnected U) {f : ℂ → ℂ}
    (h : AnalyticOnNhd ℂ f U) (x : ℝ) (hx : (x : ℂ) ∈ U)
    (e : ∀ t : ℝ, (t : ℂ) ∈ U → f t = 0) : EqOn f 0 U := by
  have l : Tendsto ofReal (𝓝[≠] x) (𝓝[≠] (x : ℂ)) := tendsto_nhdsWithin_iff.mpr
    ⟨continuous_ofReal.continuousWithinAt,by filter_upwards [self_mem_nhdsWithin] with t ht using fun q => ht (ofReal_injective q)⟩
  apply h.eqOn_zero_of_preconnected_of_frequently_eq_zero v.2 hx
  intro k
  obtain ⟨t,a,b⟩ := ((l.eventually k).and
    (l.eventually (mem_nhdsWithin_of_mem_nhds (u.mem_nhds hx)))).exists
  exact a (e t b)
abbrev VanishingOnRealSlice := @exercise_11_3_8 -- 162:17-18 The real slice contains accumulation points in the domain.

theorem exercise_11_3_10 (f : ℂ → ℂ) (h : AnalyticOnNhd ℂ f univ) (a b : ℝ) (e : a < b)
    (k : ∀ x ∈ Ioo a b, (f x).im = 0) : ∀ x : ℝ, (f x).im = 0 := by
  have s : AnalyticOnNhd ℝ (fun t : ℝ => (f t).im) univ := by
    intro x _
    exact (imCLM.analyticAt _).comp (((h x trivial).restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt _))
  obtain ⟨x,hx⟩ := nonempty_Ioo.mpr e
  exact fun t => s.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (mem_univ x) ((eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds
      (isOpen_Ioo.mem_nhds hx))).mono fun y hy => k y hy).frequently (mem_univ t)
abbrev RealityOnWholeAxis := exercise_11_3_10 -- 162:42-43 Apply real uniqueness to the imaginary part of the restriction.

theorem exercise_11_3_11 (c : ℕ → ℂ) (h : ∀ n, ‖c n‖ ≤ 1) (z w : ℂ) (k : ‖z‖ < 1)
    (t : OrderedSum (fun n => c n*z^n) w) : ‖w‖ ≤ 1/(1-‖z‖) := by
  have m := hasSum_geometric_of_lt_one (norm_nonneg z) k
  rw [one_div]
  apply le_of_tendsto_of_tendsto' (show Tendsto _ atTop (𝓝 ‖w‖) from
    (show Tendsto _ atTop (𝓝 w) from t).norm) m.tendsto_sum_nat
  exact fun n => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by
    rw [norm_mul,norm_pow]; exact mul_le_of_le_one_left (by positivity) (h i))
abbrev UnitCoefficientEstimate := exercise_11_3_11 -- 162:44-54 A coefficient bound of one gives the geometric envelope in the unit disk.

theorem exercise_11_3_4 {U : Set ℂ} (v : IsConnected U) (h0 : (0 : ℂ) ∈ U)
    {f : ℂ → ℂ} (h : AnalyticOnNhd ℂ f U)
    (e : ∀ n, iteratedDeriv n (fun t : ℝ => f t) 0 = 0) : EqOn f 0 U := by
  have s : AnalyticAt ℝ (fun t : ℝ => f t) 0 :=
    ((show AnalyticAt ℂ f ((0 : ℝ) : ℂ) by simpa using h 0 h0).restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt _)
  obtain ⟨P,r,H⟩ := s
  have t : ∀ᶠ y : ℝ in 𝓝 0, f y = 0 := by
    filter_upwards [H.eventually_hasSum_sub] with y hy
    have w (n : ℕ) : P.coeff n = 0 := by
      simpa [p156_l61 H,nsmul_eq_mul,Nat.factorial_ne_zero] using e n
    simp [apply_eq_pow_smul_coeff,w] at hy
    exact hy.unique hasSum_zero
  apply h.eqOn_zero_of_preconnected_of_frequently_eq_zero v.2 h0
  intro k
  have l : Tendsto ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa using (continuous_ofReal.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto,
      by filter_upwards [self_mem_nhdsWithin] with x hx; simpa using hx⟩
  obtain ⟨x,q,w⟩ := ((l.eventually k).and (t.filter_mono nhdsWithin_le_nhds)).exists
  exact q w
abbrev FlatAnalyticIsZero := @exercise_11_3_4 -- 162:5-6 Zero real Taylor data force a zero germ and then global vanishing.

theorem exercise_11_3_5 {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) :
    let u := fun x : ℝ => f x
    let v := fun y : ℝ => -I*f (I*y)
    AnalyticAt ℝ u 0 ∧ AnalyticAt ℝ v 0 ∧ deriv u 0 = deriv v 0 := by
  have p : AnalyticAt ℂ (fun z => -I*f (I*z)) 0 :=
    analyticAt_const.mul ((show AnalyticAt ℂ f (I*0) by simpa using h).comp
      (analyticAt_const.mul analyticAt_id))
  have r (g : ℂ → ℂ) (s : AnalyticAt ℂ g 0) : AnalyticAt ℝ (fun x : ℝ => g x) 0 ∧
      deriv (fun x : ℝ => g x) 0 = deriv g 0 := by
    have k : AnalyticAt ℂ g ((0 : ℝ) : ℂ) := by simpa
    exact ⟨(k.restrictScalars (𝕜 := ℝ)).comp (ofRealCLM.analyticAt _),by
      simpa using (k.differentiableAt.hasDerivAt.comp_ofReal (z := 0)).deriv⟩
  refine ⟨(r f h).1,(r _ p).1,?_⟩
  rw [(r f h).2,(r _ p).2]
  have l := (((show AnalyticAt ℂ f (I*0) by simpa using h).differentiableAt.hasDerivAt.comp
    0 ((hasDerivAt_id' (0 : ℂ)).const_mul I)).const_mul (-I)).deriv
  simp only [Function.comp_def] at l
  rw [l]; simp only [mul_zero,mul_one]; linear_combination deriv f 0 * I_sq
abbrev RotatedDerivative := @exercise_11_3_5 -- 162:7-9 The two normalized axial restrictions are analytic and have equal first derivatives.

theorem exercise_11_3_6 {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) {M : ℝ}
    (m : ∀ n, ‖iteratedDeriv n f 0‖ ≤ M) (z : ℂ) :
    Summable (fun n => iteratedDeriv n f 0/(n.factorial : ℂ)*z^n) := by
  apply Summable.of_norm_bounded ((Real.summable_pow_div_factorial ‖z‖).mul_left M)
  intro n
  rw [norm_mul,norm_div,Complex.norm_natCast,norm_pow,div_mul_eq_mul_div,mul_div_assoc']
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (m n) (by positivity)) (by positivity)
abbrev BoundedJetEntireSeries := @exercise_11_3_6 -- 162:10-11 The exponential majorizes the Taylor series with bounded derivatives.

theorem exercise_11_3_7 (c : ℕ → ℂ) (r : Radius c = 1) (h : c 0 = 0)
    (e : ∃ n, c n ≠ 0) : ∃ k > 0, ∃ d : ℕ → ℂ, Radius d = 1 ∧ d 0 ≠ 0 ∧
      ∀ z : ℂ, ‖z‖ < 1 → (∑' n, c n*z^n) = z^k*(∑' n, d n*z^n) := by
  let k := Nat.find e
  let d := fun n => c (n+k)
  have l : c k ≠ 0 := Nat.find_spec e
  have z0 (i : ℕ) (a : i < k) : c i = 0 := not_ne_iff.mp (Nat.find_min e a)
  have R : Radius d = Radius c := by
    have t (s : ℝ≥0) (p : 0 < s) :
        Summable (fun n => ‖d n‖*(s : ℝ)^n) ↔ Summable (fun n => ‖c n‖*(s : ℝ)^n) := by
      rw [← summable_nat_add_iff k (f := fun n => ‖c n‖*(s : ℝ)^n)]
      simp only [d,pow_add,← mul_assoc]
      exact ⟨fun w => w.mul_right _,fun w => by
        simpa [mul_assoc,p.ne'] using w.mul_right ((s : ℝ)^k)⁻¹⟩
    apply le_antisymm <;> apply le_of_forall_lt_imp_le_of_dense <;> intro s hs <;>
      obtain ⟨b,a,u⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs <;>
      have p : 0 < b := by exact_mod_cast (zero_le.trans_lt a : 0 < (b : ℝ≥0∞))
    · exact a.le.trans ((ofScalars ℂ c).le_radius_of_summable (by
        simpa [ofScalars_norm] using (t b p).mp (radial u)))
    · exact a.le.trans ((ofScalars ℂ d).le_radius_of_summable (by
        simpa [ofScalars_norm] using (t b p).mpr (radial u)))
  refine ⟨k,Nat.pos_of_ne_zero (by intro q; exact l (q ▸ h)),d,R.trans r,by simpa [d] using l,?_⟩
  intro z hz
  have s := insideDisk (c := c) (z := z) (by simpa [r,← ofReal_norm] using hz)
  rw [← s.sum_add_tsum_nat_add k,Finset.sum_eq_zero (fun i hi => by rw [z0 i (Finset.mem_range.mp hi),zero_mul]),
    zero_add,← tsum_mul_left]
  exact tsum_congr fun n => by unfold d; rw [pow_add]; ring
abbrev RemoveInitialZeros := exercise_11_3_7 -- 162:12-16 Shift past the first nonzero coefficient; the radius remains one.

abbrev p162_l19 (a : ℂ) (n : ℕ) := Ring.choose a n
abbrev ComplexBinomial := p162_l19 -- 162:19-26 The generalized falling-product binomial coefficient.
theorem exercise_11_3_9_a (a : ℂ) :
    (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n => ComplexBinomial a n*z^n) ((1+z)^a)) ∧
    (∀ n : ℕ, a = n → Radius (ComplexBinomial a) = ⊤) ∧
    ((∀ n : ℕ, a ≠ n) → Radius (ComplexBinomial a) = 1) := by
  refine ⟨fun z hz => ?_,fun n e => by subst a; exact binomialSeries_radius_eq_top_of_nat,
    fun e => binomialSeries_radius_eq_one e⟩
  simpa [binomialSeries,FormalMultilinearSeries.ofScalars_apply_eq,ComplexBinomial,p162_l19,mul_comm] using
    (Complex.one_add_cpow_hasFPowerSeriesOnBall_zero (a := a)).hasSum (y := z)
      (by simpa [Metric.mem_eball,edist_dist,← ofReal_norm] using hz)
abbrev GeneralizedBinomialRadius := exercise_11_3_9_a -- 162:27-38 Binomial radius is infinite exactly at nonnegative integral exponents.

theorem exercise_11_3_9_b (a : ℂ) (x : ℝ) (h : |x| < 1) :
    let F := fun t : ℝ => ∑' n, ComplexBinomial a n*(t : ℂ)^n
    F x = (1+(x : ℂ))^a ∧ (1+(x : ℂ))*deriv F x = a*F x := by
  intro F
  have e : F =ᶠ[𝓝 x] fun t : ℝ => (1+(t : ℂ))^a := by
    filter_upwards [Ioo_mem_nhds (abs_lt.mp h).1 (abs_lt.mp h).2] with t ht
    exact ((exercise_11_3_9_a a).1 t (by simpa using abs_lt.mpr ht)).tsum_eq
  have p : 0 < (1+(x : ℂ)).re := by simp; linarith [(abs_lt.mp h).1]
  have k : 1+(x : ℂ) ≠ 0 := fun v => by simp [v] at p
  have d := (((hasDerivAt_id' (x : ℂ)).const_add 1).cpow_const (c := a) (Or.inl p)).comp_ofReal
  refine ⟨e.eq_of_nhds,?_⟩
  rw [e.deriv_eq,e.eq_of_nhds,d.deriv,cpow_sub _ _ k,cpow_one]
  field_simp
abbrev BinomialDifferentialEquation := exercise_11_3_9_b -- 162:39-41 On the real diameter the series is the indicated power and solves its first-order equation.

end Lebl.BasicAnalysis2.Chapter11
