import Zorich.MathematicalAnalysis1.Chapter03.Series

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology
variable {a : ℕ → ℝ} {r : ℝ}

def root (u : ℕ → ℝ) (n : ℕ) := |u n| ^ (1/rank n)
def ratio (u : ℕ → ℝ) (n : ℕ) := |u (n+1)/u n|

lemma rootPow (u : ℕ → ℝ) (n : ℕ) : root u n ^ (n+1) = |u n| := by
  unfold root
  rw [show rank n = ((n+1:ℕ):ℝ) by simp [rank],one_div,
    Real.rpow_inv_natCast_pow (abs_nonneg _) (by omega)]

-- 120:27-48 corollary RootTestBelow | A real geometric majorant exists below the extended threshold.
theorem corollary_3_1_9_a (h : upper (root a) < 1) : conv (fun n => |a n|) := by
  obtain ⟨q,hq,l⟩ := EReal.lt_iff_exists_real_btwn.mp h
  have q1 : q < 1 := by exact_mod_cast l
  have t := eventually_lt_of_limsup_lt hq
  have p (i) : 0 ≤ root a i := Real.rpow_nonneg (abs_nonneg _) _
  obtain ⟨i,k⟩ := t.exists
  have q0 := (p i).trans_lt (EReal.coe_lt_coe_iff.mp k)
  have s := (hasSum_geometric_of_lt_one q0.le q1).mul_right q
  refine corollary_3_1_8 (b := fun n => q^n*q) ?_ ⟨_,s.tendsto_sum_nat⟩
  filter_upwards [t] with n hn
  rw [← pow_succ,← rootPow a n]
  exact pow_le_pow_left₀ (p n) (EReal.coe_lt_coe_iff.mp hn).le _

-- 120:27-54 corollary RootTestAbove | Vanishing terms would bound the tail roots by one.
theorem corollary_3_1_9_b (h : 1 < upper (root a)) : ¬ conv a := by
  intro c
  apply h.not_ge
  apply limsup_le_of_le (by isBoundedDefault)
  filter_upwards [(corollary_3_1_7 c).abs.eventually (gt_mem_nhds
    (by norm_num : |(0:ℝ)| < 1))] with i hi
  have k : root a i ≤ 1 := by
    by_contra! b
    have u := one_le_pow₀ b.le (n := i+1)
    rw [rootPow] at u
    exact hi.not_ge u
  unfold extSeq
  exact_mod_cast k

def powerTerm (k n : ℕ) := 1/(rank n)^k
lemma threshold (k : ℕ) :
    upper (root (powerTerm k)) = 1 ∧ Tendsto (ratio (powerTerm k)) atTop (𝓝 1) := by
  have u : Tendsto (root (powerTerm k)) atTop (𝓝 1) := by
    have t : Tendsto (fun n => ((rank n ^ (1/rank n))^k)⁻¹) atTop (𝓝 1) := by
      simpa using (corollary_3_1_1.pow k).inv₀ (by simp)
    apply t.congr
    intro n
    have p := rank_pos n
    rw [root,powerTerm,abs_of_pos (by positivity),one_div,one_div,
      Real.inv_rpow (by positivity),← Real.rpow_natCast_mul p.le, mul_comm (k:ℝ),
      Real.rpow_mul_natCast p.le]
  refine ⟨by simpa using (EReal.tendsto_coe.mpr u).limsup_eq,?_⟩
  have t : Tendsto (fun n => (((rank n+1)/rank n)^k)⁻¹) atTop (𝓝 1) := by
    simpa using (example_3_1_2.1.pow k).inv₀ (by simp)
  apply t.congr
  intro n
  have p := rank_pos n
  rw [ratio,powerTerm,powerTerm,show rank (n+1) = rank n+1 by simp [rank],
    abs_of_pos (by positivity),div_pow]
  field_simp

lemma squareAbsolute : conv (fun n => |powerTerm 2 n|) := by
  have k : (fun n => |powerTerm 2 n|) = powerTerm 2 := by
    ext n; exact abs_of_nonneg (by unfold powerTerm; positivity)
  rw [k]; exact ⟨_,example_3_1_24.2.2⟩
lemma harmonicFailure : ¬ conv (powerTerm 1) := by
  change ¬ conv (fun n => powerTerm 1 n)
  simpa [powerTerm] using example_3_1_21.2.2.1

-- 120:37-80 corollary RootTestBorder | Reciprocal ranks and squares witness the two outcomes at one.
theorem corollary_3_1_9_c : upper (root (powerTerm 1)) = 1 ∧ ¬ conv (powerTerm 1) ∧
    upper (root (powerTerm 2)) = 1 ∧ conv (fun n => |powerTerm 2 n|) :=
  ⟨(threshold 1).1,harmonicFailure,(threshold 2).1,squareAbsolute⟩

def alternatingPower (x : ℝ) (n : ℕ) := (2+signs n)^(n+1)*x^(n+1)
lemma alternatingRoot (x : ℝ) (n : ℕ) :
    root (alternatingPower x) n = |2+signs n| * |x| := by
  rw [root,alternatingPower,abs_mul,abs_pow,abs_pow,← mul_pow,
    show rank n = ((n+1:ℕ):ℝ) by simp [rank],one_div,
    Real.pow_rpow_inv_natCast (by positivity) (by omega)]

-- 120:88-89 claim AlternatingPowerRoot | Even ranks attain the uniform upper bound.
theorem p120_l88 (x : ℝ) : upper (root (alternatingPower x)) = ↑(3*|x|) := by
  have t : Tendsto (root (alternatingPower x) ∘ evenSlot) atTop (𝓝 (3*|x|)) := by
    convert tendsto_const_nhds using 1
    ext n; norm_num [Function.comp_def,alternatingRoot,signsEven]
  refine le_antisymm (limsup_le_of_le (by isBoundedDefault) (.of_forall fun n => ?_))
    (partialBounds (x := root (alternatingPower x)) evenInc (EReal.tendsto_coe.mpr t)).2
  apply EReal.coe_le_coe_iff.mpr
  rw [alternatingRoot]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have k := abs_add_le (2:ℝ) (signs n)
  norm_num [signs,abs_pow] at k
  exact k

-- 120:81-98 example AlternatingPowerDomain | Complete the intermediate range and exclude both endpoints by the even terms.
theorem example_3_1_27 (x : ℝ) : (conv (alternatingPower x) ↔ |x| < 1/3) ∧
    (|x| < 1/3 → conv (fun n => |alternatingPower x n|)) := by
  have h (p : |x| < 1/3) : conv (fun n => |alternatingPower x n|) := by
    apply corollary_3_1_9_a
    rw [p120_l88]
    exact_mod_cast (show 3*|x| < 1 by linarith)
  refine ⟨⟨fun c => ?_,fun p => (p118_l25 (h p)).imp fun _ k => k.1⟩,h⟩
  by_contra! l
  obtain ⟨i,k⟩ := (((corollary_3_1_7 c).comp evenInc.tendsto_atTop).abs.eventually
    (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))).exists
  change |alternatingPower x (evenSlot i)| < 1 at k
  rw [← rootPow,alternatingRoot,signsEven] at k
  norm_num at k
  exact k.not_ge (one_le_pow₀ (by linarith : 1 ≤ 3*|x|))

-- 121:4-45 corollary RatioTestBelow | Ratios must be defined eventually.
theorem corollary_3_1_10_a (d : ∀ᶠ n in atTop, a n ≠ 0)
    (h : Tendsto (ratio a) atTop (𝓝 r)) (p : r < 1) : conv (fun n => |a n|) := by
  apply definition_3_1_21.mpr
  exact (summable_of_ratio_test_tendsto_lt_one p d
    (by change Tendsto (fun n => ratio a n) _ _ at h; simpa only [Real.norm_eq_abs,ratio,abs_div] using h)).abs

-- 121:46-51 corollary RatioTestAbove | Eventual strict growth rules out even conditional convergence.
theorem corollary_3_1_10_b (h : Tendsto (ratio a) atTop (𝓝 r)) (p : 1 < r) : ¬ conv a := by
  obtain ⟨N,t⟩ := eventually_atTop.mp (h.eventually (lt_mem_nhds p))
  have u (n) (hn : N ≤ n) : 0 < |a n| ∧ |a n| < |a (n+1)| := by
    have k : 1 < |a (n+1)/a n| := t n hn
    rw [abs_div] at k
    have b : a n ≠ 0 := by intro e; norm_num [e] at k
    exact ⟨abs_pos.mpr b,(one_lt_div (abs_pos.mpr b)).mp k⟩
  have m : Monotone (fun n => |a (n+N)|) := monotone_nat_of_le_succ fun n => by
    rw [Nat.succ_add]; exact (u _ (by omega)).2.le
  intro c
  have l := (corollary_3_1_7 c).abs.comp (tendsto_add_atTop_nat N)
  have z := ge_of_tendsto l (.of_forall fun n => m (Nat.zero_le n))
  simpa using (u N le_rfl).1.not_ge (by simpa using z)

-- 121:52-62 corollary RatioTestBorder | Both outcomes at the boundary have everywhere defined ratios.
theorem corollary_3_1_10_c : Tendsto (ratio (powerTerm 1)) atTop (𝓝 1) ∧
    ¬ conv (powerTerm 1) ∧ Tendsto (ratio (powerTerm 2)) atTop (𝓝 1) ∧
    conv (fun n => |powerTerm 2 n|) :=
  ⟨(threshold 1).2,harmonicFailure,(threshold 2).2,squareAbsolute⟩

-- 121:63-75 example FactorialPowerSeries | Start at one, without forming any ratio at x = 0.
theorem example_3_1_28 (x : ℝ) :
    conv (fun n => |x^(n+1)/(Nat.factorial (n+1) : ℝ)|) :=
  definition_3_1_21.mpr ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial x)).abs

-- 121:79-122:17 proposition Condensation | The zeroth condensed term is the original first term.
theorem proposition_3_1_2 (p : ∀ n, 0 ≤ a n) (m : Antitone a) :
    conv a ↔ conv (fun k => (2:ℝ)^k*a (2^k-1)) := by
  let f := fun n : ℕ => a (n-1)
  have c := summable_condensed_iff_of_nonneg (f := f) (fun _ => p _)
    (fun _ _ _ h => m (Nat.sub_le_sub_right h _))
  rw [positiveBridge p,positiveBridge (fun i => mul_nonneg (by positivity) (p _)),c]
  simpa [f] using (summable_nat_add_iff (f := f) 1)

-- 122:19-57 corollary PowerSeriesCriterion | The p-test includes the original rational scope and all real exponents.
theorem corollary_3_1_p (p : ℝ) : conv (fun n => 1/(rank n)^p) ↔ 1 < p := by
  rw [positiveBridge (fun n => by have := rank_pos n; positivity)]
  simpa [rank] using ((summable_nat_add_iff (f := fun n => 1/(n:ℝ)^p) 1).trans
    Real.summable_one_div_nat_rpow)

abbrev RootTestBelow := @corollary_3_1_9_a
abbrev RootTestAbove := @corollary_3_1_9_b
abbrev RootTestBorder := @corollary_3_1_9_c
abbrev AlternatingPowerRoot := @p120_l88
abbrev AlternatingPowerDomain := @example_3_1_27
abbrev RatioTestBelow := @corollary_3_1_10_a
abbrev RatioTestAbove := @corollary_3_1_10_b
abbrev RatioTestBorder := @corollary_3_1_10_c
abbrev FactorialPowerSeries := @example_3_1_28
abbrev Condensation := @proposition_3_1_2
abbrev PowerSeriesCriterion := @corollary_3_1_p

end
end Zorich.MathematicalAnalysis1.Chapter03
