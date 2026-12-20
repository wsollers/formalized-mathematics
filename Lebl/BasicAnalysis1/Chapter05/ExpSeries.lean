import Lebl.BasicAnalysis1.Chapter05.Logarithm
import Lebl.BasicAnalysis1.Chapter04.TaylorExercises
import Lebl.BasicAnalysis1.Chapter02.PowerSeries
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Instances.RealVectorSpace

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Real Set Filter
open scoped Topology ContDiff

theorem remark_5_4_4 (E : ℝ → ℝ) :
    (E 0 = 1 ∧ ∀ x, HasDerivAt E (E x) x) ↔
    ∀ x, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, x^i/(i.factorial:ℝ)) atTop (𝓝 (E x)) := by
  constructor
  · rintro ⟨u,d⟩
    rw [p210_l48 E u d]
    exact fun x => (Chapter02.example_2_6_7 x).2
  intro t
  have e : E = exp := funext fun x => tendsto_nhds_unique (t x) (Chapter02.example_2_6_7 x).2
  rw [e]; exact ⟨exp_zero,hasDerivAt_exp⟩
abbrev DifferentialAndSeriesExponential := remark_5_4_4

theorem exercise_5_4_3 (x : ℝ) :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, x^i/(i.factorial:ℝ)) atTop (𝓝 (exp x)) := by
  by_cases e : 0 = x
  · exact (Chapter02.example_2_6_7 x).2
  have u : UniqueDiffOn ℝ (uIcc 0 x) :=
    uniqueDiffOn_Icc (by rcases lt_or_gt_of_ne e with l|l <;> simp [l])
  have d (i : ℕ) : iteratedDeriv i exp = exp := by simpa using iteratedDeriv_exp_const_mul i 1
  apply (tendsto_add_atTop_iff_nat 1).mp
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have z := ((tendsto_add_atTop_iff_nat 1).mpr
    (summable_pow_div_factorial |x|).tendsto_atTop_zero).const_mul (exp (max 0 x))
  rw [mul_zero] at z
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) z
  obtain ⟨y,hy,r⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := exp) (n := n) e (by fun_prop)
  have w : taylorWithinEval exp n (uIcc 0 x) 0 x = ∑ i ∈ Finset.range (n+1), x^i/(i.factorial:ℝ) := by
    rw [Chapter04.definition_4_3_1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv u (by fun_prop) left_mem_uIcc,d,exp_zero,sub_zero]
    ring
  rw [norm_sub_rev,← w,r,d,Real.norm_eq_abs,abs_div,abs_mul,abs_pow,abs_of_pos (exp_pos _),
    sub_zero,Nat.abs_cast,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr hy.2.le) (by positivity)
abbrev ExponentialByTaylorRemainder := exercise_5_4_3

def logPrefix (n : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range n, (-1:ℝ)^i * x^(i+1) / ((i:ℝ)+1)

theorem p212_l13 (n : ℕ) {t : ℝ} (h : t ≠ -1) :
    ∑ i ∈ Finset.range n, (-t)^i = 1/(1+t)-(-t)^n/(1+t) := by
  have k : -t ≠ 1 := fun e => h (by linarith)
  rw [geom_sum_eq k,show -t-1 = -(1+t) by ring,← sub_div,div_neg]
  ring
abbrev SignedGeometricPrefix := @p212_l13

theorem logError (n : ℕ) {x : ℝ} (h : -1 < x) :
    HasDerivAt (fun t => log (1+t)-logPrefix n t) ((-x)^n/(1+x)) x := by
  have u (m : ℕ) : HasDerivAt (logPrefix m) (∑ i ∈ Finset.range m, (-x)^i) x := by
    induction m with
    | zero => simpa [logPrefix,show logPrefix 0 = fun _ => 0 by ext; simp [logPrefix]]
        using (hasDerivAt_const x (0:ℝ))
    | succ m ih =>
      have w : logPrefix (m+1) = fun y => logPrefix m y + (-1:ℝ)^m*y^(m+1)/(m+1:ℝ) :=
        funext fun y => Finset.sum_range_succ _ _
      rw [w,Finset.sum_range_succ]
      apply ih.add
      convert! (((hasDerivAt_id' x).fun_pow (m+1)).const_mul ((-1:ℝ)^m)).div_const (m+1:ℝ) using 1
      rw [neg_eq_neg_one_mul x,mul_pow]
      simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
      field_simp <;> ring
  have l := ((hasDerivAt_id' x).const_add 1).log (by linarith)
  convert! l.sub (u n) using 1
  rw [p212_l13 n (by linarith)]; ring

theorem p212_l26 (n : ℕ) :
    |log 2-logPrefix n 1| ≤ 1/((n:ℝ)+1) := by
  have i : ContinuousOn (fun x : ℝ => (-x)^n/(1+x)) (Icc 0 1) :=
    (continuous_id.neg.pow _).continuousOn.div (continuous_const.add continuous_id).continuousOn
      (fun x hx => by linarith [hx.1])
  have j := primitive zero_le_one i (F := fun t => log (1+t)-logPrefix n t)
    (fun _ hx => logError n (by linarith [hx.1]))
  have v : area (fun x => x^n) 0 1 = 1/((n:ℝ)+1) := by
    rw [everywhere (F := fun x => x^(n+1)/((n:ℝ)+1)) (by fun_prop) ?_]
    · simp
    intro x
    convert! ((hasDerivAt_id' x).fun_pow (n+1)).div_const ((n:ℝ)+1) using 1
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    field_simp
  have k := exercise_5_2_15 (lemma_5_2_7 zero_le_one i)
  have s := k.2.trans (k.1.mono (lemma_5_2_7 zero_le_one (f := fun x => x^n) (by fun_prop))
    (fun x hx => by
      rw [abs_div,abs_pow,abs_neg,abs_of_nonneg hx.1,abs_of_pos (by linarith [hx.1] : 0 < 1+x)]
      exact div_le_self (pow_nonneg hx.1 _) (by linarith [hx.1])))
  rw [v,j,show logPrefix n 0 = 0 by simp [logPrefix]] at s
  norm_num at s; simpa using s
abbrev AlternatingHarmonicError := p212_l26

theorem exercise_5_4_4 {x : ℝ} (h : x ∈ Ioc (-1:ℝ) 1) :
    Tendsto (fun n => logPrefix n x) atTop (𝓝 (log (1+x))) := by
  rcases h.2.eq_or_lt with rfl|l
  · norm_num
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) _ tendsto_one_div_add_atTop_nhds_zero_nat
    intro n; rw [norm_sub_rev,Real.norm_eq_abs]; exact p212_l26 n
  have w : |x| < 1 := abs_lt.mpr ⟨h.1,l⟩
  have b : 0 < 1-|x| := sub_pos.mpr w
  have z := ((tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg x) w).div_const
    (1-|x|)).mul_const |x|
  rw [zero_div,zero_mul] at z
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) z
  rw [norm_sub_rev,Real.norm_eq_abs]
  let F := fun t => log (1+t)-logPrefix n t
  have base : F 0 = 0 := by simp [F,logPrefix]
  have bound {a b : ℝ} (i : a < b) (j : -|x| ≤ a) (k : b ≤ |x|) :
      |F b-F a| ≤ |x|^n/(1-|x|)*(b-a) := by
    have d (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt F ((-t)^n/(1+t)) t :=
      logError n (by linarith [ht.1])
    obtain ⟨t,ht,m⟩ := Chapter04.theorem_4_2_4 i
      (fun t ht => (d t ht).continuousAt.continuousWithinAt)
      (fun t ht => d t (Ioo_subset_Icc_self ht))
    rw [m,abs_mul,abs_div,abs_pow,abs_neg,abs_of_pos (sub_pos.mpr i),
      abs_of_pos (by linarith [ht.1] : 0 < 1+t)]
    apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr i.le)
    have a' : |t| ≤ |x| := abs_le.mpr ⟨j.trans ht.1.le,ht.2.le.trans k⟩
    exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) a' _)
      (by linarith) (by linarith [ht.1])
  change |F x| ≤ _
  rcases lt_trichotomy 0 x with e|rfl|e
  · simpa [base,abs_of_pos e] using bound e (by linarith [abs_nonneg x]) (le_abs_self x)
  · simp [base]
  simpa [base,abs_of_neg e] using bound e (by linarith [neg_le_abs x]) (abs_nonneg x)
abbrev LogSeriesThroughRightEndpoint := @exercise_5_4_4

theorem p212_l27 :
    Tendsto (fun n => ∑ i ∈ Finset.range n, (-1:ℝ)^i/((i:ℝ)+1)) atTop (𝓝 (log 2)) := by
  simpa [logPrefix,one_add_one_eq_two] using
    (exercise_5_4_4 (show (1:ℝ) ∈ Ioc (-1:ℝ) 1 by norm_num))
abbrev AlternatingHarmonicValue := p212_l27

theorem additiveOne (F : ℝ → ℝ) (h : Continuous F) (k : ∀ x y, F (x+y) = F x + F y)
    (w : F 1 = 1) (x : ℝ) : F x = x := by
  let u : ℝ →+ ℝ := {
    toFun := F
    map_zero' := by linarith [show F 0 = F 0+F 0 by simpa using k 0 0]
    map_add' := k }
  have t : F (x • (1:ℝ)) = x • F 1 := map_real_smul u h x 1
  simpa [w,smul_eq_mul] using t

theorem exercise_5_4_10 :
    (∀ E : ℝ → ℝ, Continuous E → (∀ x y, E (x+y) = E x*E y) → E 1 = exp 1 → E = exp) ∧
    (∀ L : ℝ → ℝ, ContinuousOn L (Ioi 0) →
      (∀ x y : ℝ, 0 < x → 0 < y → L (x*y) = L x+L y) →
        L (exp 1) = 1 → EqOn L log (Ioi 0)) := by
  constructor
  · intro E h k w
    have m (t : ℝ) : E t ≠ 0 := by
      intro z
      have i := k t (1-t)
      rw [add_sub_cancel,w,z,zero_mul] at i
      exact exp_ne_zero _ i
    have p (t : ℝ) : 0 < E t := by
      rw [← add_halves t,k,← sq]; exact sq_pos_of_ne_zero (m _)
    funext x
    have j := additiveOne (fun t => log (E t)) (h.log m)
      (fun a b => by rw [k,log_mul (m _) (m _)]) (by rw [w,log_exp]) x
    exact (exp_log (p x)).symm.trans (congrArg exp j)
  intro L h k w x hx
  have j := additiveOne (L ∘ exp) (h.comp_continuous continuous_exp fun t => exp_pos t)
    (fun a b => by simp only [Function.comp,exp_add,k _ _ (exp_pos _) (exp_pos _)]) w (log x)
  simpa [Function.comp,exp_log hx] using j
abbrev ContinuousExponentLawsDetermineBoth := exercise_5_4_10

theorem p213_l10 : ContDiff ℝ ∞ exp := by fun_prop
abbrev ExponentialIsSmooth := p213_l10

abbrev p213_l12 := expNegInvGlue
abbrev FlatExponential := p213_l12
theorem exercise_5_4_11_a (m : ℕ) :
    Tendsto (fun x : ℝ => exp (-1/x)/x^m) (𝓝[>] 0) (𝓝 0) := by
  apply ((expNegInvGlue.tendsto_polynomial_inv_mul_zero (Polynomial.X^m)).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  simp [expNegInvGlue,not_le.mpr (show 0 < x from hx),div_eq_mul_inv,mul_comm]
abbrev FlatBeatsEveryPower := exercise_5_4_11_a
theorem exercise_5_4_11_b : ContDiff ℝ ∞ FlatExponential := expNegInvGlue.contDiff
abbrev SmoothFlatExponential := exercise_5_4_11_b

theorem exercise_5_4_11_c (x : ℝ) :
    (∀ n, iteratedDeriv n FlatExponential 0 = 0) ∧
    HasSum (fun n => iteratedDeriv n FlatExponential 0 / n.factorial*x^n) 0 ∧
    (0 < x → FlatExponential x ≠ 0) := by
  have z (n : ℕ) : iteratedDeriv n FlatExponential 0 = 0 := by
    have h : EqOn FlatExponential (fun _ => 0) (Iic 0) :=
      fun _ ht => expNegInvGlue.zero_of_nonpos ht
    have i := iteratedDerivWithin_congr (n := n) h (show (0:ℝ) ∈ Iic 0 from mem_Iic.mpr le_rfl)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0)
      (show ContDiff ℝ n FlatExponential from expNegInvGlue.contDiff).contDiffAt (mem_Iic.mpr le_rfl),
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Iic 0) contDiff_const.contDiffAt (mem_Iic.mpr le_rfl),
      iteratedDeriv_const] at i
    simpa using i
  exact ⟨z,by simp only [z,zero_div,zero_mul]; exact hasSum_zero,
    fun hx => (expNegInvGlue.pos_of_pos hx).ne'⟩
abbrev FlatTaylorSeriesMissesPositiveSide := exercise_5_4_11_c

end Lebl.BasicAnalysis1.Chapter05
