import Bartle.RealAnalysis.Chapter09.IntegralTest
import Bartle.RealAnalysis.Chapter09.Subseries
import Bartle.RealAnalysis.Chapter03.Approximations
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

namespace Bartle.RealAnalysis.Chapter09
noncomputable section
open Chapter03 Chapter07 Filter Topology Finset Real MeasureTheory Set

def shifted (n : ℕ) : ℝ := 1/(((n:ℝ)+1)*(n+2))
def binary (n : ℕ) : ℝ := n/2^n
def cubicRoot (n : ℕ) : ℝ := 1/√((n:ℝ)^2*(n+1))
def factPower (n : ℕ) : ℝ := n.factorial/(n:ℝ)^n

-- 274:19-22 ShiftedProductSum
theorem exercise_9_2_1_a : (∀ n, ps shifted n = 1/2-1/((n:ℝ)+2)) ∧ sumsTo shifted (1/2) := by
  have e (n) : ps shifted n = 1/2-1/((n:ℝ)+2) := by
    induction n with
    | zero => norm_num [ps,definition_3_7_1]
    | succ n ih => rw [(p101_l26 _).2,ih,shifted]; push_cast; field_simp; ring
  refine ⟨e,?_⟩
  have t := ((tendsto_add_atTop_iff_nat 2).mpr example_3_1_6_a).const_sub (1/2)
  simpa only [sumsTo,p101_l37,Lim,funext e,Nat.cast_add,Nat.cast_ofNat,sub_zero] using t
-- 274:19-22 WeightedShiftDiverges
theorem exercise_9_2_1_b : divergent (fun n => (n:ℝ)/((n+1)*(n+2))) := by
  intro h
  apply example_3_7_6_b.2
  apply theorem_3_7_7_a _ (scaleSeries 6 h)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have e : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by positivity,by field_simp; nlinarith⟩
-- 385:59-59 RootOfTwoLimit
theorem hint_9_2_1_c : Lim (fun n => (2:ℝ)^(1/(n:ℝ))) 1 := by
  simpa using (tendsto_const_nhds (x := (2:ℝ))).rpow example_3_1_6_a (Or.inl (by norm_num))
-- 274:23-23 InverseRootOfTwoDivergence
theorem exercise_9_2_1_c : divergent (fun n => (2:ℝ)^(-1/(n:ℝ))) := by
  intro h
  have t : Lim (fun n => (2:ℝ)^(-1/(n:ℝ))) 1 := by
    simpa only [neg_div,rpow_neg (by norm_num : (0:ℝ) ≤ 2),inv_one] using
      hint_9_2_1_c.inv₀ one_ne_zero
  exact one_ne_zero (tendsto_nhds_unique t (theorem_3_7_3 h))

-- 274:23-23 BinaryWeightedSum
theorem exercise_9_2_1_d : sumsTo binary 2 := by
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (1/2:ℝ)) (by norm_num)
  norm_num [div_pow,div_eq_mul_inv] at h
  have g : HasSum binary 2 := by change HasSum (fun n : ℕ => (n:ℝ)/2^n) 2; simpa [div_eq_mul_inv] using h
  have t := (tendsto_add_atTop_iff_nat 1).mpr g.tendsto_sum_nat
  apply t.congr'
  filter_upwards with n; rw [psRange]; simp [binary]

-- 274:24-25 QuadraticRootDiverges
theorem exercise_9_2_2_a : divergent (fun n => 1/√((n:ℝ)*(n+1))) := by
  intro h
  have t : Lim (fun n => |(1/√((n:ℝ)*(n+1)))/(1/n)|) 1 := by
    have g := (example_3_1_6_a.const_add 1).sqrt.inv₀ (by norm_num)
    norm_num at g
    apply g.congr'; filter_upwards [eventually_ge_atTop 1] with n hn
    rw [abs_of_nonneg (by positivity),show (1:ℝ)+(n:ℝ)⁻¹ = n*(n+1)/n^2 by field_simp <;> ring,
      sqrt_div (by positivity),sqrt_sq (by positivity)]; field_simp
  exact example_3_7_6_b.2 (theorem_9_1_2 ((theorem_9_2_1_a (fun n hn => by positivity)
    (fun n hn => by positivity) t one_ne_zero).mp ((p266_l03 fun _ _ => by positivity).mpr h)))

theorem cubicLt (n : ℕ) (hn : 1 ≤ n) : cubicRoot n < (n:ℝ)^(-(3/2:ℝ)) := by
  rw [cubicRoot,rpow_neg (by positivity),show (3:ℝ)/2 = 1+1/2 by norm_num,
    rpow_add (by positivity),rpow_one,← sqrt_eq_rpow,sqrt_mul (by positivity),
    sqrt_sq (by positivity),one_div]
  gcongr; linarith
-- 274:24-25 CubicRootConvergence
theorem exercise_9_2_2_b : ordered cubicRoot :=
  theorem_3_7_7_a ((eventually_ge_atTop 1).mono fun n hn =>
    ⟨by unfold cubicRoot; positivity,(cubicLt n hn).le⟩)
    (orderedOfSummable (summable_nat_rpow.mpr (by norm_num)))

theorem factRatio (n : ℕ) (hn : 1 ≤ n) :
    ratio factPower n = (1+1/(n:ℝ))⁻¹ ^ n := by
  unfold ratio factPower; rw [Nat.factorial_succ]; push_cast
  rw [abs_of_nonneg (by positivity),show (1:ℝ)+1/n = (n+1)/n by field_simp <;> ring,
    inv_pow,div_pow,pow_succ]; field_simp
-- 385:61-61 FactorialRatioLimit
theorem hint_9_2_2_c : Lim (ratio factPower) (exp 1)⁻¹ ∧ (exp 1)⁻¹ < 1 := by
  refine ⟨((tendsto_one_add_div_pow_exp 1).inv₀ (exp_pos _).ne').congr' ?_,
    inv_lt_one_of_one_lt₀ (one_lt_exp_iff.mpr one_pos)⟩
  filter_upwards [eventually_ge_atTop 1] with n hn; rw [factRatio _ hn,inv_pow]
theorem factNZ : NZ factPower := by intro n hn; unfold factPower; positivity
-- 274:26-26 FactorialOverPower
theorem exercise_9_2_2_c : Absolute factPower :=
  (corollary_9_2_5 factNZ hint_9_2_2_c.1).1 hint_9_2_2_c.2
-- 274:26-26 OscillatingQuotient
theorem exercise_9_2_2_d : divergent (fun n => (-1:ℝ)^n*n/(n+1)) := by
  intro h
  have t := (theorem_3_7_3 h).abs
  have p (n : ℕ) : |(n:ℝ)+1| = n+1 := abs_of_nonneg (by positivity)
  simp only [abs_div,abs_mul,abs_pow,p,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast,abs_zero] at t
  have g := t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  obtain ⟨n,l,e⟩ := (g.and (eventually_ge_atTop 1)).exists
  have : (1:ℝ) ≤ n := by exact_mod_cast e
  field_simp at l; linarith

-- 274:61-63 ShiftedProductErrors
theorem exercise_9_2_12_a :
    (∀ n, 1/2-ps shifted n < 1/((n:ℝ)+1)) ∧
    |1/2-ps shifted 4| = 1/6 ∧ |1/2-ps shifted 10| = 1/12 ∧ |1/2-ps shifted 999| < 1/1000 := by
  simp_rw [exercise_9_2_1_a.1,sub_sub_cancel]
  refine ⟨fun n => by gcongr <;> linarith,?_⟩; norm_num

-- 386:28-29 ShiftedIntegralMajorant
theorem hint_9_2_12_a (n : ℕ) : Improper (fun t => t^(-2:ℝ)) ((n:ℝ)+1) (1/(n+1)) ∧
    1/2-ps shifted n < 1/((n:ℝ)+1) := by
  have p : 0 < (n:ℝ)+1 := by positivity
  refine ⟨⟨fun b l => theorem_7_2_7 l (.inr ?_),?_⟩,exercise_9_2_12_a.1 n⟩
  · exact fun x hx y _ h => rpow_le_rpow_of_nonpos (p.trans_le hx.1) h (by norm_num)
  · have t := intervalIntegral_tendsto_integral_Ioi ((n:ℝ)+1)
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) p) tendsto_id
    rw [integral_Ioi_rpow_of_lt (by norm_num) p,show (-2:ℝ)+1 = -1 by norm_num] at t
    change Tendsto (fun b => ∫ x in (n:ℝ)+1..b, x^(-2:ℝ)) atTop _; simpa [one_div,Real.rpow_neg (by positivity : 0 ≤ (n:ℝ)+1)] using t

-- 386:31-33 BinaryRatioBounds
theorem hint_9_2_12_d (n : ℕ) : (4 ≤ n → ratio binary n ≤ 5/8) ∧
    (10 ≤ n → ratio binary n ≤ 11/20) := by
  constructor <;> intro h <;> have hn := Nat.cast_le (α := ℝ).mpr h <;> norm_num only [Nat.cast_ofNat] at hn <;> unfold ratio binary <;> push_cast <;>
    rw [abs_of_nonneg (by positivity),pow_succ] <;> field_simp <;> linarith
-- 274:61-63 BinaryWeightErrors
theorem exercise_9_2_12_d : |2-ps binary 4| ≤ 5/12 ∧
    |2-ps binary 10| ≤ (10/2^10)*(11/9) ∧ (10/2^10:ℝ)*(11/9) < 0.012 ∧ |2-ps binary 10| < 0.012 ∧
    |2-ps binary 14| < 0.00099 := by
  have e (n : ℕ) : 2-ps binary n = ((n:ℝ)+2)/2^n := by
    induction n with
    | zero => norm_num [ps,definition_3_7_1]
    | succ n ih => rw [(p101_l26 _).2,← sub_sub,ih,binary,pow_succ]; push_cast; ring
  norm_num [e]

-- 386:35-43 CubicRootTail
theorem hint_9_2_13_b {s : ℝ} (t : sumsTo cubicRoot s) (n : ℕ) (hn : 1 ≤ n) :
    |s-ps cubicRoot n| < 2/√(n:ℝ) := by
  let f (x : ℝ) := x^(-(3/2:ℝ))
  have g : Summable (Chapter03.sample f) := summable_nat_rpow.mpr (by norm_num)
  have a : AntitoneOn f (Ici (n:ℝ)) := by
    intro i hi j hj l; exact rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by positivity) hi) l (by norm_num)
  have p : ∀ i ∈ Ioi (n:ℝ), 0 ≤ f i := fun i hi => rpow_nonneg
    (le_trans (by positivity) (le_of_lt hi)) _
  have u := a.tsum_comp_add_le_integral n
    (a.integrableOn_Ioi_of_summable_comp_add ((summable_nat_add_iff n).mpr g) p) p
  have b : HasSum (fun i => cubicRoot (i+n+1)) (s-ps cubicRoot n) := by
    apply (positiveSum (fun i => by unfold cubicRoot; positivity)).mp
    apply (tailLimit t n).congr'; filter_upwards with k
    rw [p103_l11]; simp [total,add_comm,add_left_comm,add_assoc]
  have v : Summable (fun i => f ↑(i+n+1)) := by
    simpa only [Chapter03.sample,add_assoc] using (summable_nat_add_iff (n+1)).mpr g
  rw [← b.tsum_eq,abs_of_nonneg (tsum_nonneg fun i => by unfold cubicRoot; positivity)]
  refine (b.summable.tsum_lt_tsum (fun i => (cubicLt _ (by omega)).le)
    (i := 0) (cubicLt _ (by omega)) v).trans_le (u.trans ?_)
  unfold f
  rw [integral_Ioi_rpow_of_lt (by norm_num) (by positivity),
    show -(3/2:ℝ)+1 = -(1/2:ℝ) by norm_num,rpow_neg (by positivity),← sqrt_eq_rpow]
  exact le_of_eq (by ring)

-- 274:65-65 CubicRootErrors
theorem exercise_9_2_13_b {s} (t : sumsTo cubicRoot s) :
    |s-ps cubicRoot 4| < 1 ∧ |s-ps cubicRoot 10| < 0.633 ∧
      ∀ n > 4000000, |s-ps cubicRoot n| < 0.001 := by
  refine ⟨(hint_9_2_13_b t 4 (by decide)).trans_le ?_,
    (hint_9_2_13_b t 10 (by decide)).trans_le ?_,fun n h =>
      (hint_9_2_13_b t n (by omega)).trans_le ?_⟩
  all_goals rw [div_le_iff₀ (by positivity)]
  · norm_num <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 4),sqrt_nonneg 4]
  · norm_num; nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 10),sqrt_nonneg 10]
  · have e : (4000000:ℝ) < n := by exact_mod_cast h
    nlinarith [sq_sqrt (Nat.cast_nonneg (α := ℝ) n),sqrt_nonneg n]

theorem factError {s} (t : sumsTo factPower s) (n : ℕ) (hn : 1 ≤ n) :
    |s-ps factPower n| ≤ ratio factPower n/(1-ratio factPower n)*factPower n := by
  have r (i : ℕ) (hi : 1 ≤ i) : ratio factPower i = ((1+1/(i:ℝ))^i)⁻¹ := by
    rw [factRatio i hi,inv_pow]
  have p : 0 < ratio factPower n := by rw [r _ hn]; positivity
  have q : ratio factPower n < 1 := by
    rw [r _ hn]; apply inv_lt_one_of_one_lt₀
    exact one_lt_pow₀ (by simp; positivity) (by omega)
  have m (i : ℕ) (hi : n ≤ i) : ratio factPower i ≤ ratio factPower n := by
    rw [r i (by omega),r n hn]
    apply inv_anti₀ (by positivity)
    exact example_3_3_6.1 hn (hn.trans hi) hi
  convert exercise_9_2_10 factNZ p q t hn m using 1
  rw [abs_of_pos (show 0 < factPower n by unfold factPower; positivity)]; ring

-- 386:38-39 FactorialErrorFactors
theorem hint_9_2_13_c {s} (t : sumsTo factPower s) (n : ℕ) :
    (4 ≤ n → |s-ps factPower n| ≤ 0.694*factPower n) ∧
    (10 ≤ n → |s-ps factPower n| ≤ 0.628*factPower n) := by
  have e (k : ℕ) (hk : 1 ≤ k) (h : k ≤ n) :
      |s-ps factPower n| ≤ 1/((1+1/(k:ℝ))^k-1)*factPower n := by
    refine (factError t n (by omega)).trans (mul_le_mul_of_nonneg_right ?_
      (by unfold factPower; positivity))
    rw [factRatio n (by omega),inv_pow]
    have a : 1 < (1+1/(k:ℝ))^k := one_lt_pow₀ (by simp; positivity) (by omega)
    have b : (1+1/(k:ℝ))^k ≤ (1+1/(n:ℝ))^n := example_3_3_6.1 hk (hk.trans h) h
    have l : 0 < (1+1/(n:ℝ))^n-1 := by linarith
    convert one_div_le_one_div_of_le (sub_pos.mpr a) (sub_le_sub_right b 1) using 1
    field_simp <;> ring
  constructor <;> intro h
  · refine (e 4 (by decide) h).trans (mul_le_mul_of_nonneg_right (by norm_num)
      (by unfold factPower; positivity))
  · refine (e 10 (by decide) h).trans (mul_le_mul_of_nonneg_right (by norm_num)
      (by unfold factPower; positivity))

-- 386:39-39 FactorialDecimalObstruction
theorem p386_l39_counterexample {s} (t : sumsTo factPower s) : 0.000023 < |s-ps factPower 10| := by
  have m := (theorem_3_7_5 (x := factPower) (fun i _ => by unfold factPower; positivity)).1
  have l : ps factPower 11 ≤ s := ge_of_tendsto t
    ((eventually_ge_atTop 11).mono fun _ e => m e)
  rw [(p101_l26 _).2] at l
  exact lt_of_lt_of_le (by norm_num [factPower,Nat.factorial] : (0.000023:ℝ) < factPower 11)
    ((by linarith : factPower 11 ≤ s-ps factPower 10).trans (le_abs_self _))

-- 386:39-39 CorrectFactorialDecimal
theorem p386_l39_corrected {s} (t : sumsTo factPower s) : |s-ps factPower 10| < 0.00023 :=
  ((hint_9_2_13_c t 10).2 le_rfl).trans_lt (by norm_num [factPower,Nat.factorial])

-- 274:65-65 FactorialErrors
theorem exercise_9_2_13_c {s} (t : sumsTo factPower s) :
    |s-ps factPower 4| < 0.065 ∧ |s-ps factPower 10| < 0.00023 ∧ |s-ps factPower 9| < 0.001 := by
  refine ⟨?_,p386_l39_corrected t,((hint_9_2_13_c t 9).1 (by decide)).trans_lt
    (by norm_num [factPower,Nat.factorial])⟩
  have l := factError t 5 (by decide)
  have e : ps factPower 5 = ps factPower 4 + factPower 5 := (p101_l26 _).2 4
  rw [e] at l
  have v := abs_le.mp l
  norm_num [ratio,factPower,Nat.factorial] at v
  rw [abs_lt]; constructor <;> linarith

abbrev ShiftedProductSum := @exercise_9_2_1_a
abbrev WeightedShiftDiverges := @exercise_9_2_1_b
abbrev RootOfTwoLimit := @hint_9_2_1_c
abbrev InverseRootOfTwoDivergence := @exercise_9_2_1_c
abbrev BinaryWeightedSum := @exercise_9_2_1_d
abbrev QuadraticRootDiverges := @exercise_9_2_2_a
abbrev CubicRootConvergence := @exercise_9_2_2_b
abbrev FactorialRatioLimit := @hint_9_2_2_c
abbrev FactorialOverPower := @exercise_9_2_2_c
abbrev OscillatingQuotient := @exercise_9_2_2_d
abbrev ShiftedProductErrors := @exercise_9_2_12_a
abbrev ShiftedIntegralMajorant := @hint_9_2_12_a
abbrev BinaryRatioBounds := @hint_9_2_12_d
abbrev BinaryWeightErrors := @exercise_9_2_12_d
abbrev CubicRootTail := @hint_9_2_13_b
abbrev CubicRootErrors := @exercise_9_2_13_b
abbrev FactorialErrorFactors := @hint_9_2_13_c
abbrev FactorialDecimalObstruction := @p386_l39_counterexample
abbrev CorrectFactorialDecimal := @p386_l39_corrected
abbrev FactorialErrors := @exercise_9_2_13_c

end
end Bartle.RealAnalysis.Chapter09
