import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §2.10 · Exponential approximations and exercises (PDF 97–100).
The helper arguments count factors or specify degrees. The sequences use index zero
for degree one, except that the geometric sums start at degree zero. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Topology

noncomputable section

def expTerm (x : ℝ) (k : ℕ) : ℝ := x ^ k / (k.factorial : ℝ)

def expPolynomial (x : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), expTerm x k

def binomialApprox (x : ℝ) (n : ℕ) : ℝ := (1 + x / (n : ℝ)) ^ n

def binomialWeight (n k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, (1 - (i : ℝ) / n)

private theorem expTermPos {x : ℝ} (hx : 0 < x) (k : ℕ) : 0 < expTerm x k := by
  exact div_pos (pow_pos hx _) (Nat.cast_pos.mpr (Nat.factorial_pos k))

theorem p097_l35 (x : ℝ) (hx : 0 < x) : StrictMono (expPolynomial x) := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold expPolynomial
  rw [Finset.sum_range_succ _ (n + 1)]
  exact lt_add_of_pos_right _ (expTermPos hx _)

abbrev ExponentialPolynomialsIncrease := p097_l35

private theorem expTermHalf {x : ℝ} (hx : 0 < x) (n : ℕ) (hn : 2 * x < n) :
    expTerm x (n + 1) < expTerm x n * (1 / 2) := by
  have hf : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have he : expTerm x (n + 1) = expTerm x n * (x / ((n : ℝ) + 1)) := by
    unfold expTerm
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    field_simp <;> ring
  rw [he]
  exact mul_lt_mul_of_pos_left
    ((div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr (by linarith)) (expTermPos hx n)

theorem p098_l04 (x : ℝ) (hx : 0 < x) (N : ℕ) (hN : 2 * x < N) (k : ℕ) :
    expTerm x (N + k + 1) < expTerm x N * (1 / 2) ^ (k + 1) := by
  induction k with
  | zero => simpa using expTermHalf hx N hN
  | succ k ih =>
    have hn : 2 * x < ((N + (k + 1) : ℕ) : ℝ) := hN.trans_le (Nat.cast_le.mpr (by omega))
    calc
      _ < expTerm x (N + k + 1) * (1 / 2) := expTermHalf hx _ hn
      _ < (expTerm x N * (1 / 2) ^ (k + 1)) * (1 / 2) :=
        mul_lt_mul_of_pos_right ih (by norm_num)
      _ = _ := by rw [pow_succ (1 / 2 : ℝ) (k + 1), mul_assoc]

abbrev ExponentialTermsGeometricTail := p098_l04

theorem p098_l26 (x : ℝ) (hx : 0 < x) (N : ℕ) (hN : 2 * x < N) (n : ℕ) :
    expPolynomial x n < (∑ i ∈ Finset.range N, expTerm x i) + 2 * expTerm x N := by
  let B := fun m => (∑ i ∈ Finset.range m, expTerm x i) + 2 * expTerm x m
  have hb : ∀ m ≥ N, B m ≤ B N := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      have h := expTermHalf hx m (hN.trans_le (Nat.cast_le.mpr hm))
      refine le_trans ?_ ih
      unfold B
      rw [Finset.sum_range_succ]
      linarith
  let m := max N (n + 1)
  calc
    expPolynomial x n ≤ ∑ i ∈ Finset.range m, expTerm x i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right _ _))
        (fun i _ _ => (expTermPos hx i).le)
    _ < B m := lt_add_of_pos_right _ (mul_pos zero_lt_two (expTermPos hx m))
    _ ≤ _ := hb m (le_max_left _ _)

abbrev ExponentialPolynomialsUniformUpperBound := p098_l26

private theorem weightFormula (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    binomialWeight n k = (k.factorial : ℝ) * n.choose k / (n : ℝ) ^ k := by
  have h : (k.factorial : ℝ) * n.choose k = ∏ i ∈ Finset.range k, ((n : ℝ) - i) := by
    rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i hi => Nat.cast_sub ((Finset.mem_range.mp hi).le.trans hk)
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rw [h, binomialWeight]
  calc
    _ = ∏ i ∈ Finset.range k, (((n : ℝ) - i) / n) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [sub_div, div_self hn']
    _ = _ := by rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]

theorem p098_l54 (x : ℝ) (n : ℕ) (hn : 0 < n) :
    binomialApprox x n =
      ∑ k ∈ Finset.range (n + 1), expTerm x k * binomialWeight n k := by
  rw [binomialApprox, add_comm, add_pow]
  apply Finset.sum_congr rfl
  intro k hk
  have hf : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [one_pow, mul_one, weightFormula n k hn (Nat.le_of_lt_succ (Finset.mem_range.mp hk)),
    expTerm, div_pow]
  field_simp <;> ring

abbrev BinomialApproximationExpansion := p098_l54

private theorem weightFactorPos {n i : ℕ} (hi : i < n) : 0 < 1 - (i : ℝ) / n := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_le i |>.trans_lt hi)
  exact sub_pos.mpr ((div_lt_one hn).mpr (Nat.cast_lt.mpr hi))

private theorem weightPos {n k : ℕ} (hk : k ≤ n) : 0 < binomialWeight n k := by
  exact Finset.prod_pos fun _ hi => weightFactorPos ((Finset.mem_range.mp hi).trans_le hk)

theorem p098_l59 (x : ℝ) (hx : 0 < x) (n : ℕ) (hn : 0 < n) :
    binomialApprox x n ≤ expPolynomial x n := by
  rw [p098_l54 x n hn, expPolynomial]
  apply Finset.sum_le_sum
  intro k hk
  have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  apply mul_le_of_le_one_right (expTermPos hx k).le
  exact Finset.prod_le_one
    (fun _ hi => (weightFactorPos ((Finset.mem_range.mp hi).trans_le hk')).le)
    (fun _ _ => sub_le_self _ (by positivity))

abbrev BinomialApproximationBelowPolynomial := p098_l59

theorem p098_l60 (x : ℝ) (hx : 0 < x) :
    StrictMono (fun n : ℕ => binomialApprox x (n + 1)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  let m := n + 1
  have hm : 0 < m := Nat.succ_pos _
  change binomialApprox x m < binomialApprox x (m + 1)
  rw [p098_l54 x m hm, p098_l54 x (m + 1) (Nat.succ_pos _),
    Finset.sum_range_succ _ (m + 1)]
  refine lt_of_le_of_lt (Finset.sum_le_sum ?_)
    (lt_add_of_pos_right _ (mul_pos (expTermPos hx _) (weightPos le_rfl)))
  intro k hk
  have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  refine mul_le_mul_of_nonneg_left ?_ (expTermPos hx k).le
  apply Finset.prod_le_prod
  · exact fun _ hi => (weightFactorPos ((Finset.mem_range.mp hi).trans_le hk')).le
  · intro i _
    exact sub_le_sub_left (div_le_div_of_nonneg_left (Nat.cast_nonneg i)
      (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr (Nat.le_succ m))) _

abbrev BinomialApproximationsIncrease := p098_l60

-- At m = 4 the printed numerator has a plus instead of a product.
theorem p099_l06_counterexample :
    ∃ x : ℝ, ∃ m n : ℕ, 0 < x ∧ m = 4 ∧ m < n ∧
      ¬ (1 + x + (1 - 1 / (n : ℝ)) * x ^ 2 / 2 +
        (1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) * x ^ 3 / 6 +
        ((1 - 1 / (n : ℝ)) * (1 - 2 / (n : ℝ)) + (1 - 3 / (n : ℝ))) * x ^ 4 / 24 <
          binomialApprox x n) := by
  exact ⟨1, 4, 5, by norm_num [binomialApprox]⟩

abbrev AdditiveBinomialNumeratorFails := p099_l06_counterexample

theorem p099_l06_corrected (x : ℝ) (hx : 0 < x) (m n : ℕ) (hm : m < n) :
    (∑ k ∈ Finset.range (m + 1), expTerm x k * binomialWeight n k) <
      binomialApprox x n := by
  rw [p098_l54 x n (Nat.zero_le m |>.trans_lt hm), Finset.sum_range_succ _ n]
  refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hm) ?_)
    (lt_add_of_pos_right _ (mul_pos (expTermPos hx _) (weightPos le_rfl)))
  intro k hk _
  exact (mul_pos (expTermPos hx _) (weightPos (Finset.mem_range.mp hk).le)).le

abbrev FixedBinomialTruncationLowerBound := p099_l06_corrected

theorem p099_l14 (x : ℝ) (m : ℕ) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (m + 1),
      expTerm x k * binomialWeight (n + 1) k) atTop (𝓝 (expPolynomial x m)) := by
  unfold expPolynomial
  apply tendsto_finsetSum
  intro k _
  have h : Tendsto (fun n : ℕ => binomialWeight (n + 1) k) atTop (𝓝 1) := by
    have h' : Tendsto (fun n : ℕ => binomialWeight (n + 1) k) atTop
        (𝓝 (∏ _i ∈ Finset.range k, (1 : ℝ))) := by
      unfold binomialWeight
      apply tendsto_finsetProd
      intro i _
      have hi := (tendsto_const_div_atTop_nhds_zero_nat (i : ℝ)).comp (tendsto_add_atTop_nat 1)
      simpa only [sub_zero, Function.comp_def] using (tendsto_const_nhds (x := (1 : ℝ))).sub hi
    simpa only [Finset.prod_const_one] using h'
  simpa only [mul_one] using h.const_mul (expTerm x k)

abbrev FixedBinomialTruncationLimit := p099_l14

theorem p099_l15 (x : ℝ) (hx : 0 < x) (m : ℕ) (T : ℝ)
    (hT : Tendsto (fun n : ℕ => binomialApprox x (n + 1)) atTop (𝓝 T)) :
    expPolynomial x m ≤ T := by
  apply le_of_tendsto_of_tendsto (p099_l14 x m) hT
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (p099_l06_corrected x hx m (n + 1) (by omega)).le

abbrev BinomialLimitDominatesEveryPolynomial := p099_l15

theorem p098_l62 (x : ℝ) (hx : 0 < x) (S T : ℝ)
    (hS : Tendsto (fun n : ℕ => expPolynomial x (n + 1)) atTop (𝓝 S))
    (hT : Tendsto (fun n : ℕ => binomialApprox x (n + 1)) atTop (𝓝 T)) :
    T ≤ S ∧ S ≤ T := by
  exact ⟨le_of_tendsto_of_tendsto' hT hS (fun n => p098_l59 x hx _ (Nat.succ_pos n)),
    le_of_tendsto' hS fun n => p099_l15 x hx _ T hT⟩

abbrev TwoExponentialLimitComparisons := p098_l62

theorem example_2_36 (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => expPolynomial x (n + 1)) atTop (𝓝 (Real.exp x)) ∧
    Tendsto (fun n : ℕ => binomialApprox x (n + 1)) atTop (𝓝 (Real.exp x)) := by
  have hT : Tendsto (fun n : ℕ => binomialApprox x (n + 1)) atTop (𝓝 (Real.exp x)) :=
    (Real.tendsto_one_add_div_pow_exp x).comp (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * x)
  have hS := tendsto_atTop_ciSup (p097_l35 x hx).monotone
    ⟨_, Set.forall_mem_range.mpr fun n => (p098_l26 x hx N hN n).le⟩
  have h := (tendsto_add_atTop_iff_nat 1).mpr hS
  have he := p098_l62 x hx _ _ h hT
  exact ⟨le_antisymm he.2 he.1 ▸ h, hT⟩

abbrev CommonExponentialLimit := example_2_36

theorem exercise_2_10_1 :
    Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), (2 : ℝ) ^ i) atTop atTop := by
  refine tendsto_atTop_mono ?_ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  intro n
  exact Finset.single_le_sum (f := fun i => (2 : ℝ) ^ i) (fun i _ => by positivity)
    (Finset.self_mem_range_succ n)

abbrev DoublingPartialSumsGrowWithoutBound := exercise_2_10_1

theorem note_2_10_1 :
    ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), (2 : ℝ) ^ i) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  exact not_bddAbove_of_tendsto_atTop exercise_2_10_1 hL.bddAbove_range

abbrev NoOrdinarySumForPowersOfTwo := note_2_10_1

theorem exercise_2_10_2 (α β : ℝ) (ha : 0 < α) (hb : 0 < β) :
    let s := fun n : ℕ => α ^ (β * ((n + 1 : ℕ) : ℝ)) / β ^ (α * ((n + 1 : ℕ) : ℝ))
    (α ^ β < β ^ α → Tendsto s atTop (𝓝 0)) ∧
    (α ^ β = β ^ α → (∀ n, s n = 1) ∧ Tendsto s atTop (𝓝 1)) ∧
    (β ^ α < α ^ β → Tendsto s atTop atTop) := by
  let r := α ^ β / β ^ α
  have hp := Real.rpow_pos_of_pos hb α
  have hr : 0 < r := div_pos (Real.rpow_pos_of_pos ha β) hp
  have he (n : ℕ) :
      α ^ (β * ((n + 1 : ℕ) : ℝ)) / β ^ (α * ((n + 1 : ℕ) : ℝ)) = r ^ (n + 1) := by
    rw [Real.rpow_mul_natCast ha.le, Real.rpow_mul_natCast hb.le, ← div_pow]
  dsimp only
  simp only [he]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le ((div_lt_one hp).mpr h)).comp
      (tendsto_add_atTop_nat 1)
  · have hr₁ : r = 1 := div_eq_one_iff_eq hp.ne' |>.mpr h
    rw [hr₁]
    exact ⟨fun _ => one_pow _, by simp [tendsto_const_nhds]⟩
  · exact (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hp).mpr h)).comp
      (tendsto_add_atTop_nat 1)

abbrev MixedRealPowersTrichotomy := exercise_2_10_2

theorem exercise_2_10_3 :
    Tendsto (fun n : ℕ => (1 + 1 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1)) atTop (𝓝 (Real.exp 1)) ∧
    2 < Real.exp 1 ∧ Real.exp 1 < 3 := by
  exact ⟨(Real.tendsto_one_add_div_pow_exp 1).comp (tendsto_add_atTop_nat 1),
    Real.exp_one_gt_two, Real.exp_one_lt_three⟩

abbrev EulerLimitBetweenTwoAndThree := exercise_2_10_3

theorem exercise_2_10_4 :
    Tendsto (fun n : ℕ => (1 + 1 / (2 * ((n + 1 : ℕ) : ℝ))) ^ (n + 1))
      atTop (𝓝 (Real.sqrt (Real.exp 1))) := by
  simpa only [Function.comp_def, div_div, Real.exp_half] using
    (Real.tendsto_one_add_div_pow_exp (1 / 2)).comp (tendsto_add_atTop_nat 1)

abbrev HalfEulerIncrementLimit := exercise_2_10_4

theorem p100_l21 (n : ℕ) (hn : 0 < n) :
    1 + 2 / (n : ℝ) = (1 + 1 / ((n : ℝ) + 1)) * (1 + 1 / (n : ℝ)) := by
  field_simp <;> ring

abbrev DoubleEulerIncrementFactorization := p100_l21

theorem exercise_2_10_5 :
    Tendsto (fun n : ℕ => (1 + 2 / ((n + 1 : ℕ) : ℝ)) ^ (n + 1))
      atTop (𝓝 (Real.exp 1 ^ 2)) := by
  let b := fun n : ℕ => 1 + 1 / ((n + 1 : ℕ) : ℝ)
  have h : Tendsto (fun n : ℕ => b n ^ (n + 1)) atTop (𝓝 (Real.exp 1)) := exercise_2_10_3.1
  have h' : Tendsto (fun n : ℕ => b (n + 1)) atTop (𝓝 1) := by
    have h₀ := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat 1))
    simpa only [b, Function.comp_def, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h₀
  have shifted : Tendsto (fun n : ℕ => b (n + 1) ^ (n + 1)) atTop (𝓝 (Real.exp 1)) := by
    have ht := ((tendsto_add_atTop_iff_nat 1).mpr h).div h' one_ne_zero
    rw [div_one] at ht
    refine ht.congr (fun n => ?_)
    change b (n + 1) ^ (n + 1 + 1) / b (n + 1) = b (n + 1) ^ (n + 1)
    rw [pow_succ, mul_div_cancel_right₀ _ (show b (n + 1) ≠ 0 by unfold b; positivity)]
  rw [sq]
  refine (shifted.mul h).congr (fun n => ?_)
  rw [p100_l21 (n + 1) (Nat.succ_pos n), mul_pow]
  unfold b
  rw [Nat.cast_add (n + 1) 1, Nat.cast_one]

abbrev DoubleEulerIncrementLimit := exercise_2_10_5

end

end Bruckner.ElementaryRealAnalysis.Chapter02
