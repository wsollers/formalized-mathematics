import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-! §2.14.15–19 (PDF 119–120). The exponent in problem 16 is the
one-based term number. Its upper limit is allowed to be infinite. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter Finset
open scoped Topology

theorem exercise_2_14_15 (x : ℕ → ℝ) (h : ∀ n, (2 - x n) * x (n + 1) = 1) :
    Tendsto x atTop (𝓝 1) := by
  let d := 1 - x 0
  have he (n : ℕ) : (d * n + 1) * (1 - x n) = d := by
    induction n with
    | zero => simp [d]
    | succ n ih =>
      rw [Nat.cast_succ]
      calc
        _ = (d * n + 1) * (2 - x n) * (1 - x (n + 1)) := by
          rw [show d * ((n : ℝ) + 1) + 1 = (d * n + 1) * (2 - x n) by linarith]
        _ = d := by rw [mul_assoc, mul_sub, mul_one, h]; linarith
  by_cases hd : d = 0
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    have hn := he n
    rw [hd] at hn
    linarith
  have ht := (tendsto_mul_add_inv_atTop_nhds_zero d 1 hd).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl := (ht.const_mul d).const_sub 1
  rw [mul_zero, sub_zero] at hl
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  have hn : d * n + 1 ≠ 0 := by
    intro hz
    have ht' := he n
    rw [hz, zero_mul] at ht'
    exact hd ht'.symm
  change 1 - d * (d * n + 1)⁻¹ = x n
  have hdiv : 1 - x n = d / (d * n + 1) := by
    rw [eq_div_iff hn, mul_comm]
    exact he n
  rw [← div_eq_mul_inv, ← hdiv]
  ring

abbrev FractionalFixedPointLimit := exercise_2_14_15

private theorem frequent214_ratio (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) :
    ∃ᶠ n in atTop, 1 + 1 / ((n : ℝ) + 1) ≤ (a 0 + a (n + 1)) / a n := by
  by_contra h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (not_frequently.mp h)
  let H := fun n : ℕ => ∑ i ∈ range (n + 1), (1 / ((i : ℝ) + 1))
  let b := fun n : ℕ => a n / ((n : ℝ) + 1) + a 0 * H n
  have hdec (n : ℕ) (hn : N ≤ n) : b (n + 1) ≤ b n := by
    have hp := (div_lt_iff₀ (ha n)).mp (lt_of_not_ge (hN n hn))
    have hh : H (n + 1) = H n + 1 / ((n : ℝ) + 1 + 1) := by
      unfold H
      rw [sum_range_succ, Nat.cast_add, Nat.cast_one]
    unfold b
    rw [hh, Nat.cast_succ, mul_add, add_comm (a 0 * H n), ← add_assoc]
    apply add_le_add_left
    field_simp at hp ⊢
    <;> linarith
  have hb (n : ℕ) (hn : N ≤ n) : b n ≤ b N := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (hdec n hn).trans ih
  have ht : Tendsto H atTop atTop :=
    Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (tendsto_add_atTop_nat 1)
  obtain ⟨n, hn, hlarge⟩ := ((eventually_ge_atTop N).and
    ((ht.const_mul_atTop (ha 0)).eventually (eventually_gt_atTop (b N)))).exists
  exact hlarge.not_ge ((le_add_of_nonneg_left (div_nonneg (ha n).le
    (show 0 ≤ (n : ℝ) + 1 by positivity))).trans (hb n hn))

theorem exercise_2_14_16 (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) :
    (Real.exp 1 : EReal) ≤
      limsup (fun n : ℕ => ((((a 0 + a (n + 1)) / a n) ^ (n + 1) : ℝ) : EReal)) atTop := by
  have ht := EReal.tendsto_coe.mpr ((Real.tendsto_one_add_div_pow_exp 1).comp
    (tendsto_add_atTop_nat 1))
  rw [← ht.liminf_eq]
  refine liminf_le_limsup_of_frequently_le ((frequent214_ratio a ha).mono fun n hn => ?_)
  apply EReal.coe_le_coe_iff.mpr
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  exact pow_le_pow_left₀ (by positivity) hn _

abbrev PutnamExponentialUpperLimit := exercise_2_14_16

theorem exercise_2_14_17 (s : ℕ → ℝ) (L : ℝ)
    (h : Tendsto (fun n => s n + 2 * s (n + 1)) atTop (𝓝 L)) :
    Tendsto s atTop (𝓝 (L / 3)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h (ε / 2) (by positivity))
  let C := |s N - L / 3|
  have hb (k : ℕ) :
      |s (N + k) - L / 3| ≤ ε / 2 + C * (1 / 2) ^ k := by
    induction k with
    | zero =>
      rw [Nat.add_zero, pow_zero, mul_one]
      exact le_add_of_nonneg_left (by positivity)
    | succ k ih =>
      have hh := hN (N + k) (by omega)
      rw [Real.dist_eq, abs_lt] at hh
      rw [pow_succ, abs_le]
      constructor <;> linarith [(abs_le.mp ih).1, (abs_le.mp ih).2, hh.1, hh.2]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)).const_mul C
  rw [mul_zero] at ht
  obtain ⟨K, hK⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)))
  refine eventually_atTop.mpr ⟨N + K, fun n hn => ?_⟩
  have hb' := hb (n - N)
  rw [Nat.add_sub_of_le (by omega : N ≤ n)] at hb'
  rw [Real.dist_eq]
  linarith [hK (n - N) (by omega)]

abbrev ConvergenceFromWeightedNeighborSums := exercise_2_14_17

private theorem pair214_limit (a : ℕ → ℝ) (L r : ℝ) (hr : 0 < r) (hr' : r < 1)
    (h : ∀ n, |a (n + 2) - L| ≤ r * max |a n - L| |a (n + 1) - L|) :
    Tendsto a atTop (𝓝 L) := by
  let C := max |a 0 - L| |a 1 - L|
  have hc : 0 ≤ C := (abs_nonneg _).trans (le_max_left _ _)
  have hb (n : ℕ) : |a n - L| ≤ C * r ^ (n / 2) := by
    induction n using Nat.twoStepInduction with
    | zero => simpa [C] using (le_max_left |a 0 - L| |a 1 - L|)
    | one => simpa [C] using (le_max_right |a 0 - L| |a 1 - L|)
    | more n h₀ h₁ =>
      have he : |a (n + 1) - L| ≤ C * r ^ (n / 2) := h₁.trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr'.le (by omega)) hc)
      calc
        _ ≤ r * max |a n - L| |a (n + 1) - L| := h n
        _ ≤ r * (C * r ^ (n / 2)) := mul_le_mul_of_nonneg_left (max_le h₀ he) hr.le
        _ = _ := by rw [show (n + 2) / 2 = n / 2 + 1 by omega, pow_succ]; ring
  have ht := Nat.tendsto_div_const_atTop (show (2 : ℕ) ≠ 0 by decide)
  have hl := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').comp ht).const_mul C
  rw [mul_zero] at hl
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact hb n)

private theorem sqrt214_diff (x y : ℝ) (hx : 0 ≤ x) :
    |Real.sqrt x - y| * |Real.sqrt x + y| = |x - y ^ 2| := by
  rw [← abs_mul, mul_comm, ← sq_sub_sq, Real.sq_sqrt hx]

theorem exercise_2_14_18 (a : ℕ → ℝ) (h₀ : a 0 = Real.sqrt 7)
    (h₁ : a 1 = Real.sqrt (7 - Real.sqrt 7))
    (h : ∀ n, a (n + 2) = Real.sqrt (7 - Real.sqrt (7 + a n))) :
    Tendsto a atTop (𝓝 2) := by
  have hb (n : ℕ) : 0 ≤ a n ∧ a n ≤ 3 := by
    induction n using Nat.twoStepInduction with
    | zero => rw [h₀]; exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)⟩
    | one =>
      rw [h₁]
      exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_left (by norm_num)).mpr
        (by linarith [Real.sqrt_nonneg 7])⟩
    | more n _ _ =>
      rw [h]
      exact ⟨Real.sqrt_nonneg _, (Real.sqrt_le_left (by norm_num)).mpr
        (by linarith [Real.sqrt_nonneg (7 + a n)])⟩
  apply pair214_limit a 2 (1 / 2) (by norm_num) (by norm_num)
  intro n
  let t := Real.sqrt (7 + a n)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hu : t ≤ 7 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith [(hb n).2])
  have h₁' : |t - 3| ≤ |a n - 2| := by
    calc
      _ ≤ |t - 3| * |t + 3| := le_mul_of_one_le_right (abs_nonneg _)
        (by rw [abs_of_pos (by linarith : 0 < t + 3)]; linarith)
      _ = |a n - 2| := by
        unfold t
        rw [sqrt214_diff (7 + a n) 3 (by linarith [(hb n).1])]
        congr 1
        ring
  have h₂' : 2 * |a (n + 2) - 2| ≤ |t - 3| := by
    rw [h]
    change 2 * |Real.sqrt (7 - t) - 2| ≤ |t - 3|
    calc
      _ ≤ |Real.sqrt (7 - t) - 2| * |Real.sqrt (7 - t) + 2| := by
        rw [mul_comm 2]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (le_abs_self _)
      _ = _ := by
        rw [sqrt214_diff _ _ (sub_nonneg.mpr hu), abs_sub_comm t]
        congr 1
        ring
  linarith [le_max_left |a n - 2| |a (n + 1) - 2|]

abbrev AlternatingNestedRadicalsLimit := exercise_2_14_18

theorem exercise_2_14_19 (a : ℕ → ℝ) (h₀ : 0 < a 0) (h₁ : 0 < a 1)
    (h : ∀ n, a (n + 2) = Real.sqrt (a n) + Real.sqrt (a (n + 1))) :
    Tendsto a atTop (𝓝 4) := by
  let m := min 1 (min (a 0) (a 1))
  have hm : 0 < m := lt_min zero_lt_one (lt_min h₀ h₁)
  have hm' : m ≤ 1 := min_le_left _ _
  have hb (n : ℕ) : m ≤ a n := by
    induction n using Nat.twoStepInduction with
    | zero => exact (min_le_right _ _).trans (min_le_left _ _)
    | one => exact (min_le_right _ _).trans (min_le_right _ _)
    | more n h₀' _ =>
      rw [h]
      exact (Real.le_sqrt_of_sq_le (by nlinarith : m ^ 2 ≤ a n)).trans
        (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hp := Real.sqrt_pos.mpr hm
  have hd : 0 < Real.sqrt m + 2 := by positivity
  have he (n : ℕ) : |Real.sqrt (a n) - 2| * (Real.sqrt m + 2) ≤ |a n - 4| := by
    calc
      _ ≤ |Real.sqrt (a n) - 2| * |Real.sqrt (a n) + 2| :=
        mul_le_mul_of_nonneg_left ((add_le_add_left (Real.sqrt_le_sqrt (hb n)) 2).trans
          (le_abs_self _)) (abs_nonneg _)
      _ = _ := by rw [sqrt214_diff _ _ (hm.le.trans (hb n))]; norm_num
  apply pair214_limit a 4 (2 / (Real.sqrt m + 2)) (by positivity)
    ((div_lt_one hd).mpr (by linarith))
  intro n
  have ht : |a (n + 2) - 4| ≤ |Real.sqrt (a n) - 2| + |Real.sqrt (a (n + 1)) - 2| := by
    rw [h, show Real.sqrt (a n) + Real.sqrt (a (n + 1)) - 4 =
      (Real.sqrt (a n) - 2) + (Real.sqrt (a (n + 1)) - 2) by ring]
    exact abs_add_le _ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  linarith [mul_le_mul_of_nonneg_right ht hd.le, he n, he (n + 1),
    le_max_left |a n - 4| |a (n + 1) - 4|, le_max_right |a n - 4| |a (n + 1) - 4|]

abbrev SumOfSuccessiveRootsLimit := exercise_2_14_19

end Bruckner.ElementaryRealAnalysis.Chapter02
