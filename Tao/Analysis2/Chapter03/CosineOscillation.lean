import Tao.Analysis2.Chapter03.WeierstrassWaves

/-! The adjacent grid estimate in Exercise 4.7.10(b), used for Example 3.7.4.
Finite differences split into lower frequencies, one distinguished term, and a
tail whose terms cancel exactly by periodicity (PDF 71, 105–106). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Filter Topology

def gridPoint (m : ℕ) (j : ℤ) := (j : ℝ) / 32^m

theorem p106_l28 (x : ℝ) (m : ℕ) :
    ∃ j : ℤ, gridPoint m j ≤ x ∧ x ≤ gridPoint m (j+1) := by
  let scaled := x * (32 : ℝ)^m
  have positive : 0 < (32 : ℝ)^m := by positivity
  refine ⟨⌊scaled⌋, (div_le_iff₀ positive).mpr (Int.floor_le scaled), ?_⟩
  apply (le_div_iff₀ positive).mpr
  rw [Int.cast_add, Int.cast_one]
  exact (Int.lt_floor_add_one scaled).le

abbrev TrapPointBetweenGridNeighbors := p106_l28

theorem gridStep (m : ℕ) (j : ℤ) :
    gridPoint m (j+1) - gridPoint m j = 1/(32:ℝ)^m := by
  simp only [gridPoint,Int.cast_add,Int.cast_one]
  rw [← sub_div,add_sub_cancel_left]

theorem gridPhase (m : ℕ) (j : ℤ) :
    32^m * Real.pi * gridPoint m j = (j : ℝ) * Real.pi := by
  unfold gridPoint
  field_simp

theorem gridJump (m : ℕ) (j : ℤ) :
    |cosineTerm m (gridPoint m (j+1)) - cosineTerm m (gridPoint m j)| = 2 * (1/4 : ℝ)^m := by
  rw [cosineTerm,cosineTerm,gridPhase,gridPhase,Int.cast_add,Int.cast_one,
    add_mul,one_mul,Real.cos_add_pi]
  rw [show (1/4 : ℝ)^m * -Real.cos (j * Real.pi) - (1/4 : ℝ)^m * Real.cos (j * Real.pi) =
    -(2*(1/4 : ℝ)^m) * Real.cos (j * Real.pi) by ring]
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity),Real.abs_cos_int_mul_pi,mul_one]

theorem p106_l19 {m n : ℕ} (h : m < n) (j : ℤ) :
    cosineTerm n (gridPoint m (j+1)) = cosineTerm n (gridPoint m j) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  have he : (32:ℝ)^n * Real.pi * gridPoint m (j+1) =
      (32:ℝ)^n * Real.pi * gridPoint m j + ((16*32^k : ℤ) : ℝ) * (2*Real.pi) := by
    apply sub_eq_iff_eq_add'.mp
    rw [← mul_sub,gridStep,hk,pow_add,pow_succ]
    push_cast
    field_simp
    ring
  rw [cosineTerm,cosineTerm,he,Real.cos_add_int_mul_two_pi]

abbrev HigherCosinesCancel := @p106_l19

theorem gridDifferenceStabilizes (m : ℕ) (j : ℤ) (n : ℕ) (h : m ≤ n) :
    FunctionSum cosineTerm n (gridPoint m (j+1)) - FunctionSum cosineTerm n (gridPoint m j) =
    FunctionSum cosineTerm m (gridPoint m (j+1)) - FunctionSum cosineTerm m (gridPoint m j) := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [functionSumSucc]
    simp only [p106_l19 (show m < n+1 by omega) j,add_sub_add_right_eq_sub]
    exact ih

theorem gridLimitDifference (m : ℕ) (j : ℤ) :
    WeierstrassFunction (gridPoint m (j+1)) - WeierstrassFunction (gridPoint m j) =
    FunctionSum cosineTerm m (gridPoint m (j+1)) - FunctionSum cosineTerm m (gridPoint m j) := by
  have h (t : ℝ) : Tendsto (fun n => FunctionSum cosineTerm n t) atTop (𝓝 (WeierstrassFunction t)) :=
    convergenceBridge.mp (p065_l59 exercise_4_7_10_a.1 t)
  apply tendsto_nhds_unique ((h (gridPoint m (j+1))).sub (h (gridPoint m j)))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (gridDifferenceStabilizes m j n hn).symm

theorem earlierGridBound (k : ℕ) (j : ℤ) :
    |FunctionSum cosineTerm k (gridPoint (k+1) (j+1)) - FunctionSum cosineTerm k (gridPoint (k+1) j)| ≤
      (1/4 : ℝ)^(k+1) := by
  apply (earlyCosines k _ _).trans
  rw [gridStep,abs_of_nonneg (by positivity)]
  have h : ((8 : ℝ)^(k+1) - 8)/7 * Real.pi ≤ 8^(k+1) := by
    have h₁ : (0 : ℝ) ≤ 8^(k+1) := by positivity
    nlinarith [Real.pi_pos,Real.pi_le_four]
  apply (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (1:ℝ)/32^(k+1))).trans
  rw [one_div,← div_eq_mul_inv,← div_pow]
  norm_num

theorem exercise_4_7_10_b (j : ℤ) (m : ℕ) (hm : 0 < m) :
    (1/4 : ℝ)^m ≤ |WeierstrassFunction (gridPoint m (j+1)) - WeierstrassFunction (gridPoint m j)| := by
  rw [gridLimitDifference]
  cases m with
  | zero => omega
  | succ k =>
    let x := gridPoint (k+1) (j+1)
    let y := gridPoint (k+1) j
    let A := FunctionSum cosineTerm k x - FunctionSum cosineTerm k y
    let B := cosineTerm (k+1) x - cosineTerm (k+1) y
    have hA : |A| ≤ (1/4 : ℝ)^(k+1) := earlierGridBound k j
    have hB : |B| = 2*(1/4 : ℝ)^(k+1) := gridJump _ _
    rw [functionSumSucc]
    change _ ≤ |FunctionSum cosineTerm k x + cosineTerm (k+1) x -
      (FunctionSum cosineTerm k y + cosineTerm (k+1) y)|
    rw [add_sub_add_comm]
    change _ ≤ |A+B|
    have h := abs_sub (A+B) A
    rw [add_sub_cancel_left] at h
    linarith

abbrev AdjacentGridOscillation := exercise_4_7_10_b

end

end Tao.Analysis2.Chapter03
