import Tao.Analysis2.Chapter06.GradientPair

/-! Exercise 6.5.1, PDF 146. Differentiate the quotient away from
zero and check the two axes directly at zero. The first partials
are bounded by linear functions of the coordinates near zero. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Filter Topology

def crossDenominator (z : RowVector 2) := z 0 ^ 2 + z 1 ^ 2
def crossFunction (z : RowVector 2) := z 0 * z 1 ^ 3 / crossDenominator z
def crossFirst (z : RowVector 2) := z 1 ^ 3 * (z 1 ^ 2 - z 0 ^ 2) / crossDenominator z ^ 2
def crossSecond (z : RowVector 2) := z 0 * z 1 ^ 2 * (3*z 0 ^ 2 + z 1 ^ 2) / crossDenominator z ^ 2

variable {z : RowVector 2}

theorem crossDenominatorPositive (hz : z ≠ 0) : 0 < crossDenominator z := by
  by_contra hn
  apply hz
  unfold crossDenominator at hn
  ext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (z 0),sq_nonneg (z 1)]

theorem crossPartialDerivative (z : RowVector 2) (j : Fin 2) :
    HasDerivAt (fun t : ℝ => crossFunction (z+t • basisRow j))
      (![crossFirst z,crossSecond z] j) 0 := by
  by_cases hz : z = 0
  · subst z
    fin_cases j <;> simp [crossFunction,crossDenominator,crossFirst,crossSecond,basisRowValue]
      <;> exact hasDerivAt_const _ _
  have hx := coordinateAlongLine z j 0
  have hy := coordinateAlongLine z j 1
  have he := (hx.mul (hy.pow 3)).div ((hx.pow 2).add (hy.pow 2))
    (by simpa [crossDenominator] using (crossDenominatorPositive hz).ne')
  convert! he using 1
  fin_cases j <;> simp [crossFirst,crossSecond,crossDenominator] <;> ring

theorem scalarPartial {g : RowVector 2 → ℝ} {j : Fin 2} {a : ℝ}
    (h : HasDerivAt (fun t : ℝ => g (z+t • basisRow j)) a 0) :
    HasPartial univ (scalarMap g) z j (oneRow a) := by
  rw [p136_l52 (by simp)]
  intro i
  fin_cases i
  exact h

theorem crossFirstBound (z : RowVector 2) : |crossFirst z| ≤ |z 1| := by
  by_cases hz : z = 0
  · simp [hz,crossFirst]
  have h := crossDenominatorPositive hz
  have hu : |z 1 ^ 2 - z 0 ^ 2| ≤ crossDenominator z := by
    unfold crossDenominator
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (z 0),sq_nonneg (z 1)]
  have hv : z 1 ^ 2 ≤ crossDenominator z := le_add_of_nonneg_left (sq_nonneg _)
  rw [crossFirst,abs_div,abs_mul,abs_pow,abs_of_pos (sq_pos_of_pos h),
    div_le_iff₀ (sq_pos_of_pos h),pow_succ' _ 2,sq_abs,sq (crossDenominator z),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hv hu (abs_nonneg _) h.le) (abs_nonneg _)

theorem crossSecondBound (z : RowVector 2) : |crossSecond z| ≤ 3 * |z 0| := by
  by_cases hz : z = 0
  · simp [hz,crossSecond]
  have h := crossDenominatorPositive hz
  have hu : 3*z 0 ^ 2 + z 1 ^ 2 ≤ 3 * crossDenominator z := by
    unfold crossDenominator
    linarith [sq_nonneg (z 1)]
  have hv : z 1 ^ 2 ≤ crossDenominator z := le_add_of_nonneg_left (sq_nonneg _)
  rw [crossSecond,abs_div,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (z 1)),
    abs_of_nonneg (by positivity : 0 ≤ 3*z 0 ^ 2 + z 1 ^ 2),abs_of_pos (sq_pos_of_pos h),
    div_le_iff₀ (sq_pos_of_pos h)]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hv (abs_nonneg _)) hu
    (by positivity) (by positivity))
  exact le_of_eq (by ring)

theorem crossContinuity : Continuous crossFirst ∧ Continuous crossSecond := by
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      have he : crossFirst 0 = 0 := by simp [crossFirst]
      rw [ContinuousAt,he,tendsto_zero_iff_abs_tendsto_zero]
      have hc : Continuous (fun p : RowVector 2 => |p 1|) := by fun_prop
      have ht : Tendsto (fun p : RowVector 2 => |p 1|) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto 0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => abs_nonneg _) crossFirstBound
    · unfold crossFirst
      exact ContinuousAt.div (by fun_prop) (by unfold crossDenominator; fun_prop)
        (pow_ne_zero 2 (crossDenominatorPositive hz).ne')
  · apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      have he : crossSecond 0 = 0 := by simp [crossSecond]
      rw [ContinuousAt,he,tendsto_zero_iff_abs_tendsto_zero]
      have hc : Continuous (fun p : RowVector 2 => 3 * |p 0|) := by fun_prop
      have ht : Tendsto (fun p : RowVector 2 => 3 * |p 0|) (𝓝 0) (𝓝 0) := by simpa using hc.tendsto 0
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
        (fun _ => abs_nonneg _) crossSecondBound
    · unfold crossSecond
      exact ContinuousAt.div (by fun_prop) (by unfold crossDenominator; fun_prop)
        (pow_ne_zero 2 (crossDenominatorPositive hz).ne')

theorem exercise_6_5_1_first : ContinuouslyDifferentiable univ (scalarMap crossFunction) := by
  refine ⟨fun j z => oneRow (![crossFirst z,crossSecond z] j),
    fun j z _ => scalarPartial (crossPartialDerivative z j),fun j => ?_⟩
  fin_cases j
  · exact (oneRowContinuous.comp crossContinuity.1).continuousOn
  · exact (oneRowContinuous.comp crossContinuity.2).continuousOn

abbrev CrossQuotientContinuouslyDifferentiable := exercise_6_5_1_first

end

end Tao.Analysis2.Chapter06
