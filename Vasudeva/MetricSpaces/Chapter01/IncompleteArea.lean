import Vasudeva.MetricSpaces.Chapter01.Area

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter01
open Set Filter Topology MeasureTheory intervalIntegral

def steep (n : ℕ) := (n : ℝ) + 2
def transition (n : ℕ) : UnitCurve :=
  ⟨fun t => max 0 (min 1 (steep n * ((t : ℝ) - 1/2) + 1)), by fun_prop⟩

def stepError (f : UnitCurve) :=
  area 0 (1/2) (extendCurve f) (fun _ => 0) + area (1/2) 1 (extendCurve f) (fun _ => 1)

lemma rightArea (n : ℕ) : area (1/2) 1 (extendCurve (transition n)) (fun _ => 1) = 0 := by
  unfold area
  have positive : 0 < steep n := by unfold steep; positivity
  have agrees : EqOn (fun t => ‖extendCurve (transition n) t - 1‖) (fun _ => 0)
      (uIcc (1/2 : ℝ) 1) := by
    rw [uIcc_of_le (by norm_num)]
    intro t member
    have inside : t ∈ UnitSegment := ⟨by linarith [member.1], member.2⟩
    have above : 1 ≤ steep n * (t - 1/2) + 1 := by
      linarith [mul_nonneg positive.le (sub_nonneg.mpr member.1)]
    change ‖extendCurve (transition n) t - 1‖ = 0
    rw [extendCurve, projIcc_of_mem zero_le_one inside]
    change ‖max 0 (min 1 (steep n * (t - 1/2) + 1)) - 1‖ = 0
    rw [min_eq_left above, max_eq_right zero_le_one, sub_self, norm_zero]
  rw [integral_congr agrees, intervalIntegral.integral_zero]

theorem p053_l69 (n : ℕ) : stepError (transition n) = 1 / (2 * steep n) := by
  rw [stepError, rightArea, add_zero]
  let k := steep n
  have large : 2 ≤ k := by unfold k steep; linarith [Nat.cast_nonneg (α := ℝ) n]
  have positive : 0 < k := by linarith
  let start := 1/2 - 1/k
  have lower : 0 ≤ start := sub_nonneg.mpr ((div_le_iff₀ positive).mpr (by linarith))
  have upper : start ≤ 1/2 := sub_le_self _ (by positivity)
  let error := fun t => ‖extendCurve (transition n) t - 0‖
  have regular : Continuous error := ((continuousExtension _).sub continuous_const).norm
  have first : EqOn error (fun _ => 0) (uIcc 0 start) := by
    rw [uIcc_of_le lower]
    intro t member
    have inside : t ∈ UnitSegment := ⟨member.1, by linarith [member.2]⟩
    have bound := mul_le_mul_of_nonneg_left member.2 positive.le
    unfold start at bound
    rw [mul_sub, mul_one_div_cancel positive.ne'] at bound
    have small : k * (t-1/2) + 1 ≤ 0 := by linarith
    have clipped := max_eq_left ((min_le_right (1 : ℝ) _).trans small)
    simp only [error, extendCurve, projIcc_of_mem zero_le_one inside, transition,
      ContinuousMap.coe_mk, sub_zero]
    change ‖max 0 (min 1 (k*(t-1/2)+1))‖ = _
    rw [clipped, norm_zero]
  have last : EqOn error (fun t => k*t + (1-k/2)) (uIcc start (1/2)) := by
    rw [uIcc_of_le upper]
    intro t member
    have inside : t ∈ UnitSegment := ⟨lower.trans member.1, by linarith [member.2]⟩
    have bound := mul_le_mul_of_nonneg_left member.1 positive.le
    unfold start at bound
    rw [mul_sub, mul_one_div_cancel positive.ne'] at bound
    have low : 0 ≤ k*(t-1/2)+1 := by linarith
    have high : k*(t-1/2)+1 ≤ 1 := by
      linarith [mul_nonpos_of_nonneg_of_nonpos positive.le (sub_nonpos.mpr member.2)]
    simp only [error, extendCurve, projIcc_of_mem zero_le_one inside, transition,
      ContinuousMap.coe_mk, sub_zero]
    change ‖max 0 (min 1 (k*(t-1/2)+1))‖ = _
    rw [min_eq_right high, max_eq_right low, Real.norm_eq_abs, abs_of_nonneg low]
    ring
  have linear : IntervalIntegrable (fun t => k*t) volume start (1/2) :=
    (continuous_id'.intervalIntegrable _ _).const_mul k
  change (∫ t in (0 : ℝ)..(1/2), error t) = 1 / (2*k)
  rw [← integral_add_adjacent_intervals (regular.intervalIntegrable 0 start)
    (regular.intervalIntegrable _ _), integral_congr first, intervalIntegral.integral_zero, zero_add,
    integral_congr last, intervalIntegral.integral_add linear intervalIntegrable_const,
    intervalIntegral.integral_const_mul k (fun t => t), integral_id, intervalIntegral.integral_const,
    smul_eq_mul]
  unfold start
  field_simp
  ring
abbrev StepTransitionArea := p053_l69

private lemma stepTriangle (f g : UnitCurve) :
    areaDistance zero_le_one f g ≤ stepError f + stepError g ∧
      stepError f ≤ areaDistance zero_le_one f g + stepError g := by
  have split : areaDistance zero_le_one f g =
      area 0 (1/2) (extendCurve f) (extendCurve g) +
      area (1/2) 1 (extendCurve f) (extendCurve g) := by
    have continuous := ((continuousExtension f).sub (continuousExtension g)).norm
    exact (integral_add_adjacent_intervals (continuous.intervalIntegrable _ _)
      (continuous.intervalIntegrable _ _)).symm
  have compare (a b c : ℝ) (order : a ≤ b) :
      area a b (extendCurve f) (extendCurve g) ≤ area a b (extendCurve f) (fun _ => c) +
        area a b (extendCurve g) (fun _ => c) ∧
      area a b (extendCurve f) (fun _ => c) ≤ area a b (extendCurve f) (extendCurve g) +
        area a b (extendCurve g) (fun _ => c) := by
    have symm : area a b (fun _ => c) (extendCurve g) =
        area a b (extendCurve g) (fun _ => c) :=
      integral_congr fun _ _ => norm_sub_rev _ _
    have first := (continuousExtension f).intervalIntegrable a b (μ := volume)
    have second := (continuousExtension g).intervalIntegrable a b (μ := volume)
    have third : IntervalIntegrable (fun _ => c) volume a b := intervalIntegrable_const
    exact ⟨by rw [← symm]; exact areaTriangle order first third second,
      areaTriangle order first second third⟩
  obtain ⟨left, left'⟩ := compare 0 (1/2) 0 (by norm_num)
  obtain ⟨right, right'⟩ := compare (1/2) 1 1 (by norm_num)
  rw [split]; unfold stepError; constructor <;> linarith

theorem p054_l01 (f : UnitCurve) : 0 < stepError f := by
  by_contra! nonpos
  have left : 0 ≤ area 0 (1/2) (extendCurve f) (fun _ => 0) :=
    integral_nonneg_of_forall (by norm_num) fun _ => norm_nonneg _
  have right : 0 ≤ area (1/2) 1 (extendCurve f) (fun _ => 1) :=
    integral_nonneg_of_forall (by norm_num) fun _ => norm_nonneg _
  unfold stepError at nonpos
  have zero := areaZero (show (0:ℝ) < 1/2 by norm_num) (continuousExtension f)
    (continuous_const (y := (0:ℝ))) (by linarith) (right_mem_Icc.mpr (by norm_num))
  have one := areaZero (show (1:ℝ)/2 < 1 by norm_num) (continuousExtension f)
    (continuous_const (y := (1:ℝ))) (by linarith) (left_mem_Icc.mpr (by norm_num))
  exact zero_ne_one (zero.symm.trans one)
abbrev NoContinuousStepRepresentative := p054_l01

theorem example_1_4_4_ii :
    CauchyIn (areaDistance zero_le_one) transition ∧
    DivergentIn (areaDistance zero_le_one) transition ∧
    ¬CompleteFor (areaDistance (E := ℝ) zero_le_one) := by
  have small (ε : ℝ) (positive : 0 < ε) :
      ∃ N, ∀ n ≥ N, stepError (transition n) < ε := by
    obtain ⟨N, tail⟩ := eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds positive))
    refine ⟨N, fun n large => ?_⟩
    rw [p053_l69, steep]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])) (tail n large)
  have cauchy : CauchyIn (areaDistance zero_le_one) transition := by
    intro ε positive
    obtain ⟨N, bound⟩ := small _ (half_pos positive)
    exact ⟨N, fun m hm n hn => (stepTriangle _ _).1.trans_lt
      (by linarith [bound m hm, bound n hn])⟩
  have fails : DivergentIn (areaDistance zero_le_one) transition := by
    rintro ⟨f, tends⟩
    have tolerance := half_pos (p054_l01 f)
    obtain ⟨M, near⟩ := tends _ tolerance
    obtain ⟨N, bound⟩ := small _ tolerance
    have estimate := (stepTriangle f (transition (max M N))).2
    rw [(example_1_2_2_x ℝ zero_lt_one).symm] at estimate
    linarith [near _ (le_max_left M N), bound _ (le_max_right M N)]
  exact ⟨cauchy, fails, fun complete => fails (complete _ cauchy)⟩
abbrev IncompleteContinuousAreaSpace := example_1_4_4_ii

end Vasudeva.MetricSpaces.Chapter01
