import Tao.Analysis2.Chapter03.Powers
import Mathlib.Algebra.Ring.GeomSum

/-! Exercise 3.2.2(b,c). The geometric series begins at exponent one (PDF 59). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Set Filter Topology

abbrev openSegment := Ioo (-1 : ℝ) 1
def openPower (n : ℕ) (x : openSegment) := (x : ℝ)^n

theorem exercise_3_2_2_b :
    PointwiseIn RealDistance openPower (fun _ => 0) ∧
    ¬ ∃ f, UniformLimitIn RealDistance openPower f := by
  have hp : PointwiseIn RealDistance openPower (fun _ => 0) :=
    fun x => convergenceBridge.mpr (tendsto_pow_atTop_nhds_zero_iff.mpr (abs_lt.mpr x.property))
  refine ⟨hp,?_⟩
  rintro ⟨f,h⟩
  rw [remark_3_2_8 example_1_1_4 h hp] at h
  obtain ⟨N,_,ht⟩ := h (1/2) (by norm_num)
  obtain ⟨x,hx,hp'⟩ := largePowerNearOne (N+1)
  have hb := ht (N+1) (by omega) ⟨x,by linarith [hx.1],hx.2⟩
  change |x^(N+1) - 0| < 1/2 at hb
  rw [sub_zero] at hb
  exact hp'.not_ge ((le_abs_self _).trans hb.le)

abbrev OpenSegmentPowerLimits := exercise_3_2_2_b

def geometricPartial (n : ℕ) (x : ℝ) := ∑ i ∈ Finset.range n, x ^ (i + 1)

theorem restoreConstant (x : ℝ) (n : ℕ) :
    geometricPartial n x + 1 = ∑ i ∈ Finset.range (n + 1), x ^ i := by
  rw [Finset.sum_range_succ']
  simp only [geometricPartial, pow_zero]

theorem exercise_3_2_2_c :
    PointwiseIn RealDistance (fun n (x : openSegment) => geometricPartial n x)
      (fun x => (x : ℝ)/(1-x)) ∧
    ¬ ∃ f : openSegment → ℝ,
      UniformLimitIn RealDistance (fun n (x : openSegment) => geometricPartial n x) f := by
  constructor
  · intro x
    have decay : Tendsto (fun n : ℕ => (x : ℝ) ^ n) atTop (𝓝 0) :=
      convergenceBridge.mp (OpenSegmentPowerLimits.1 x)
    have shifted := (tendsto_add_atTop_iff_nat 1).mpr decay
    have denominator : 1 - (x : ℝ) ≠ 0 := sub_ne_zero.mpr x.property.2.ne'
    have finiteSum (n : ℕ) :
        geometricPartial n x = ((x : ℝ) - (x : ℝ) ^ (n + 1)) / (1 - (x : ℝ)) := by
      have identity := geom_sum_mul_neg (x : ℝ) (n + 1)
      rw [← restoreConstant, add_mul, one_mul] at identity
      rw [eq_div_iff denominator]
      linarith
    apply convergenceBridge.mpr
    simp only [finiteSum]
    simpa only [sub_zero] using (shifted.const_sub (x : ℝ)).div_const (1 - (x : ℝ))
  · rintro ⟨f, uniform⟩
    obtain ⟨N, _, close⟩ := uniform (1 / 4) (by norm_num)
    obtain ⟨x, inside, largePower⟩ := largePowerNearOne (N + 2)
    let t : openSegment := ⟨x, by linarith [inside.1], inside.2⟩
    have first : |geometricPartial (N + 1) x - f t| < 1 / 4 := close (N + 1) (by omega) t
    have next : |geometricPartial (N + 2) x - f t| < 1 / 4 := close (N + 2) (by omega) t
    have difference : geometricPartial (N + 2) x = geometricPartial (N + 1) x + x ^ (N + 2) :=
      Finset.sum_range_succ (fun i => x ^ (i + 1)) (N + 1)
    linarith [(abs_lt.mp first).1, (abs_lt.mp next).2]

abbrev GeometricPointwiseOnly := exercise_3_2_2_c

end

end Tao.Analysis2.Chapter03
