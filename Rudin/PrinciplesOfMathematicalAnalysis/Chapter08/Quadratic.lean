import Mathlib.NumberTheory.ZetaValues

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real

set_option maxHeartbeats 1600000 in
theorem exercise_8_14 {x : ℝ} (h : |x| ≤ π) :
    HasSum (fun k : ℕ => 4/(k+1)^2 * cos ((k+1)*x)) ((π-|x|)^2-π^2/3) := by
  let t := |x|/(2*π)
  have H : t ∈ Icc (0:ℝ) 1 :=
    ⟨by unfold t; positivity, (div_le_iff₀ two_pi_pos).mpr (by linarith [pi_pos])⟩
  have A := hasSum_one_div_nat_pow_mul_cos (by decide : (1:ℕ) ≠ 0) H
  change HasSum (fun n : ℕ => 1/(n:ℝ)^2 * cos (2*π*n*t))
    ((-1:ℝ)^2 * (2*π)^2 / 2 / (Nat.factorial 2:ℝ) * bernoulliFun 2 t) at A
  have B := ((hasSum_nat_add_iff' 1).mpr A).mul_left 4
  rw [bernoulliFun_two,Finset.sum_range_one] at B
  have E : 4*((-1:ℝ)^2 * (2*π)^2 / 2 / (Nat.factorial 2:ℝ)*(t^2-t+6⁻¹)
      - 1/(↑(0:ℕ):ℝ)^2*cos (2*π*(↑(0:ℕ):ℝ)*t)) = (π-|x|)^2-π^2/3 := by
    unfold t
    norm_num [Nat.factorial]
    field_simp
    <;> ring
  rw [E] at B
  apply B.congr_fun
  intro k
  push_cast
  rw [show 2*π*((k:ℝ)+1)*t = |(k+1)*x| by
    rw [abs_mul,abs_of_pos (by positivity : 0 < (k:ℝ)+1)];unfold t;field_simp,
    cos_abs]
  ring
noncomputable abbrev QuadraticCosines := @exercise_8_14

theorem exercise_8_14_sums :
    HasSum (fun k : ℕ => (1:ℝ)/(k+1)^2) (π^2/6) ∧
    HasSum (fun k : ℕ => (1:ℝ)/(k+1)^4) (π^4/90) := by
  have A := (exercise_8_14 (x := 0) (by simpa using pi_pos.le)).div_const 4
  simp only [abs_zero,sub_zero,mul_zero,cos_zero,mul_one] at A
  rw [show (π^2-π^2/3)/4 = π^2/6 by ring] at A
  constructor
  · exact A.congr_fun (by intro k;ring)
  · simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_four
noncomputable abbrev ReciprocalEvenPowers := @exercise_8_14_sums

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
