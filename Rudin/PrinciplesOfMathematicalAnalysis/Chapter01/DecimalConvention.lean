import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.Decimals
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecificLimits.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter01
open Filter Topology Set
noncomputable section

local notation "S" => ArbitraryDecimalPartialSum

theorem helper_decimal_step (a : ℕ) (d : ℕ → Fin 10) (k : ℕ) :
    S a d (k+1) = S a d k + (d k : ℝ)/10^(k+1) := by
  simp [ArbitraryDecimalPartialSum,definition_P020L039,Finset.sum_range_succ,add_assoc]
noncomputable abbrev DecimalSumStep := @helper_decimal_step

theorem helper_decimal_value (a : ℕ) (d : ℕ → Fin 10) :
    ∃! x : ℝ, IsLUB (range (S a d)) x ∧ Tendsto (S a d) atTop (𝓝 x) := by
  have m : Monotone (S a d) := monotone_nat_of_le_succ fun k => by
    rw [helper_decimal_step]
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨x,h⟩ := helper_decimalValueExists a d
  exact ⟨x,⟨h,tendsto_atTop_isLUB m h⟩,fun _ q => q.1.unique h⟩
noncomputable abbrev DecimalValueAndConvergence := @helper_decimal_value

theorem helper_decimal_greedy (a : ℕ) (d : ℕ → Fin 10) {x : ℝ} (h : IsLUB (range (S a d)) x) :
    (∀ k, DecimalTruncation x k = S a d k) ↔
      ∀ k, ∃ j ≥ k, (d j : ℕ) < 9 := by
  let U := fun k : ℕ => S a d k + 1/(10:ℝ)^k
  have gap (k : ℕ) : U k - U (k+1) = (9-(d k:ℝ))/10^(k+1) := by
    unfold U
    rw [helper_decimal_step,pow_succ]
    field_simp
    ring
  have dec : Antitone U := antitone_nat_of_succ_le fun k => by
    apply sub_nonneg.mp
    rw [gap]
    have a9 : (d k:ℝ) ≤ 9 := by exact_mod_cast (show (d k:ℕ) ≤ 9 by omega)
    exact div_nonneg (sub_nonneg.mpr a9) (by positivity)
  have low (k : ℕ) : S a d k ≤ x := h.1 (mem_range_self k)
  constructor
  · intro q k
    by_contra! e
    have const (j : ℕ) (hj : k ≤ j) : U j = U k := by
      induction j, hj using Nat.le_induction with
      | base => rfl
      | succ j hj ih =>
        have ed : (d j:ℝ) = 9 := by exact_mod_cast (show (d j:ℕ) = 9 by have := e j hj; omega)
        have p := gap j
        rw [ed,sub_self,zero_div] at p
        exact (sub_eq_zero.mp p).symm.trans ih
    have l : x < U k := by unfold U; rw [← q]; exact (helper_decimalBounds x k).2
    obtain ⟨j,hj⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr l) (show (1/10:ℝ)<1 by norm_num)
    rw [one_div_pow] at hj
    have u := const (k+j) (by omega)
    have t : 1/(10:ℝ)^(k+j) ≤ 1/10^j := by
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    change S a d (k+j) + 1/(10:ℝ)^(k+j) = U k at u
    linarith [low (k+j)]
  · intro q k
    obtain ⟨j,hj,e⟩ := q k
    have m : Monotone (S a d) := monotone_nat_of_le_succ fun i => by
      rw [helper_decimal_step]; exact le_add_of_nonneg_right (by positivity)
    have bound : x ≤ U (j+1) := by
      apply h.2
      rintro _ ⟨i,rfl⟩
      let r := max i (j+1)
      exact (m (le_max_left i (j+1))).trans ((show S a d r ≤ U r from
        le_add_of_nonneg_right (by positivity)).trans (dec (le_max_right i (j+1))))
    have lt : U (j+1) < U j := by
      apply sub_pos.mp
      rw [gap]
      exact div_pos (sub_pos.mpr (by exact_mod_cast e)) (by positivity)
    have upper : x < S a d k + 1/10^k := (bound.trans_lt lt).trans_le (dec hj)
    have grid (i : ℕ) : ∃ z : ℤ, S a d i * 10^i = (z:ℝ) := by
      induction i with
      | zero => exact ⟨a,by simp [ArbitraryDecimalPartialSum,definition_P020L039]⟩
      | succ i ih =>
        obtain ⟨z,hz⟩ := ih
        refine ⟨z*10+(d i:ℕ),?_⟩
        rw [helper_decimal_step,add_mul,div_mul_cancel₀ _ (by positivity),pow_succ,← mul_assoc,hz]
        push_cast
        rfl
    obtain ⟨z,hz⟩ := grid k
    have hp : (0:ℝ) < 10^k := by positivity
    have eq : ⌊(10:ℝ)^k*x⌋ = z := by
      rw [Int.floor_eq_iff,← hz,mul_comm _ x]
      refine ⟨mul_le_mul_of_nonneg_right (low k) hp.le,?_⟩
      simpa [add_mul,hp.ne'] using (mul_lt_mul_of_pos_right upper hp)
    change (⌊(10:ℝ)^k*x⌋:ℝ)/10^k = _
    rw [eq,div_eq_iff hp.ne',hz]
noncomputable abbrev GreedyExactlyWithoutTrailingNines := @helper_decimal_greedy

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter01
