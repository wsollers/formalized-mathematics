import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
open Filter Topology Set
noncomputable section
open Real

theorem exercise_8_10 : ¬ Summable (fun p : Nat.Primes => (1 / p : ℝ)) :=
  Nat.Primes.not_summable_one_div
noncomputable abbrev PrimeReciprocals := @exercise_8_10

theorem exercise_8_10_exp {x : ℝ} (h : 0 ≤ x) (H : x ≤ 1/2) :
    (1-x)⁻¹ ≤ exp (2*x) := by
  apply le_trans _ (add_one_le_exp (2*x))
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-x)]
  nlinarith
noncomputable abbrev EulerFactorEstimate := @exercise_8_10_exp

theorem exercise_8_10_product (N : ℕ) :
    (harmonic N:ℝ) ≤ ∏ p ∈ (N+1).primesBelow, (1-(p:ℝ)⁻¹)⁻¹ ∧
    (∏ p ∈ (N+1).primesBelow, (1-(p:ℝ)⁻¹)⁻¹) ≤
      exp (∑ p ∈ (N+1).primesBelow, 2*(p:ℝ)⁻¹) ∧
    ∀ p ∈ (N+1).primesBelow, HasSum (fun n : ℕ => ((p:ℝ)⁻¹)^n) (1-(p:ℝ)⁻¹)⁻¹ := by
  let f : ℕ →* ℝ :=
    { toFun := fun k => (k:ℝ)⁻¹
      map_one' := by simp
      map_mul' := fun a b => by simp [mul_comm] }
  have P (p : ℕ) (hp : p.Prime) : (p:ℝ)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le two_pos (by exact_mod_cast hp.two_le)
  have A : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    linarith [P p hp]
  refine ⟨?_,?_,fun p hp => hasSum_geometric_of_lt_one (by positivity)
    ((P p (Nat.mem_primesBelow.mp hp).2).trans_lt (by norm_num))⟩
  · have T := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := f) A (N+1)).2
    let j : Fin N ↪ (N+1).smoothNumbers :=
      ⟨fun i => ⟨i.val+1,Nat.mem_smoothNumbers'.mpr fun p _ h =>
        lt_of_le_of_lt (Nat.le_of_dvd (by omega) h) (by omega)⟩,
        fun i k e => Fin.ext (Nat.succ.inj (congrArg Subtype.val e))⟩
    have D := T.summable.sum_le_tsum (Finset.univ.map j)
      (fun i _ => by change 0 ≤ (i.val:ℝ)⁻¹; positivity)
    rw [T.tsum_eq,Finset.sum_map] at D
    unfold harmonic
    rw [← Fin.sum_univ_eq_sum_range]
    push_cast
    simpa [j,f] using D
  · rw [exp_sum]
    apply Finset.prod_le_prod
    · intro p hp
      have B := P p (Nat.mem_primesBelow.mp hp).2
      exact inv_nonneg.mpr (by linarith)
    · intro p hp
      exact exercise_8_10_exp (by positivity) (P p (Nat.mem_primesBelow.mp hp).2)
noncomputable abbrev FiniteEulerProductComparison := @exercise_8_10_product

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter08
