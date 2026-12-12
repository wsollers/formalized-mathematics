import Abbott.UnderstandingAnalysis.Chapter02.SeriesAlgebra
import Abbott.UnderstandingAnalysis.Chapter02.InfiniteProducts
import Mathlib.Analysis.Real.Pi.Wallis

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

theorem exercise_2_7_10_a : ∃ L, Tendsto
    (PositivePartialProduct (fun n : ℕ+ => 1+(1/2:ℝ)^n.natPred)) atTop (𝓝 L) := by
  apply (exercise_2_4_10_b _ (fun n => by positivity)).2
  have he : (fun n : ℕ+ => (1/2:ℝ)^n.natPred)=GeometricTerm 1 (1/2) := by
    funext n; simp [GeometricTerm]
  rw [he]
  exact ⟨_,example_2_7_5_i 1 (1/2) (by norm_num)⟩
abbrev ProductOfOnePlusGeometricHalvesConverges := exercise_2_7_10_a

theorem OddEvenRatioNonnegative (n : ℕ+) : 0 ≤ (2*(n:ℝ)-1)/(2*(n:ℝ)) := by
  have hn : (1:ℝ)≤(n:ℝ) := by exact_mod_cast n.pos
  exact div_nonneg (by linarith) (by positivity)

theorem OddEvenProductExponentialBound (n : ℕ+) :
    PositivePartialProduct (fun k : ℕ+ => (2*(k:ℝ)-1)/(2*(k:ℝ))) n ≤
      Real.exp (-(1/2)*PositivePartialSum (fun k : ℕ+ => 1/(k:ℝ)) n) := by
  have hterm (k : ℕ+) : (2*(k:ℝ)-1)/(2*(k:ℝ)) ≤ Real.exp (-(1/2)*(1/(k:ℝ))) := by
    have he : (2*(k:ℝ)-1)/(2*(k:ℝ))=1+(-(1/2)*(1/(k:ℝ))) := by
      have hp : (k:ℝ)≠0 := by positivity
      field_simp
      ring
    rw [he,add_comm]
    exact Real.add_one_le_exp _
  calc
    _ ≤ ∏ k ∈ Finset.range (n:ℕ),Real.exp (-(1/2)*(1/(k.succPNat:ℝ))) :=
      Finset.prod_le_prod (fun k _ => OddEvenRatioNonnegative _) (fun k _ => hterm _)
    _ = Real.exp (∑ k ∈ Finset.range (n:ℕ),-(1/2)*(1/(k.succPNat:ℝ))) := (Real.exp_sum _ _).symm
    _ = _ := by rw [← Finset.mul_sum]; rfl

theorem exercise_2_7_10_b : Tendsto
    (PositivePartialProduct (fun n : ℕ+ => (2*(n:ℝ)-1)/(2*(n:ℝ)))) atTop (𝓝 0) := by
  have hhalf := theorem_P070L182.const_mul_atTop (by norm_num : (0:ℝ)<1/2)
  have hexp : Tendsto (fun n : ℕ+ => Real.exp (-(1/2)*PositivePartialSum (fun k : ℕ+ => 1/(k:ℝ)) n))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hhalf
  apply squeeze_zero
  · intro n
    exact Finset.prod_nonneg (fun k _ => OddEvenRatioNonnegative _)
  · exact OddEvenProductExponentialBound
  · exact hexp
abbrev ProductOfOddOverEvenRatiosConvergesToZero := exercise_2_7_10_b

theorem WallisCorrectionBounds (n : ℕ+) : 0 ≤ 1/(4*(n:ℝ)^2-1) ∧
    1/(4*(n:ℝ)^2-1)≤1/(n:ℝ)^2 := by
  have hn : (1:ℝ)≤(n:ℝ) := by exact_mod_cast n.pos
  have hs : (1:ℝ)≤(n:ℝ)^2 := by nlinarith
  constructor
  · exact le_of_lt (one_div_pos.mpr (by nlinarith))
  · exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem exercise_2_7_10_c : ∃ L, Tendsto
    (PositivePartialProduct (fun n : ℕ+ => (2*(n:ℝ))^2/((2*(n:ℝ)-1)*(2*(n:ℝ)+1)))) atTop (𝓝 L) := by
  have hc : ConvergentSeries (fun n : ℕ+ => 1/(4*(n:ℝ)^2-1)) := by
    apply theorem_2_7_4_i _ (fun n : ℕ+ => 1/(n:ℝ)^2)
      (fun n => (WallisCorrectionBounds n).1) (fun n => (WallisCorrectionBounds n).2)
    obtain ⟨L,_,hL⟩ := example_2_4_4
    exact ⟨L,hL⟩
  have hp := (exercise_2_4_10_b _ (fun n => (WallisCorrectionBounds n).1)).2 hc
  have he : (fun n : ℕ+ => (2*(n:ℝ))^2/((2*(n:ℝ)-1)*(2*(n:ℝ)+1)))=
      fun n : ℕ+ => 1+1/(4*(n:ℝ)^2-1) := by
    funext n
    have hn : (1:ℝ)≤(n:ℝ) := by exact_mod_cast n.pos
    have h1 : 2*(n:ℝ)-1≠0 := by nlinarith
    have h2 : 2*(n:ℝ)+1≠0 := by positivity
    have h3 : 4*(n:ℝ)^2-1≠0 := by nlinarith
    rw [show (2*(n:ℝ)-1)*(2*(n:ℝ)+1)=4*(n:ℝ)^2-1 by ring]
    apply (div_eq_iff h3).2
    rw [add_mul,div_mul_cancel₀ _ h3]
    ring
  rw [he]
  exact hp
abbrev WallisProductConverges := exercise_2_7_10_c

theorem theorem_P090L070 : Tendsto
    (PositivePartialProduct (fun n : ℕ+ => (2*(n:ℝ))^2/((2*(n:ℝ)-1)*(2*(n:ℝ)+1))))
    atTop (𝓝 (Real.pi/2)) := by
  have he : PositivePartialProduct (fun n : ℕ+ => (2*(n:ℝ))^2/((2*(n:ℝ)-1)*(2*(n:ℝ)+1)))=
      fun n : ℕ+ => Real.Wallis.W n := by
    funext n
    unfold PositivePartialProduct Real.Wallis.W
    apply Finset.prod_congr rfl
    intro k _
    simp only [Nat.succPNat_coe,Nat.cast_succ]
    rw [div_mul_div_comm]
    congr 1 <;> ring
  rw [he]
  exact Real.Wallis.tendsto_W_nhds_pi_div_two.comp PositiveValTendsto
abbrev WallisProductHasLimitPiOverTwo := theorem_P090L070

end Abbott.UnderstandingAnalysis.Chapter02
