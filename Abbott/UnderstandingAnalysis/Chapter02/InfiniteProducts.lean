import Abbott.UnderstandingAnalysis.Chapter02.FirstSeries
import Abbott.UnderstandingAnalysis.Chapter02.LimitCounterexamples
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

noncomputable def definition_P073L075 (a : ℕ+ → ℝ) (n : ℕ+) : ℝ :=
  ∏ k ∈ Finset.range (n:ℕ), a k.succPNat
noncomputable abbrev PositivePartialProduct := definition_P073L075

theorem ProductPlusOneLowerBound (a : ℕ+ → ℝ) (ha : ∀ n, 0 ≤ a n) (n : ℕ) :
    1+(∑ k ∈ Finset.range n, a k.succPNat) ≤ ∏ k ∈ Finset.range n, (1+a k.succPNat) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.prod_range_succ]
    have hs : 0 ≤ ∑ k ∈ Finset.range n, a k.succPNat := Finset.sum_nonneg (fun k _ => ha _)
    have hp : 0 ≤ ∏ k ∈ Finset.range n, (1+a k.succPNat) := Finset.prod_nonneg (fun k _ => by linarith [ha k.succPNat])
    have hn := ha n.succPNat
    nlinarith

theorem ProductPlusOneExponentialBound (a : ℕ+ → ℝ) (ha : ∀ n, 0 ≤ a n) (n : ℕ) :
    (∏ k ∈ Finset.range n, (1+a k.succPNat)) ≤ Real.exp (∑ k ∈ Finset.range n, a k.succPNat) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.prod_range_succ,Real.exp_add]
    apply mul_le_mul ih
    · simpa only [add_comm] using Real.add_one_le_exp (a n.succPNat)
    · linarith [ha n.succPNat]
    · positivity

theorem ProductPlusOneMonotone (a : ℕ+ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    Monotone (PositivePartialProduct (fun n => 1+a n)) := by
  apply (definition_2_4_1_i _).2
  intro n
  change (∏ k ∈ Finset.range (n:ℕ), (1+a k.succPNat)) ≤ ∏ k ∈ Finset.range ((n:ℕ)+1), (1+a k.succPNat)
  rw [Finset.prod_range_succ]
  have hp : 0 ≤ ∏ k ∈ Finset.range (n:ℕ), (1+a k.succPNat) := Finset.prod_nonneg (fun k _ => by linarith [ha k.succPNat])
  nlinarith [ha (n:ℕ).succPNat]

theorem exercise_2_4_10_b (a : ℕ+ → ℝ) (ha : ∀ n, 0 ≤ a n) :
    (∃ L, Tendsto (PositivePartialProduct (fun n => 1+a n)) atTop (𝓝 L)) ↔
    ∃ L, OrderedSeriesSum a L := by
  constructor
  · rintro ⟨L,hL⟩
    obtain ⟨M,hM,hbound⟩ := (definition_2_3_1 _).1 (theorem_2_3_2 _ L hL)
    apply theorem_2_4_2 _ (Or.inl (PositivePartialSumMonotone a ha))
    apply (definition_2_3_1 _).2
    refine ⟨M,hM,fun n => ?_⟩
    have hnonneg : 0 ≤ PositivePartialSum a n := Finset.sum_nonneg (fun k _ => ha _)
    rw [abs_of_nonneg hnonneg]
    have hh := ProductPlusOneLowerBound a ha (n:ℕ)
    have hb := hbound n
    have hp := le_abs_self (PositivePartialProduct (fun n => 1+a n) n)
    change 1+PositivePartialSum a n ≤ PositivePartialProduct (fun n => 1+a n) n at hh
    linarith
  · rintro ⟨L,hL⟩
    obtain ⟨M,_,hbound⟩ := (definition_2_3_1 _).1 (theorem_2_3_2 _ L hL)
    apply theorem_2_4_2 _ (Or.inl (ProductPlusOneMonotone a ha))
    apply (definition_2_3_1 _).2
    refine ⟨Real.exp M,Real.exp_pos M,fun n => ?_⟩
    have hp : 0 ≤ PositivePartialProduct (fun n => 1+a n) n := Finset.prod_nonneg (fun k _ => by linarith [ha k.succPNat])
    rw [abs_of_nonneg hp]
    have hh := ProductPlusOneExponentialBound a ha (n:ℕ)
    exact hh.trans (Real.exp_le_exp.mpr ((le_abs_self _).trans (hbound n)))
abbrev NonnegativeInfiniteProductConvergesExactlyWithItsSeries := exercise_2_4_10_b

theorem ReciprocalProductFormula (n : ℕ) : (∏ k ∈ Finset.range n, (1+(1:ℝ)/((k:ℝ)+1)))=(n:ℝ)+1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ,ih]
    push_cast
    field_simp

theorem exercise_2_4_10_a_i :
    (∀ n : ℕ+, PositivePartialProduct (fun k => 1+1/(k:ℝ)) n=(n:ℝ)+1) ∧
    Divergent (PositivePartialProduct (fun k => 1+1/(k:ℝ))) := by
  have he : PositivePartialProduct (fun k => 1+1/(k:ℝ)) = (fun n : ℕ+ => (n:ℝ)+1) := by
    funext n
    simpa only [PositivePartialProduct,definition_P073L075,Nat.succPNat_coe,Nat.cast_succ,Nat.cast_add,Nat.cast_one] using ReciprocalProductFormula (n:ℕ)
  refine ⟨congrFun he,?_⟩
  rintro ⟨L,hL⟩
  rw [he] at hL
  exact PositiveNaturalsDivergent ⟨L-1,by simpa using hL.sub_const 1⟩
abbrev ReciprocalInfiniteProductHasLinearPartialProductsAndDiverges := exercise_2_4_10_a_i

theorem exercise_2_4_10_a_ii :
    PositivePartialProduct (fun k => 1+1/(k:ℝ)^2) 1=2 ∧
    PositivePartialProduct (fun k => 1+1/(k:ℝ)^2) 2=5/2 ∧
    PositivePartialProduct (fun k => 1+1/(k:ℝ)^2) 3=25/9 ∧
    ∃ L, Tendsto (PositivePartialProduct (fun k => 1+1/(k:ℝ)^2)) atTop (𝓝 L) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals try norm_num [PositivePartialProduct,definition_P073L075,Finset.prod_range_succ]
  apply (exercise_2_4_10_b _ (fun n => by positivity)).2
  obtain ⟨L,_,hL⟩ := example_2_4_4
  exact ⟨L,by simpa only [one_div] using hL⟩
abbrev ReciprocalSquareInfiniteProductConverges := exercise_2_4_10_a_ii

theorem theorem_P074L027 (x : ℝ) (hx : 0≤x) : 1+x ≤ (3:ℝ)^x := by
  have hlog : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).2 Real.exp_one_lt_three
  rw [Real.rpow_def_of_pos (by norm_num)]
  have he : Real.exp x ≤ Real.exp (Real.log 3*x) := Real.exp_le_exp.mpr (by nlinarith)
  have hh : 1+x ≤ Real.exp x := by simpa only [add_comm] using Real.add_one_le_exp x
  exact hh.trans he
abbrev ExponentialBoundForNonnegativeProductFactors := theorem_P074L027

end Abbott.UnderstandingAnalysis.Chapter02
