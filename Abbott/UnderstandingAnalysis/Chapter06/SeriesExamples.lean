import Abbott.UnderstandingAnalysis.Chapter06.Series
import Abbott.UnderstandingAnalysis.Chapter05.Hardy
import Abbott.UnderstandingAnalysis.Chapter04.Jumps
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
open Chapter04 Chapter05 Real
theorem pSum {k : ℕ} (h : 1 < k) : Summable (fun n : ℕ => 1/(n:ℝ)^k) :=
  Real.summable_one_div_nat_pow.mpr h

theorem exercise_6_4_3_a : Continuous (weierstrass (1/2) 2) := theorem_P174L027 (by norm_num) (by norm_num) _
abbrev CosineContinuity := @exercise_6_4_3_a

theorem exercise_6_4_3_b : (∀ x, ¬ DifferentiableAt ℝ (weierstrass (1/2) 2) x) ∧
    ¬ ∃ F, UniformSeries (fun n x => -sin (2^n*x)) F univ := by
  refine ⟨(theorem_P177L031 (by norm_num : (0:ℝ)<1/2) (by norm_num) (by norm_num : (1:ℝ) ≤ 1/2*2)).2,?_⟩
  rintro ⟨L,h⟩
  obtain ⟨N,q⟩ := definition_6_2_3.mp (exercise_6_4_2_a h) 1 zero_lt_one
  have e := q N le_rfl (π/2/2^N) trivial
  rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^N ≠ 0),sin_pi_div_two] at e
  norm_num at e
abbrev CosineObstruction := @exercise_6_4_3_b

noncomputable def evenTerm (n : ℕ) (x : ℝ) := x^(2*n)/(1+x^(2*n))
theorem evenPos (n : ℕ) (x : ℝ) : 0 ≤ x^(2*n) := by rw [pow_mul]; positivity
theorem evenBound (hr : 0 ≤ r) (hr' : r < 1) :
    UniformSeries evenTerm (fun x => ∑' n, evenTerm n x) (Icc (-r) r) := by
  apply corollary_6_4_5 (summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith))
  intro n y hy
  have h := evenPos n y
  unfold evenTerm
  rw [abs_of_nonneg (by positivity)]
  refine (div_le_self h (by linarith)).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by nlinarith [hy.1,hy.2]) _

theorem exercise_6_4_4 : (∀ x, Summable (fun n => evenTerm n x) ↔ |x| < 1) ∧
    ContinuousOn (fun x => ∑' n, evenTerm n x) (Ioo (-1) 1) := by
  constructor
  · intro y
    constructor
    · intro h
      by_contra! p
      obtain ⟨n,hn⟩ := (h.tendsto_atTop_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).exists
      have q := one_le_pow₀ p (n := 2*n)
      rw [← abs_pow,abs_of_nonneg (evenPos _ _)] at q
      rw [evenTerm,div_lt_iff₀ (by linarith)] at hn; linarith
    intro h
    exact (summable_geometric_of_lt_one (sq_nonneg |y|) (by nlinarith [abs_nonneg y])).of_norm_bounded
      (fun n => by
        have p := evenPos n y
        rw [Real.norm_eq_abs,evenTerm,abs_of_nonneg (by positivity),← pow_mul,← abs_pow,abs_of_nonneg p]
        exact div_le_self p (by linarith))
  intro y hy
  obtain ⟨s,hs,h⟩ := exists_between (abs_lt.mpr hy)
  have c : ∀ n, ContinuousOn (evenTerm n) (Icc (-s) s) := fun n =>
    (continuous_id.pow _).continuousOn.div (continuous_const.add (continuous_id.pow _)).continuousOn
      (fun z _ => by dsimp; linarith [evenPos n z])
  have p := abs_lt.mp hs
  exact (((theorem_6_4_2 c (evenBound ((abs_nonneg y).trans hs.le) h)) y
    ⟨p.1.le,p.2.le⟩).continuousAt (Icc_mem_nhds p.1 p.2)).continuousWithinAt
abbrev EvenFractionSeries := @exercise_6_4_4

theorem exercise_6_4_5_a : ContinuousOn (fun x : ℝ => ∑' n : ℕ, x^n/(n:ℝ)^2) (Icc (-1) 1) := by
  apply theorem_6_4_2 (f := fun n x => x^n/(n:ℝ)^2)
    (fun n => ((continuous_id.pow n).div_const _).continuousOn)
  apply corollary_6_4_5 (pSum (by decide : 1 < 2))
  intro n y hy
  rw [abs_div,abs_pow,abs_of_nonneg (sq_nonneg (n:ℝ))]
  exact div_le_div_of_nonneg_right (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hy)) (by positivity)
abbrev DilogarithmContinuity := @exercise_6_4_5_a

theorem exercise_6_4_5_b : (∀ x ∈ Ioo (-1:ℝ) 1, HasSum (fun n : ℕ => x^(n+1)/(n+1:ℝ)) (-log (1-x))) ∧
    ContinuousOn (fun x : ℝ => -log (1-x)) (Ioo (-1) 1) ∧
    (∃ L : ℝ, Tendsto (fun n => ∑ i ∈ Finset.range n, (-1:ℝ)^(i+1)/(i+1:ℝ)) atTop (𝓝 L)) ∧
    ¬ Summable (fun n : ℕ => (1:ℝ)^(n+1)/(n+1:ℝ)) := by
  refine ⟨fun y hy => hasSum_pow_div_log_of_abs_lt_one (abs_lt.mpr hy),?_,?_,?_⟩
  · exact ((continuous_const.sub continuous_id).continuousOn.log (fun y hy => sub_ne_zero.mpr hy.2.ne')).neg
  · have a : Antitone (fun n : ℕ => 1/((n:ℝ)+1)) :=
      fun i j h => one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
    obtain ⟨l,t⟩ := a.tendsto_alternating_series_of_tendsto_zero tendsto_one_div_add_atTop_nhds_zero_nat
    exact ⟨-l,t.neg.congr fun n => by rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intros; rw [pow_succ]; ring⟩
  · simpa using (mt (summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)) 1).mp Real.not_summable_one_div_natCast)
abbrev LogarithmicSeries := @exercise_6_4_5_b

theorem exercise_6_4_10 (u : ℕ → ℚ) : Monotone (series (steps fun n => (u n:ℝ))) ∧
    ∀ y : ℝ, Irrational y → ContinuousAt (series (steps fun n => (u n:ℝ))) y := by
  obtain ⟨_,m,e⟩ := theorem_P155L043 (fun n => (u n:ℝ))
  refine ⟨m,fun y hy => ?_⟩
  by_contra p
  obtain ⟨i,h⟩ := e.subset (show y ∈ discontinuities _ from p)
  exact hy ⟨u i,h⟩
abbrev RationalStepSeries := @exercise_6_4_10

end Abbott.UnderstandingAnalysis.Chapter06
