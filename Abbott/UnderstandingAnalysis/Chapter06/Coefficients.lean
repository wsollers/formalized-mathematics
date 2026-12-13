import Abbott.UnderstandingAnalysis.Chapter06.Power
import Abbott.UnderstandingAnalysis.Chapter06.Ratio

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
variable {u v : ℕ → ℝ}

open FormalMultilinearSeries
noncomputable def coeff (F : ℝ → ℝ) (n : ℕ) := iteratedDeriv n F 0/(n.factorial:ℝ)

theorem theorem_6_6_2 (h : HasFPowerSeriesAt F (.ofScalars ℝ u) 0) : u = coeff F :=
  ofScalars_series_injective ℝ ℝ (h.eq_formalMultilinearSeries h.analyticAt.hasFPowerSeriesAt)
abbrev TaylorCoefficients := @theorem_6_6_2

theorem exercise_6_6_3 (hr : 0 < r) (h : Inside u r) (p : EqOn (value u) F (Ioo (-r) r)) :
    u = coeff F := by
  have k := half_pos hr
  apply theorem_6_6_2
  apply (powerExpansion (h _ (by rw [abs_of_pos k]; linarith)) k).hasFPowerSeriesAt.congr
  exact mem_of_superset (Ioo_mem_nhds (neg_neg_of_pos hr) hr) fun y hy => p hy
abbrev SeriesDeterminesCoefficients := @exercise_6_6_3

theorem exercise_6_5_8_b (hr : 0 < r) (h : Inside u r) (d : ∀ x ∈ Ioo (-r) r, HasDerivAt (value u) (value u x) x)
    (p : value u 0 = 1) (n : ℕ) : u n = 1/(n.factorial:ℝ) := by
  have e := exercise_6_5_8_a hr h (theorem_6_5_6 h).1
    (fun y hy => (d y hy).unique (powerDerivative h (abs_lt.mpr hy)))
  induction n with
  | zero =>
    have z := congrFun (exercise_6_6_3 hr h (F := value u) (fun _ _ => rfl)) 0
    simpa [coeff,p] using z
  | succ n ih =>
    have t := congrFun e n
    rw [ih,nextCoeff] at t
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    field_simp at t ⊢; nlinarith
abbrev ExponentialCoefficients := @exercise_6_5_8_b

theorem exercise_6_5_10 (hr : 0 < r) (h : Inside u r) (z : ℕ → ℝ) (p : Tendsto z atTop (𝓝 0))
    (q : ∀ n, z n ≠ 0) (k : ∀ n, value u (z n) = 0) : EqOn (value u) 0 (Ioo (-r) r) := by
  have t : Tendsto z atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr ⟨p,Eventually.of_forall q⟩
  exact (powerAnalytic h).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_Ioo
    ⟨neg_neg_of_pos hr,hr⟩ (fun e => ((t.eventually e).exists.elim fun i hi => hi (k i)))
abbrev AccumulatingAnalyticZeros := @exercise_6_5_10

noncomputable def convolution (u v : ℕ → ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), u i*v (n-i)
theorem multiplySeries (hu : Summable (fun n => u n*x^n)) (hv : Summable (fun n => v n*x^n)) :
    value u x*value v x = value (convolution u v) x := by
  unfold value
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hu.norm hv.norm]
  apply tsum_congr
  intro n
  rw [convolution,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have p := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  calc
    _ = u i*v (n-i)*(x^i*x^(n-i)) := by ring
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le p]

theorem exercise_6_5_9 (hu : Tendsto (fun n => ∑ i ∈ Finset.range n, u i) atTop (𝓝 a))
    (hv : Tendsto (fun n => ∑ i ∈ Finset.range n, v i) atTop (𝓝 b))
    (hw : Tendsto (fun n => ∑ i ∈ Finset.range n, convolution u v i) atTop (𝓝 c)) :
    c = a*b := by
  obtain ⟨p,q⟩ := exercise_6_5_11_a hu
  obtain ⟨s,t⟩ := exercise_6_5_11_a hv
  apply tendsto_nhds_unique (exercise_6_5_11_a hw).2
  refine (q.mul t).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with y hy
  exact multiplySeries (p y ⟨hy.1.le,hy.2⟩) (s y ⟨hy.1.le,hy.2⟩)
abbrev ConditionalCauchyProduct := @exercise_6_5_9

end Abbott.UnderstandingAnalysis.Chapter06
