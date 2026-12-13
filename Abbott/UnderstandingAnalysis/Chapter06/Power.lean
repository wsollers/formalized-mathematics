import Abbott.UnderstandingAnalysis.Chapter06.Abel
import Abbott.UnderstandingAnalysis.Chapter06.Opening
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
variable {u v : ℕ → ℝ}

open FormalMultilinearSeries

noncomputable def value (u : ℕ → ℝ) (x : ℝ) := ∑' n, u n*x^n
noncomputable def nextCoeff (u : ℕ → ℝ) (n : ℕ) := u (n+1)*(n+1:ℝ)
def Inside (u : ℕ → ℝ) (r : ℝ) := ∀ x, |x| < r → Converges u x
theorem innerSum (h : Inside u r) (p : |x| < r) : Summable (fun n => u n*x^n) := by
  obtain ⟨t,ht,q⟩ := exists_between p
  have k := abs_of_pos ((abs_nonneg _).trans_lt ht)
  exact (theorem_6_5_1 (h t (by rwa [k])) (by rwa [k])).of_abs
theorem powerExpansion (h : Converges u r) (hr : 0 < r) :
    HasFPowerSeriesOnBall (value u) (.ofScalars ℝ u) 0 (ENNReal.ofReal r) := by
  obtain ⟨C,hC⟩ := exists_norm_le_of_cauchySeq (f := fun n => u n*r^n) h
  refine ⟨?_,ENNReal.ofReal_pos.mpr hr,?_⟩
  · rw [ENNReal.ofReal,Real.toNNReal_of_nonneg hr.le]
    apply le_radius_of_bound (ofScalars ℝ u) (r := ⟨r,hr.le⟩) C
    intro n
    rw [ofScalars_norm]
    change ‖u n‖ * r^n ≤ C
    simpa [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos hr] using! hC n
  intro y hy
  rw [Metric.mem_eball,edist_dist,Real.dist_eq,sub_zero,ENNReal.ofReal_lt_ofReal_iff hr] at hy
  have s := (theorem_6_5_1 h (show |y| < |r| by rwa [abs_of_pos hr])).of_abs
  simpa [ofScalars_apply_eq,smul_eq_mul,mul_comm,value] using s.hasSum
theorem powerAnalytic (h : Inside u r) : AnalyticOnNhd ℝ (value u) (Ioo (-r) r) := by
  intro y hy
  obtain ⟨t,ht,hr⟩ := exists_between (abs_lt.mpr hy)
  have p := (abs_nonneg _).trans_lt ht
  apply (powerExpansion (h t (by rwa [abs_of_pos p])) p).analyticOnNhd y
  rwa [Metric.mem_eball,edist_dist,Real.dist_eq,sub_zero,ENNReal.ofReal_lt_ofReal_iff p]

theorem exercise_6_5_5_a (h : 0 < x) (p : x < 1) : ∃ M : ℝ, ∀ n : ℕ, n*x^(n-1) ≤ M := by
  obtain ⟨M,m⟩ := exists_norm_le_of_cauchySeq
    (hasSum_coe_mul_geometric_of_norm_lt_one (r := x) (by rwa [Real.norm_eq_abs,abs_of_pos h])).tendsto_sum_nat.cauchySeq
  refine ⟨M/x,fun n => ?_⟩
  have q := m n
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)] at q
  rw [le_div_iff₀ h]
  cases n with
  | zero => simpa using q
  | succ n => simpa [pow_succ,mul_assoc] using q
abbrev BoundedGeometricDerivative := @exercise_6_5_5_a

theorem exercise_6_5_5_b (h : Inside u r) (p : |x| < r) :
    Summable (fun n => nextCoeff u n*x^n) := by
  obtain ⟨t,ht,hr⟩ := exists_between p
  have hp := (abs_nonneg _).trans_lt ht
  obtain ⟨C,m⟩ := exists_norm_le_of_cauchySeq (innerSum h (x := t) (by rwa [abs_of_pos hp])).hasSum.tendsto_sum_nat.cauchySeq
  have s := ((scalarSum Real.one_div_one_sub_sq_hasFPowerSeriesOnBall_zero (x := |x|/t) (by rw [abs_of_nonneg (by positivity)]; exact (div_lt_one hp).mpr ht)).summable)
  apply (s.mul_left (C/t)).of_norm_bounded
  intro n
  have e := m (n+1)
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos hp,pow_succ] at e
  rw [Real.norm_eq_abs,nextCoeff,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)+1),abs_pow,div_pow]
  convert! mul_le_mul_of_nonneg_right e
    (show 0 ≤ ((n:ℝ)+1)*|x|^n/(t^n*t) by positivity) using 1 <;> field_simp
abbrev DerivativeSummable := @exercise_6_5_5_b

theorem theorem_6_5_6 (h : Inside u r) : Inside (nextCoeff u) r ∧
    ∀ K : Set ℝ, IsCompact K → K ⊆ Ioo (-r) r → ∃ G, UniformSeries (powers (nextCoeff u)) G K := by
  have t : Inside (nextCoeff u) r := fun _ p => convergesOfSum (exercise_6_5_5_b h p)
  exact ⟨t,fun _ k s => theorem_6_5_5 k fun _ hy => t _ (abs_lt.mpr (s hy))⟩
abbrev DifferentiatedPowerSeries := @theorem_6_5_6

theorem powerDerivative (h : Inside u r) (p : |x| < r) :
    HasDerivAt (value u) (value (nextCoeff u) x) x := by
  obtain ⟨t,ht,hr⟩ := exists_between p
  have hp := (abs_nonneg _).trans_lt ht
  have g := theorem_6_5_2 (exercise_6_5_5_b h (x := t) (by rwa [abs_of_pos hp])).abs
  rw [abs_of_pos hp] at g
  apply hasDerivAt_of_tendstoUniformlyOn (f := fun n => partialSum (powers u) (n+1))
    (f' := partialSum (powers (nextCoeff u))) (s := Ioo (-t) t) isOpen_Ioo
    (TendstoUniformlyOn.mono g Ioo_subset_Icc_self) _ _ (abs_lt.mp ht)
  · refine Eventually.of_forall fun n y _ => ?_
    induction n with
    | zero =>
      rw [show partialSum (powers u) (0+1) = fun _ => u 0 by ext; simp [partialSum,powers]]
      simpa [partialSum] using hasDerivAt_const y (u 0)
    | succ n ih =>
      have d : HasDerivAt (powers u (n+1)) (powers (nextCoeff u) n y) y := by
        convert! (hasDerivAt_pow (n+1) y).const_mul (u (n+1)) using 1
        simp [powers,nextCoeff,mul_assoc]
      convert! ih.add d using 1
      · ext; simp [partialSum,Finset.sum_range_succ]
      · simp [partialSum,Finset.sum_range_succ]
  intro y hy
  exact (innerSum h ((abs_lt.mpr hy).trans hr)).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem theorem_6_5_7 (h : Inside u r) : (∀ x, |x| < r → HasDerivAt (value u) (value (nextCoeff u) x) x) ∧
    ContDiffOn ℝ ⊤ (value u) (Ioo (-r) r) :=
  ⟨fun _ p => powerDerivative h p,(powerAnalytic h).contDiffOn isOpen_Ioo.uniqueDiffOn⟩
abbrev SmoothPowerSeries := @theorem_6_5_7

theorem exercise_6_5_8_a (hr : 0 < r) (h : Inside u r) (k : Inside v r)
    (e : EqOn (value u) (value v) (Ioo (-r) r)) : u = v := by
  have p : 0 < r/2 := half_pos hr
  have t := (powerExpansion (h _ (by rw [abs_of_pos p]; linarith)) p).hasFPowerSeriesAt
  have s := (powerExpansion (k _ (by rw [abs_of_pos p]; linarith)) p).hasFPowerSeriesAt
  exact ofScalars_series_injective ℝ ℝ (t.eq_formalMultilinearSeries_of_eventually s
    (mem_of_superset (Ioo_mem_nhds (neg_neg_of_pos hr) hr) (fun _ hy => e hy)))
abbrev UniqueCoefficients := @exercise_6_5_8_a

end Abbott.UnderstandingAnalysis.Chapter06
