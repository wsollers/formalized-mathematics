import Abbott.UnderstandingAnalysis.Chapter06.Series
import Abbott.UnderstandingAnalysis.Chapter06.Opening
import Mathlib.Analysis.PSeries

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
open Real
noncomputable def harmonics (x : ℝ) := ∑' n : ℕ, sin (n*x)/(n:ℝ)^3
noncomputable def cosines (x : ℝ) := ∑' n : ℕ, cos (n*x)/(n:ℝ)^2
theorem cosineMajorant (n : ℕ) (x : ℝ) : ‖cos (n*x)/(n:ℝ)^2‖ ≤ 1/(n:ℝ)^2 := by
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
  exact div_le_div_of_nonneg_right (abs_cos_le_one _) (sq_nonneg _)

theorem exercise_6_4_7_a : (∀ x, HasDerivAt harmonics (cosines x) x) ∧ Continuous cosines := by
  have s := theorem_P181L019.summable
  refine ⟨fun y => ?_,continuous_tsum (f := fun n : ℕ => fun x => cos (n*x)/(n:ℝ)^2)
    (by intro; fun_prop) s cosineMajorant⟩
  apply hasDerivAt_tsum (g := fun n : ℕ => fun x => sin (n*x)/(n:ℝ)^3) (y₀ := 0)
    (g' := fun n x => cos (n*x)/(n:ℝ)^2) s _ cosineMajorant (by simp)
  intro n z
  convert! (((hasDerivAt_id' z).const_mul (n:ℝ)).sin.div_const ((n:ℝ)^3)) using 1
  by_cases p : n = 0
  · simp [p]
  field_simp
abbrev SmoothSineSum := @exercise_6_4_7_a

theorem cosinePolynomial (hx : x ∈ Icc (0:ℝ) (2*π)) :
    cosines x = π^2/6-π*x/2+x^2/4 := by
  have hp := pi_pos
  have u : x/(2*π) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hx.1 (by positivity), (div_le_iff₀ (by positivity)).mpr (by simpa using hx.2)⟩
  have s := (hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero u).tsum_eq
  unfold cosines
  have e (n : ℕ) : 2*π*n*(x/(2*π)) = n*x := by field_simp
  simp_rw [e,one_div,inv_mul_eq_div] at s
  rw [s]
  norm_num [Polynomial.bernoulli_def,Finset.sum_range_succ,Nat.choose,bernoulli_two,
    bernoulli_one,bernoulli_zero,← Polynomial.C_mul_X_pow_eq_monomial,Nat.factorial]
  field_simp; ring

theorem exercise_6_4_7_b : ¬ DifferentiableAt ℝ (deriv harmonics) 0 := by
  rw [show deriv harmonics = cosines from funext fun y => (exercise_6_4_7_a.1 y).deriv]
  intro h
  have e : (fun y => cosines (-y)) = cosines := by
    ext y; simp [cosines]
  have t : HasDerivAt (fun y => cosines (-y)) (deriv cosines 0*(-1)) 0 :=
    (show HasDerivAt cosines (deriv cosines 0) (-(0:ℝ)) by simpa using h.hasDerivAt).comp
      (h := fun y => -y) 0 (hasDerivAt_id' (0:ℝ)).neg
  rw [e] at t
  have z := t.unique h.hasDerivAt
  have l := (Chapter05.theorem_P156L012.mp h.hasDerivAt).mono_left (nhdsGT_le_nhdsNE _)
  have v : Tendsto (fun y : ℝ => -π/2+y/4) (𝓝[>] 0) (𝓝 (-π/2)) := by
    simpa using ((show Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).div_const 4).const_add (-π/2)
  have k : deriv cosines 0 = -π/2 := by
    apply tendsto_nhds_unique l
    refine v.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0:ℝ)<2*π)] with y hy
    rw [cosinePolynomial (Ioo_subset_Icc_self hy),cosinePolynomial (left_mem_Icc.mpr (by positivity)),sub_zero]
    have := hy.1; field_simp; ring
  linarith [pi_pos]
abbrev SecondDerivativeFails := @exercise_6_4_7_b

noncomputable def softSine (x : ℝ) := ∑' n : ℕ, sin (x/n)/n
noncomputable def softCos (x : ℝ) := ∑' n : ℕ, cos (x/n)/(n:ℝ)^2

theorem exercise_6_4_8 : (∀ x : ℝ, Summable (fun n : ℕ => sin (x/n)/n)) ∧ Continuous softSine ∧
    (∀ x, HasDerivAt softSine (softCos x) x) ∧ Differentiable ℝ softCos := by
  have s := theorem_P181L019.summable
  have d (y : ℝ) : HasDerivAt softSine (softCos y) y := by
    apply hasDerivAt_tsum (g := fun n : ℕ => fun x => sin (x/n)/n)
      (g' := fun n x => cos (x/n)/(n:ℝ)^2) (y₀ := 0) s _ _ (by simp)
    · intro n z
      convert! (((hasDerivAt_id' z).div_const (n:ℝ)).sin.div_const n) using 1; ring
    intro n z
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (n:ℝ))]
    exact div_le_div_of_nonneg_right (abs_cos_le_one _) (sq_nonneg _)
  refine ⟨fun y => ?_,continuous_iff_continuousAt.mpr fun y => (d y).continuousAt,d,fun y => ?_⟩
  · apply (s.mul_left |y|).of_norm_bounded
    intro n
    rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    apply (div_le_div_of_nonneg_right abs_sin_le_abs (Nat.cast_nonneg n)).trans_eq
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]; ring
  apply HasDerivAt.differentiableAt
  apply hasDerivAt_tsum (g := fun n : ℕ => fun x => cos (x/n)/(n:ℝ)^2)
    (g' := fun n x => -sin (x/n)/(n:ℝ)^3) (y₀ := 0)
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)) _ _ (by simp)
  · intro n z
    convert! (((hasDerivAt_id' z).div_const (n:ℝ)).cos.div_const ((n:ℝ)^2)) using 1; ring
  intro n z
  rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^3)]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)
abbrev TwiceSmoothSine := @exercise_6_4_8

end Abbott.UnderstandingAnalysis.Chapter06
