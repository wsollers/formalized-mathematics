import Abbott.UnderstandingAnalysis.Chapter06.Series
import Mathlib.Analysis.PSeries

namespace Abbott.UnderstandingAnalysis.Chapter06
open Set Filter Metric
open scoped Topology

variable {f g : ℕ → ℝ → ℝ} {F G : ℝ → ℝ} {a b c x r : ℝ} {A : Set ℝ}
open Chapter05 Real
noncomputable def alternate (n : ℕ) (x : ℝ) := (-1)^n/(x+n)
noncomputable def altD (n : ℕ) (x : ℝ) := -((-1)^n)/(x+n)^2
theorem altExists (p : 0 < x) : ∃ l, Tendsto (fun n => partialSum alternate n x) atTop (𝓝 l) := by
  have m : Antitone (fun n : ℕ => 1/(x+n)) :=
    fun i j h => one_div_le_one_div_of_le (by positivity) (add_le_add_right (by exact_mod_cast h) _)
  have t : Tendsto (fun n : ℕ => 1/(x+n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ x tendsto_natCast_atTop_atTop)
  simpa [partialSum,alternate,div_eq_mul_inv] using m.tendsto_alternating_series_of_tendsto_zero t
theorem altDerivativeSeries (p : 0 < a) :
    UniformSeries altD (fun y => ∑' n, altD n y) (Ioi a) := by
  apply corollary_6_4_5 (u := fun n => 1/(n:ℝ)^2+if n = 0 then 1/a^2 else 0)
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).add
      (summable_of_ne_finset_zero (s := {0}) (by simp; aesop)))
  intro n y hy
  have h : a < y := hy
  rw [altD,abs_div,abs_neg,abs_pow,abs_neg,abs_one,one_pow,abs_of_nonneg (sq_nonneg _)]
  by_cases q : n = 0
  · subst n; norm_num; exact inv_anti₀ (by positivity : 0 < a^2) (by nlinarith)
  rw [if_neg q,add_zero]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])

theorem exercise_6_4_6 : ∃ F, Pointwise (partialSum alternate) F (Ioi 0) ∧ ContinuousOn F (Ioi 0) ∧
    ∀ y > 0, HasDerivAt F (∑' n, altD n y) y := by
  have e : ∀ y, ∃ l, 0 < y → Tendsto (fun n => partialSum alternate n y) atTop (𝓝 l) := by
    intro y; by_cases p : 0 < y
    · obtain ⟨l,t⟩ := altExists p; exact ⟨l,fun _ => t⟩
    exact ⟨0,fun h => (p h).elim⟩
  choose F t using e
  have d (y : ℝ) (p : 0 < y) : HasDerivAt F (∑' n, altD n y) y := by
    have s : OnInterval F (fun z => ∑' n, altD n z) (Ioi (y/2)) := by
      apply theorem_6_3_1 (f := partialSum alternate) (g := partialSum altD)
        (convex_Ioi _) _ (fun z hz => t z ((half_pos p).trans hz)) (altDerivativeSeries (half_pos p))
      intro n z hz
      rw [show partialSum alternate n = ∑ i ∈ Finset.range n, alternate i by ext; simp [partialSum]]
      apply HasDerivWithinAt.sum (A' := fun i => altD i z)
      intro i _
      have q : 0 < z := (half_pos p).trans hz
      apply HasDerivAt.hasDerivWithinAt
      convert! (hasDerivAt_const z ((-1:ℝ)^i)).div ((hasDerivAt_id' z).add_const (i:ℝ))
        (by positivity) using 1
      simp [altD]
    exact (s y (half_lt_self p)).hasDerivAt (Ioi_mem_nhds (half_lt_self p))
  exact ⟨F,t,fun y hy => (d y hy).continuousAt.continuousWithinAt,d⟩
abbrev AlternatingReciprocal := @exercise_6_4_6

noncomputable def kernelTerm (n : ℕ) (x : ℝ) := 1/(x^2+(n+1:ℝ)^2)
noncomputable def kernelSlope (n : ℕ) (x : ℝ) := -(2*x)/(x^2+(n+1:ℝ)^2)^2
theorem shiftedSquares : Summable (fun n : ℕ => 1/(n+1:ℝ)^2) := by
  simpa using (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
theorem kernelBound (n : ℕ) (x : ℝ) : ‖kernelTerm n x‖ ≤ 1/(n+1:ℝ)^2 := by
  rw [kernelTerm,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

theorem exercise_6_4_9_a : Continuous (fun x => ∑' n, kernelTerm n x) :=
  continuous_tsum (f := kernelTerm) (by intro; unfold kernelTerm; fun_prop (disch := intros; positivity))
    shiftedSquares kernelBound
abbrev KernelContinuity := @exercise_6_4_9_a

theorem exercise_6_4_9_b : (∀ x, HasDerivAt (fun y => ∑' n, kernelTerm n y) (∑' n, kernelSlope n x) x) ∧
    Continuous (fun x => ∑' n, kernelSlope n x) := by
  have bound (n : ℕ) (y : ℝ) : ‖kernelSlope n y‖ ≤ 1/(n+1:ℝ)^2 := by
    rw [kernelSlope,Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (sq_nonneg (y^2+(n+1:ℝ)^2)),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have k : |2*y| ≤ y^2+(n+1:ℝ)^2 := abs_le.mpr (by
      constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) n,sq_nonneg (y-1),sq_nonneg (y+1)])
    rw [one_mul,sq (y^2+_)]
    exact mul_le_mul k (by nlinarith) (by positivity) (by positivity)
  refine ⟨fun y => ?_,continuous_tsum (f := kernelSlope)
    (by intro; unfold kernelSlope; fun_prop (disch := intros; positivity)) shiftedSquares bound⟩
  apply hasDerivAt_tsum (g := kernelTerm) (g' := kernelSlope) (y₀ := 0) shiftedSquares _
    bound (shiftedSquares.of_norm_bounded fun n => kernelBound n 0)
  intro n y
  convert! (hasDerivAt_const y (1:ℝ)).div ((hasDerivAt_pow 2 y).add_const ((n+1:ℝ)^2))
    (by positivity) using 1
  norm_num [kernelSlope]
abbrev KernelDerivative := @exercise_6_4_9_b

end Abbott.UnderstandingAnalysis.Chapter06
