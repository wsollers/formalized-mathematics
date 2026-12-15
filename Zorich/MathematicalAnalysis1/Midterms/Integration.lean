import Zorich.MathematicalAnalysis1.Chapter06.MotionProblems
import Zorich.MathematicalAnalysis1.Chapter03.Expansions
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.EMetricSpace.BoundedVariation

namespace Zorich.MathematicalAnalysis1.Midterms
noncomputable section
open Set Filter Topology Real Chapter06 intervalIntegral

-- 568:48-49 Changes of clock onto the same parameter interval may reverse direction or pause.
theorem midterm_3_4 {E : Type*} [MetricSpace E] (r : ℝ → E) (φ : ℝ → ℝ)
    (I J : Set ℝ) (m : MonotoneOn φ J ∨ AntitoneOn φ J) (onto : φ '' J = I) :
    eVariationOn (r ∘ φ) J = eVariationOn r I := by
  rw [← onto]
  exact m.elim (eVariationOn.comp_eq_of_monotoneOn r φ) (eVariationOn.comp_eq_of_antitoneOn r φ)
abbrev ClockIndependentVariation := @midterm_3_4

-- 568:50-52 In centimetres, walking adds one before dilation by the ratio of successive lengths.
theorem midterm_3_5_step (d : ℕ → ℝ) (n : ℕ)
    (h : d (n+1) = (d n+1)*((n:ℝ)+2)/(n+1)) :
    d (n+1)/(100000*((n:ℝ)+2)) = d n/(100000*((n:ℝ)+1))+1/(100000*((n:ℝ)+1)) := by
  rw [h]; field_simp <;> ring
abbrev UniformBandDilation := @midterm_3_5_step

-- 568:50-54 Uniform stretching preserves fraction traveled. N is the first whole second allowing arrival.
theorem midterm_3_5 (u : ℕ → ℝ) (init : u 0 = 0)
    (step : ∀ n, u (n+1) = u n + 1/(100000*((n:ℝ)+1))) :
    (∀ n, u n = (harmonic n:ℝ)/100000) ∧
    ∃ N : ℕ, 1 ≤ u N ∧ (∀ n < N, u n < 1) ∧ exp 99999 ≤ N ∧ (N:ℝ) < exp 100000 := by
  have e (n) : u n = (harmonic n:ℝ)/100000 := by
    induction n with
    | zero => simp [init]
    | succ n ih => rw [step,ih,harmonic_succ]; push_cast; field_simp <;> ring
  have ex : ∃ n, 1 ≤ u n := by
    obtain ⟨n,h⟩ := exists_nat_gt (exp 100000)
    have a := lt_trans h (show (n:ℝ) < ↑(n+1) by push_cast; linarith)
    have b := log_lt_log (exp_pos _) a
    rw [log_exp] at b
    exact ⟨n,by rw [e]; linarith [log_add_one_le_harmonic n]⟩
  let N := Nat.find ex
  have p : 1 ≤ u N := Nat.find_spec ex
  have q (n) (hn : n < N) : u n < 1 := lt_of_not_ge (Nat.find_min ex hn)
  have h : 0 < N := Nat.pos_of_ne_zero (by intro z; rw [z,init] at p; norm_num at p)
  refine ⟨e,N,p,q,?_,?_⟩
  · rw [e] at p
    exact (le_log_iff_exp_le (by positivity : 0 < (N:ℝ))).mp
      (by linarith [harmonic_le_one_add_log N])
  · have k := q (N-1) (by omega)
    rw [e] at k
    have r := log_add_one_le_harmonic (N-1)
    rw [Nat.sub_add_cancel h] at r
    exact (log_lt_iff_lt_exp (by positivity : 0 < (N:ℝ))).mp (by linarith)
abbrev StretchingBandArrival := @midterm_3_5

-- 568:55-57 Integrating outward force against actual spatial velocity gives C/r₀−C/r₁; negate for gravity.
abbrev midterm_3_6_work := @p410_l44
abbrev RadialEndpointWork := @midterm_3_6_work

-- 568:57-58 At surface radius R the outward energy budget to infinity is mgR.
abbrev midterm_3_6_escape := @p411_l19
abbrev SurfaceEscapeEnergy := @midterm_3_6_escape

-- 568:57-58 The least nonnegative launch speed is √(2gR).
abbrev midterm_3_6_speed := @exercise_6_4_2
abbrev SurfaceEscapeThreshold := @midterm_3_6_speed

-- 569:31-36 Two and five decimal places by the absolute error thresholds 10⁻ᵏ.
theorem midterm_3_11_a :
    let step := fun x : ℝ => (x+2/x)/2
    let a := step 1.5
    let b := step a
    a = 17/12 ∧ b = 577/408 ∧ a-√2 ∈ Ioo 0.001 0.01 ∧ b-√2 ∈ Ioo 0.000001 0.00001 := by
  have l : 1.4142135 < √2 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have u : √2 < 1.4142136 := (sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  norm_num [mem_Ioo]; constructor <;> constructor <;> linarith
abbrev TwoNewtonRefinements := @midterm_3_11_a

def picard (n : ℕ) (x : ℝ) := ∑ j ∈ Finset.range n, x^(j+1)/(j+1).factorial

-- 569:37-41 Start at zero; successive integral updates give exactly the shifted exponential prefixes.
theorem midterm_3_11_b (x : ℝ) :
    picard 0 x = 0 ∧ (∀ n, picard (n+1) x = x + ∫ t in (0:ℝ)..x, picard n t) ∧
    Tendsto (fun n => picard n x) atTop (𝓝 (exp x-1)) ∧
    exp x-1 = x + ∫ t in (0:ℝ)..x, (exp t-1) := by
  refine ⟨by simp [picard],?_,?_,?_⟩
  · intro n
    unfold picard
    rw [Finset.sum_range_succ',integral_finsetSum]
    · rw [add_comm]
      congr 1
      · simp
      · apply Finset.sum_congr rfl
        intro i _
        rw [integral_div,integral_pow,Nat.factorial_succ (i+1)]
        push_cast; rw [zero_pow (by omega : i+1+1 ≠ 0)]; field_simp <;> ring
    exact fun i _ => (show Continuous (fun t : ℝ => t^(i+1)/((i+1).factorial:ℝ)) by
      fun_prop).intervalIntegrable _ _
  · have h := ((Chapter03.p165_l29 x).tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)).sub_const 1
    apply h.congr
    intro n
    simp [Function.comp_apply,Finset.sum_range_succ',picard]
  rw [integral_sub (continuous_exp.intervalIntegrable _ _) intervalIntegrable_const,
    integral_exp,integral_const]; simp <;> ring
abbrev IntegralPicardSolution := @midterm_3_11_b

end
end Zorich.MathematicalAnalysis1.Midterms
