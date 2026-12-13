import Bruckner.ElementaryRealAnalysis.Chapter03.SpecialSeriesOperations
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionExamples
import Bruckner.ElementaryRealAnalysis.Chapter09.Introduction
import Bruckner.ElementaryRealAnalysis.Chapter10.PowerDerivatives
import Bruckner.ElementaryRealAnalysis.Chapter10.RadiusExercises
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! §§10.4.3–10.5, Examples 10.19–22. The shortened series in powers of
`x²` and the actual coefficient sequences in powers of `x` are distinguished.
All sums here are limits of ordered prefixes. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Filter Set
open Chapter03 (OrderedSum PowerSeriesTerms)
open RadiusExercises (evenSlots evenTerms evenSum)
open scoped Topology ContDiff

variable {a : ℕ → ℝ} {c : ℝ} {f : ℝ → ℝ} {D : Set ℝ}

private theorem entireDerivative (hf : RepresentsOn a 0 f univ) :
    (∀ x, DifferentiableAt ℝ f x) ∧ RepresentsOn (DerivativeCoefficients a) 0 (deriv f) univ := by
  have hr : SeriesRadius a = ⊤ := by
    apply top_unique
    refine ENNReal.le_of_forall_nnreal_lt fun r _ => ?_
    have h := Chapter03.PowerConverges.le_radius (a := a) (x := (r : ℝ) - 0)
      ⟨_, hf r (mem_univ _)⟩
    simpa only [sub_zero, abs_of_nonneg r.coe_nonneg, ENNReal.ofReal_coe_nnreal] using h
  have h := theorem_10_16 (a := a) (c := 0) (f := f)
    (by rw [hr]; exact ENNReal.zero_lt_top) (fun x _ => hf x (mem_univ _))
  rw [hr, Metric.eball_top] at h
  exact ⟨fun x => h.1 x (mem_univ _), h.2⟩

private theorem includeConstantDerivative {F : ℕ → ℝ → ℝ} {x s : ℝ}
    (h₀ : F 0 = fun _ => 1) (hd : ∀ k, HasDerivAt (F (k + 1)) (a k) x)
    (hs : OrderedSum a s) : OrderedSum (fun k => deriv (F k) x) s := by
  have ht (k : ℕ) : deriv (F (1 + k)) x = a k := by
    rw [Nat.add_comm]; exact (hd k).deriv
  rw [Chapter03.p145_l26 _ 1]
  simp only [Finset.sum_range_one, h₀, deriv_const, sub_zero, ht]
  exact hs

private theorem factorialStep (b : ℝ) (k : ℕ) :
    b * ((k + 1 : ℕ) : ℝ) * (1 / ((k + 1).factorial : ℝ)) = b / (k.factorial : ℝ) := by
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [Nat.factorial_succ, Nat.cast_mul, ← mul_div_assoc, mul_one, mul_comm b,
    mul_div_mul_left _ _ hk]

theorem example_10_19 (x : ℝ) :
    OrderedSum (fun k => x ^ k / (k.factorial : ℝ)) (Real.exp x) ∧
    (∀ k : ℕ, HasDerivAt (fun y => y ^ (k + 1) / ((k + 1).factorial : ℝ))
      (x ^ k / (k.factorial : ℝ)) x) ∧
    OrderedSum (fun k => deriv (fun y : ℝ => y ^ k / (k.factorial : ℝ)) x)
      (deriv Real.exp x) ∧
    HasDerivAt Real.exp (Real.exp x) x := by
  let u (k : ℕ) := 1 / (k.factorial : ℝ)
  have hu : RepresentsOn u 0 Real.exp univ := by
    intro y _
    change OrderedSum (fun k => 1 / (k.factorial : ℝ) * (y - 0) ^ k) (Real.exp y)
    simpa only [sub_zero, div_mul_eq_mul_div, one_mul] using (Chapter05.p318_l18 y).tendsto_sum_nat
  have he : DerivativeCoefficients u = u := by
    funext k
    change ((k + 1 : ℕ) : ℝ) * (1 / ((k + 1).factorial : ℝ)) = 1 / (k.factorial : ℝ)
    simpa only [one_mul] using factorialStep 1 k
  obtain ⟨hd, hs⟩ := entireDerivative hu
  rw [he] at hs
  have hv : deriv Real.exp x = Real.exp x :=
    Chapter03.theorem_3_7 (a := fun k => CenteredTerms u 0 k x)
      (hs x (mem_univ _)) (hu x (mem_univ _))
  have ht (k : ℕ) : HasDerivAt (fun y => y ^ (k + 1) / ((k + 1).factorial : ℝ))
      (x ^ k / (k.factorial : ℝ)) x := by
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    apply ((hasDerivAt_pow (k + 1) x).div_const ((k + 1).factorial : ℝ)).congr_deriv
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ hk]
  have hx := (Chapter05.p318_l18 x).tendsto_sum_nat
  refine ⟨hx, ht, ?_, (hd x).hasDerivAt.congr_deriv hv⟩
  rw [hv]
  exact includeConstantDerivative (a := fun k => x ^ k / (k.factorial : ℝ))
    (F := fun k y => y ^ k / (k.factorial : ℝ)) (by simp) ht hx

abbrev ExponentialIsItsOwnTermwiseDerivative := example_10_19

/-- Restrict the representation to a smaller ball. Neither the pointwise
domain nor any uniqueness assertion needs to extend to the full radius. -/
theorem p634_l24 (hD : D ∈ 𝓝 c) (hf : RepresentsOn a c f D) :
    a = (fun k => iteratedDeriv k f c / (k.factorial : ℝ)) ∧
    ∀ b : ℕ → ℝ, RepresentsOn b c f D → b = a := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hD
  have hball : RepresentsOn a c f (Metric.ball c r) := fun x hx => hf x (hsub hx)
  exact ⟨funext (coefficientFromBall hr hball),
    fun b hb => p632_l27 (a := b) (c := c) (f := f) hr (fun y hy => hb y (hsub hy)) hball⟩

abbrev LocalExpansionDeterminesAllCoefficients := @p634_l24

theorem p635_l24 (k : ℕ) :
    iteratedDeriv k Real.exp = Real.exp ∧ iteratedDeriv k Real.exp 0 = 1 := by
  have h : iteratedDeriv k Real.exp = Real.exp := by
    rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp]
  exact ⟨h, by rw [h, Real.exp_zero]⟩

abbrev AllExponentialDerivativesAndTheirValuesAtZero := p635_l24

theorem example_10_20 (hD : D ∈ 𝓝 (0 : ℝ)) (hf : RepresentsOn a 0 Real.exp D) (k : ℕ) :
    a k = iteratedDeriv k Real.exp 0 / (k.factorial : ℝ) ∧
    iteratedDeriv k Real.exp 0 = 1 ∧ a k = 1 / (k.factorial : ℝ) := by
  have h : a k = iteratedDeriv k Real.exp 0 / (k.factorial : ℝ) :=
    congrFun (p634_l24 hD hf).1 k
  exact ⟨h, (p635_l24 k).2, h.trans (by rw [(p635_l24 k).2])⟩

abbrev AnyExponentialExpansionHasReciprocalFactorials := @example_10_20

theorem p635_l19 (hD : D ∈ 𝓝 c) (hf : RepresentsOn a c f D) :
    RepresentsOn (fun k => iteratedDeriv k f c / (k.factorial : ℝ)) c f D := by
  rw [← (p634_l24 hD hf).1]
  exact hf

abbrev ReplaceLocalCoefficientsByNormalizedDerivatives := @p635_l19

theorem p635_l36 (x : ℝ) :
    Summable (fun k : ℕ => |x ^ k / (k.factorial : ℝ)|) ∧
    OrderedSum (fun k => x ^ k / (k.factorial : ℝ)) (Real.exp x) :=
  ⟨(Chapter05.p318_l18 x).summable.abs, (example_10_19 x).1⟩

abbrev ExponentialExpansionConvergesEverywhere := p635_l36

private theorem evenSlotValue (u : ℕ → ℝ) (k : ℕ) : evenSlots u (2 * k) = u k := by
  rw [evenSlots, if_pos (by omega), show 2 * k / 2 = k by omega]

private theorem oddSlotValue (u : ℕ → ℝ) (k : ℕ) : evenSlots u (2 * k + 1) = 0 := by
  rw [evenSlots, if_neg (by omega)]

theorem p635_l38 :
    (∀ x : ℝ, OrderedSum (fun k => x ^ (2 * k) / (k.factorial : ℝ)) (Real.exp (x ^ 2))) ∧
    RepresentsOn (evenSlots (fun k => 1 / (k.factorial : ℝ))) 0
      (fun x => Real.exp (x ^ 2)) univ := by
  have h (x : ℝ) : OrderedSum (fun k => x ^ (2 * k) / (k.factorial : ℝ)) (Real.exp (x ^ 2)) := by
    simpa only [pow_mul] using (p635_l36 (x ^ 2)).2
  refine ⟨h, fun x _ => ?_⟩
  change OrderedSum (PowerSeriesTerms (evenSlots (fun k => 1 / (k.factorial : ℝ))) (x - 0)) _
  rw [sub_zero, evenTerms, evenSum]
  simpa only [div_mul_eq_mul_div, one_mul] using h x

abbrev ExponentialOfSquareBySubstitution := p635_l38

theorem p636_l04 (x : ℝ) :
    OrderedSum (fun k => 2 * x ^ (2 * k + 1) / (k.factorial : ℝ))
      (2 * x * Real.exp (x ^ 2)) := by
  have he (k : ℕ) : 2 * x * (x ^ (2 * k) / (k.factorial : ℝ)) =
      2 * x ^ (2 * k + 1) / (k.factorial : ℝ) := by rw [pow_succ]; ring
  simpa only [he] using Chapter03.theorem_3_9 (p635_l38.1 x) (2 * x)

abbrev TwiceXTimesExponentialOfSquareByMultiplication := p636_l04

private theorem squareEvenDerivative (k : ℕ) :
    DerivativeCoefficients (evenSlots (fun j => 1 / (j.factorial : ℝ))) (2 * k) = 0 := by
  rw [DerivativeCoefficients, p630_l19, oddSlotValue, mul_zero]

private theorem squareOddDerivative (k : ℕ) :
    DerivativeCoefficients (evenSlots (fun j => 1 / (j.factorial : ℝ))) (2 * k + 1) =
      2 / (k.factorial : ℝ) := by
  rw [DerivativeCoefficients, p630_l19, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
    evenSlotValue, Nat.cast_mul, Nat.cast_ofNat]
  exact factorialStep 2 k

/-- This route does not use the multiplied expansion. Theorem 10.16
differentiates the full series; pairing restores the odd-degree indexing. -/
theorem p636_l15 (x : ℝ) :
    HasDerivAt (fun y => Real.exp (y ^ 2)) (2 * x * Real.exp (x ^ 2)) x ∧
    (∀ k : ℕ, HasDerivAt (fun y => y ^ (2 * (k + 1)) / ((k + 1).factorial : ℝ))
      (2 * x ^ (2 * k + 1) / (k.factorial : ℝ)) x) ∧
    OrderedSum (fun k => deriv (fun y : ℝ => y ^ (2 * k) / (k.factorial : ℝ)) x)
      (deriv (fun y => Real.exp (y ^ 2)) x) ∧
    OrderedSum (fun k => 2 * x ^ (2 * k + 1) / (k.factorial : ℝ))
      (2 * x * Real.exp (x ^ 2)) := by
  have hd : HasDerivAt (fun y => Real.exp (y ^ 2)) (2 * x * Real.exp (x ^ 2)) x := by
    apply ((example_10_19 (x ^ 2)).2.2.2.scomp x (hasDerivAt_pow 2 x)).congr_deriv
    norm_num [smul_eq_mul]
  have ht (k : ℕ) : HasDerivAt (fun y => y ^ (2 * (k + 1)) / ((k + 1).factorial : ℝ))
      (2 * x ^ (2 * k + 1) / (k.factorial : ℝ)) x := by
    apply ((hasDerivAt_pow (2 * (k + 1)) x).div_const ((k + 1).factorial : ℝ)).congr_deriv
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.cast_mul, Nat.cast_ofNat,
      ← div_mul_eq_mul_div 2 (k.factorial : ℝ) (x ^ (2 * k + 1)), ← factorialStep 2 k]
    ring
  have hs : OrderedSum (fun k => 2 * x ^ (2 * k + 1) / (k.factorial : ℝ))
      (deriv (fun y => Real.exp (y ^ 2)) x) := by
    have h := Chapter03.exercise_3_4_6
      (a := fun k => CenteredTerms
        (DerivativeCoefficients (evenSlots (fun j => 1 / (j.factorial : ℝ)))) 0 k x)
      ((entireDerivative p635_l38.2).2 x (mem_univ _))
    simpa only [CenteredTerms, definition_10_1, PowerSeriesTerms, Chapter03.p193_l22,
      sub_zero, squareEvenDerivative, squareOddDerivative, zero_mul, add_zero,
      div_mul_eq_mul_div] using h
  refine ⟨hd, ht, includeConstantDerivative
    (a := fun k => 2 * x ^ (2 * k + 1) / (k.factorial : ℝ))
    (F := fun k y => y ^ (2 * k) / (k.factorial : ℝ)) (by simp) ht hs, ?_⟩
  rwa [hd.deriv] at hs

abbrev TwiceXTimesExponentialOfSquareByTermwiseDifferentiation := p636_l15

/-- A direct coefficient calculation, independent of the substituted series:
in the Leibniz rule for `x * g x` at zero only the first derivative of `x` survives. -/
theorem p636_l27 (k : ℕ) :
    iteratedDeriv (2 * k) (fun y => Real.exp (y ^ 2)) 0 / ((2 * k).factorial : ℝ) =
      1 / (k.factorial : ℝ) ∧
    iteratedDeriv (2 * k + 1) (fun y => Real.exp (y ^ 2)) 0 = 0 ∧
    iteratedDeriv (2 * k) (fun y => 2 * y * Real.exp (y ^ 2)) 0 = 0 ∧
    iteratedDeriv (2 * k + 1) (fun y => 2 * y * Real.exp (y ^ 2)) 0 /
      ((2 * k + 1).factorial : ℝ) = 2 / (k.factorial : ℝ) := by
  let g := fun y : ℝ => Real.exp (y ^ 2)
  have he : deriv g = fun y => 2 * y * Real.exp (y ^ 2) := by
    funext y
    apply HasDerivAt.deriv
    apply (hasDerivAt_pow 2 y).exp.congr_deriv
    norm_num [mul_comm]
  have step (n : ℕ) : iteratedDeriv (n + 1 + 1) g 0 =
      2 * ((n + 1 : ℕ) : ℝ) * iteratedDeriv n g 0 := by
    have hi : ContDiffAt ℝ (n + 1 : ℕ) (fun t : ℝ => t) 0 := contDiffAt_id
    have hg : ContDiffAt ℝ (n + 1 : ℕ) g 0 := (hi.pow 2).exp
    have hm : 1 ∈ Finset.range (n + 1 + 1) := Finset.mem_range.mpr (by omega)
    have hd : deriv g = fun y => 2 * (y * g y) := by
      rw [he]
      funext y
      exact mul_assoc _ _ _
    rw [iteratedDeriv_succ', hd, iteratedDeriv_const_mul_field 2 (fun y => y * g y),
      iteratedDeriv_fun_mul hi hg, Finset.sum_eq_single_of_mem 1 hm]
    · rw [iteratedDeriv_fun_id_zero, if_pos rfl, Nat.choose_one_right, Nat.add_sub_cancel,
        mul_one, mul_assoc]
    · intro i _ hi'
      rw [iteratedDeriv_fun_id_zero, if_neg hi', mul_zero, zero_mul]
  have evenValue (j : ℕ) :
      iteratedDeriv (2 * j) g 0 * (j.factorial : ℝ) = ((2 * j).factorial : ℝ) := by
    induction j with
    | zero => simp [g]
    | succ j ih =>
      rw [show 2 * j.succ = 2 * j + 1 + 1 by omega, step, Nat.factorial_succ j,
        Nat.factorial_succ (2 * j + 1), Nat.factorial_succ (2 * j)]
      push_cast
      rw [← ih]
      ring
  have oddValue (j : ℕ) : iteratedDeriv (2 * j + 1) g 0 = 0 := by
    induction j with
    | zero => rw [Nat.mul_zero, iteratedDeriv_succ', he, iteratedDeriv_zero]; simp
    | succ j ih =>
      rw [show 2 * j.succ + 1 = 2 * j + 1 + 1 + 1 by omega, step, ih, mul_zero]
  have shift (n : ℕ) : iteratedDeriv n (fun y => 2 * y * Real.exp (y ^ 2)) 0 =
      iteratedDeriv (n + 1) g 0 := by rw [iteratedDeriv_succ', he]
  have hn (n : ℕ) : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  refine ⟨?_, oddValue k, (shift _).trans (oddValue k), ?_⟩
  · rw [div_eq_div_iff (hn _) (hn _), one_mul]
    exact evenValue k
  · rw [shift, step, div_eq_div_iff (hn _) (hn _), mul_assoc _ (iteratedDeriv (2 * k) g 0),
      evenValue, Nat.factorial_succ (2 * k), Nat.cast_mul, mul_assoc]

abbrev CenterDerivativesOfTheTwoSquareExponentialExpansions := p636_l27

private theorem signedPowerTerm (x : ℝ) (m k : ℕ) :
    (-1 : ℝ) ^ k * x ^ (m * k) = (-(x ^ m)) ^ k := by
  rw [pow_mul]
  exact (neg_pow (x ^ m) k).symm

private theorem signedPowerSum (m : ℕ) (hm : m ≠ 0) (x s : ℝ) :
    OrderedSum (fun k => (-1 : ℝ) ^ k * x ^ (m * k)) s ↔
      |x| < 1 ∧ s = 1 / (1 + x ^ m) := by
  simp only [signedPowerTerm, Chapter03.p146_l47, abs_neg, abs_pow,
    pow_lt_one_iff_of_nonneg (abs_nonneg x) hm, sub_neg_eq_add]

theorem example_10_21 :
    RepresentsOn (evenSlots (fun k => (-1 : ℝ) ^ k)) 0 (fun x => 1 / (1 + x ^ 2))
      (Ioo (-1) 1) ∧
    (∀ x : ℝ, |x| < 1 → OrderedSum (fun k => (-1 : ℝ) ^ k * x ^ (2 * k))
      (1 / (1 + x ^ 2))) ∧
    ∀ j : ℕ, evenSlots (fun k => (-1 : ℝ) ^ k) (2 * j) = (-1 : ℝ) ^ j ∧
      evenSlots (fun k => (-1 : ℝ) ^ k) (2 * j + 1) = 0 ∧
      iteratedDeriv (2 * j) (fun x : ℝ => 1 / (1 + x ^ 2)) 0 / ((2 * j).factorial : ℝ) =
        (-1 : ℝ) ^ j ∧
      iteratedDeriv (2 * j) (fun x : ℝ => 1 / (1 + x ^ 2)) 0 =
        (-1 : ℝ) ^ j * ((2 * j).factorial : ℝ) ∧
      iteratedDeriv (2 * j + 1) (fun x : ℝ => 1 / (1 + x ^ 2)) 0 = 0 := by
  have hs (x : ℝ) (hx : |x| < 1) :
      OrderedSum (fun k => (-1 : ℝ) ^ k * x ^ (2 * k)) (1 / (1 + x ^ 2)) := by
    have hx' : |x ^ 2| < 1 := by
      rw [abs_pow]
      exact pow_lt_one₀ (abs_nonneg _) hx (by decide)
    simp only [signedPowerTerm]
    exact Chapter09.example_9_1 (abs_lt.mp hx')
  have hf : RepresentsOn (evenSlots (fun k => (-1 : ℝ) ^ k)) 0
      (fun x => 1 / (1 + x ^ 2)) (Ioo (-1) 1) := by
    intro x hx
    change OrderedSum (PowerSeriesTerms (evenSlots (fun k => (-1 : ℝ) ^ k)) (x - 0)) _
    rw [sub_zero, exercise_10_2_1_a.2]
    exact hs x (abs_lt.mpr hx)
  have hD : Ioo (-1 : ℝ) 1 ∈ 𝓝 0 := Ioo_mem_nhds (by norm_num) (by norm_num)
  have ht := (p634_l24 hD hf).1.symm
  have hd (n : ℕ) : iteratedDeriv n (fun x : ℝ => 1 / (1 + x ^ 2)) 0 =
      evenSlots (fun k => (-1 : ℝ) ^ k) n * (n.factorial : ℝ) := by
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    exact (div_eq_iff hn).mp (congrFun ht n)
  refine ⟨hf, hs, fun j => ⟨evenSlotValue _ j, oddSlotValue _ j,
    (congrFun ht _).trans (evenSlotValue _ j), ?_, ?_⟩⟩
  · rw [hd, evenSlotValue]
  · rw [hd, oddSlotValue, zero_mul]

abbrev QuadraticReciprocalSeriesAndEvenOddDerivatives := example_10_21

theorem p635_l14 :
    (∀ x : ℝ, 0 < 1 + x ^ 2) ∧
    (∀ x s : ℝ, OrderedSum (fun k => (-1 : ℝ) ^ k * x ^ (2 * k)) s ↔
      |x| < 1 ∧ s = 1 / (1 + x ^ 2)) ∧
    ¬ RepresentsOn (evenSlots (fun k => (-1 : ℝ) ^ k)) 0 (fun x => 1 / (1 + x ^ 2)) univ := by
  have h := signedPowerSum 2 (by decide)
  refine ⟨fun x => by positivity, h, fun hf => ?_⟩
  have hs : OrderedSum (PowerSeriesTerms (evenSlots (fun k => (-1 : ℝ) ^ k)) (1 - 0))
      (1 / (1 + 1 ^ 2)) := hf 1 (mem_univ _)
  rw [sub_zero, exercise_10_2_1_a.2, h] at hs
  exact (lt_irrefl (1 : ℝ)) (by simpa only [abs_one] using hs.1)

abbrev QuadraticReciprocalEverywhereButSeriesOnlyInsideUnitInterval := p635_l14

theorem example_10_22 :
    ContDiff ℝ ∞ (fun x : ℝ => 1 / (1 + x ^ 2)) ∧
    (fun k => iteratedDeriv k (fun x : ℝ => 1 / (1 + x ^ 2)) 0 / (k.factorial : ℝ)) =
      evenSlots (fun k => (-1 : ℝ) ^ k) ∧
    (∀ x s : ℝ, OrderedSum (PowerSeriesTerms
      (fun k => iteratedDeriv k (fun t : ℝ => 1 / (1 + t ^ 2)) 0 / (k.factorial : ℝ)) x) s ↔
      |x| < 1 ∧ s = 1 / (1 + x ^ 2)) ∧
    ¬ ∃ b : ℕ → ℝ, RepresentsOn b 0 (fun x => 1 / (1 + x ^ 2)) univ := by
  have hD : Ioo (-1 : ℝ) 1 ∈ 𝓝 0 := Ioo_mem_nhds (by norm_num) (by norm_num)
  obtain ⟨he, hu⟩ := p634_l24 hD example_10_21.1
  refine ⟨?_, he.symm, fun x s => ?_, ?_⟩
  · have hone : ContDiff ℝ ∞ (fun _ : ℝ => (1 : ℝ)) := contDiff_const
    exact hone.div (hone.add (contDiff_id.pow 2)) (fun x => (p635_l14.1 x).ne')
  · rw [← he, exercise_10_2_1_a.2]
    exact p635_l14.2.1 x s
  · rintro ⟨b, hb⟩
    have h := hu b (fun x _ => hb x (mem_univ _))
    rw [h] at hb
    exact p635_l14.2.2 hb

abbrev SmoothQuadraticReciprocalHasNoGlobalMaclaurinRepresentation := example_10_22

/-- The multiplier can vanish inside the interval (in particular at zero),
but outside it cancellation still detects divergence, including both endpoints. -/
private theorem scaleUnitSeries {u : ℕ → ℝ} {x y b : ℝ}
    (h : ∀ t, OrderedSum u t ↔ |x| < 1 ∧ t = y) (hb : 1 ≤ |x| → b ≠ 0) (s : ℝ) :
    OrderedSum (fun k => b * u k) s ↔ |x| < 1 ∧ s = b * y := by
  constructor
  · intro hs
    have hx : |x| < 1 := by
      by_contra! hn
      have ht := Chapter03.theorem_3_9 hs b⁻¹
      simp only [inv_mul_cancel_left₀ (hb hn)] at ht
      exact hn.not_gt ((h _).mp ht).1
    exact ⟨hx, Chapter03.theorem_3_7 hs (Chapter03.theorem_3_9 ((h y).mpr ⟨hx, rfl⟩) b)⟩
  · rintro ⟨hx, rfl⟩
    exact Chapter03.theorem_3_9 ((h y).mpr ⟨hx, rfl⟩) b

theorem exercise_10_4_2 (x s : ℝ) :
    (OrderedSum (fun k => (-1 : ℝ) ^ k * x ^ (2 * k + 1)) s ↔
      |x| < 1 ∧ s = x / (1 + x ^ 2)) ∧
    (OrderedSum (fun k => (-1 : ℝ) ^ k * ((k : ℝ) + 1) * x ^ (2 * k + 1)) s ↔
      |x| < 1 ∧ s = x / (1 + x ^ 2) ^ 2) := by
  have hn (hx : 1 ≤ |x|) : x ≠ 0 := abs_pos.mp (zero_lt_one.trans_le hx)
  constructor
  · have he (k : ℕ) : x * ((-1 : ℝ) ^ k * x ^ (2 * k)) =
        (-1 : ℝ) ^ k * x ^ (2 * k + 1) := by rw [pow_succ]; ring
    simpa only [he, ← mul_div_assoc, mul_one] using scaleUnitSeries (p635_l14.2.1 x) hn s
  · have h (t : ℝ) : OrderedSum (fun k => ((k : ℝ) + 1) * (-(x ^ 2)) ^ k) t ↔
        |x| < 1 ∧ t = 1 / (1 + x ^ 2) ^ 2 := by
      rw [Chapter03.exercise_3_8_2_corrected, abs_neg, abs_pow,
        pow_lt_one_iff_of_nonneg (abs_nonneg x) (by decide : 2 ≠ (0 : ℕ)), sub_neg_eq_add]
    have he (k : ℕ) : x * (((k : ℝ) + 1) * (-(x ^ 2)) ^ k) =
        (-1 : ℝ) ^ k * ((k : ℝ) + 1) * x ^ (2 * k + 1) := by
      rw [← signedPowerTerm, pow_succ]; ring
    simpa only [he, ← mul_div_assoc, mul_one] using scaleUnitSeries h hn s

abbrev OddExpansionsForFirstAndSecondQuadraticDenominators := exercise_10_4_2

theorem exercise_10_4_3 (x s : ℝ) :
    (OrderedSum (fun k => (-1 : ℝ) ^ k * x ^ (3 * k)) s ↔
      |x| < 1 ∧ s = 1 / (1 + x ^ 3)) ∧
    (OrderedSum (fun k => (-1 : ℝ) ^ k * x ^ (3 * k + 2)) s ↔
      |x| < 1 ∧ s = x ^ 2 / (1 + x ^ 3)) := by
  have h := signedPowerSum 3 (by decide) x
  have hn (hx : 1 ≤ |x|) : x ^ 2 ≠ 0 := pow_ne_zero _ (abs_pos.mp (zero_lt_one.trans_le hx))
  have he (k : ℕ) : x ^ 2 * ((-1 : ℝ) ^ k * x ^ (3 * k)) =
      (-1 : ℝ) ^ k * x ^ (3 * k + 2) := by rw [pow_add]; ring
  exact ⟨h s, by simpa only [he, ← mul_div_assoc, mul_one] using scaleUnitSeries h hn s⟩

abbrev ReciprocalAndQuadraticNumeratorOverOnePlusCube := exercise_10_4_3

end Bruckner.ElementaryRealAnalysis.Chapter10
