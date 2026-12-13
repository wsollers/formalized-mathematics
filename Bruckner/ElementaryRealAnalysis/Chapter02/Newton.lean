import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! §2.1 (PDF 51–53). The index is the number of updates, so `p051_l20 0` is x₁. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter02

open Filter
open scoped Topology

noncomputable section

/-- The intercept of the tangent is the new guess, not necessarily a root. -/
theorem p051_l07 (f : ℝ → ℝ) (x d : ℝ) (hf : HasDerivAt f d x) (hd : d ≠ 0) :
    ∀ y : ℝ, f x + d * (y - x) = 0 ↔ y = x - f x / deriv f x := by
  intro y
  conv_rhs => rw [hf.deriv, eq_sub_iff_add_eq, add_comm y, ← eq_sub_iff_add_eq, div_eq_iff hd]
  constructor <;> intro h <;> linarith

abbrev NewtonTangentIntercept := p051_l07

theorem p051_l09 (F : ℝ → ℝ) (a : ℝ) :
    F^[0] a = a ∧ ∀ n : ℕ, F^[n + 1] a = F (F^[n] a) := by
  exact ⟨rfl, fun n => Function.iterate_succ_apply' F n a⟩

abbrev IterationFromFirstGuess := p051_l09

theorem p051_l17 (x : ℝ) (hx : x ≠ 0) :
    let f := fun t : ℝ => t ^ 2 - 2
    f (Real.sqrt 2) = 0 ∧ deriv f x = 2 * x ∧ deriv f x ≠ 0 ∧
      x - f x / deriv f x = x - (x ^ 2 - 2) / (2 * x) := by
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 - 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).sub_const (2 : ℝ))
  refine ⟨sub_eq_zero.mpr (Real.sq_sqrt (by norm_num)), hd.deriv, ?_, ?_⟩
  · rw [hd.deriv]
    exact mul_ne_zero two_ne_zero hx
  · rw [hd.deriv]

abbrev NewtonUpdateForSquareRootTwo := p051_l17

def p051_l20 : ℕ → ℝ
  | 0 => 1
  | n + 1 => p051_l20 n - (p051_l20 n ^ 2 - 2) / (2 * p051_l20 n)

abbrev RootTwoIterate := p051_l20

private theorem rootBounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 2 := by
  exact ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

private theorem errorIdentity (n : ℕ) (hx : 0 < p051_l20 n) :
    p051_l20 (n + 1) - Real.sqrt 2 = (p051_l20 n - Real.sqrt 2) ^ 2 / (2 * p051_l20 n) := by
  rw [p051_l20, eq_div_iff (mul_ne_zero two_ne_zero hx.ne'), sub_mul, sub_mul,
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hx.ne'), sub_sq, Real.sq_sqrt (by norm_num)]
  ring

theorem p051_l20_domain (n : ℕ) :
    1 ≤ p051_l20 n ∧ 0 < 2 * p051_l20 n := by
  have h : 1 ≤ p051_l20 n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have hx : 0 < p051_l20 n := zero_lt_one.trans_le ih
      apply rootBounds.1.le.trans
      apply sub_nonneg.mp
      rw [errorIdentity n hx]
      exact div_nonneg (sq_nonneg _) (mul_pos zero_lt_two hx).le
  exact ⟨h, mul_pos zero_lt_two (zero_lt_one.trans_le h)⟩

abbrev NewtonDenominatorsPositive := p051_l20_domain

private theorem contraction (n : ℕ) :
    |p051_l20 (n + 1) - Real.sqrt 2| ≤ |p051_l20 n - Real.sqrt 2| / 2 := by
  obtain ⟨hl, hp⟩ := p051_l20_domain n
  have h : |p051_l20 n - Real.sqrt 2| ≤ p051_l20 n := by
    rw [abs_le]
    constructor <;> linarith [rootBounds.1, rootBounds.2]
  rw [errorIdentity n (zero_lt_one.trans_le hl), abs_of_nonneg (div_nonneg
    (sq_nonneg _) hp.le), div_le_iff₀ hp, ← sq_abs, sq]
  calc
    _ ≤ |p051_l20 n - Real.sqrt 2| * p051_l20 n :=
      mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := by ring

private theorem errorAntitone : Antitone (fun n => |p051_l20 n - Real.sqrt 2|) := by
  apply antitone_nat_of_succ_le
  intro n
  exact (contraction n).trans (half_le_self_iff.mpr (abs_nonneg _))

theorem p052_l05 :
    p051_l20 0 = 1 ∧ p051_l20 1 = 3 / 2 ∧ p051_l20 2 = 17 / 12 ∧
    p051_l20 3 = 577 / 408 ∧ p051_l20 4 = 665857 / 470832 ∧
    p051_l20 5 = 886731088897 / 627013566048 ∧
    p051_l20 6 = 1572584048032918633353217 / 1111984844349868137938112 := by
  have h₁ : p051_l20 0 = 1 := rfl
  have h₂ : p051_l20 1 = 3 / 2 := by rw [p051_l20, h₁]; norm_num
  have h₃ : p051_l20 2 = 17 / 12 := by rw [p051_l20, h₂]; norm_num
  have h₄ : p051_l20 3 = 577 / 408 := by rw [p051_l20, h₃]; norm_num
  have h₅ : p051_l20 4 = 665857 / 470832 := by rw [p051_l20, h₄]; norm_num
  have h₆ : p051_l20 5 = 886731088897 / 627013566048 := by rw [p051_l20, h₅]; norm_num
  refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, ?_⟩
  rw [p051_l20, h₆]
  norm_num

abbrev FirstSevenNewtonValues := p052_l05

/-- Each displayed approximation is within one unit in its last place. -/
theorem p052_l07 :
    let close := fun x d : ℝ => |x * 10 ^ 59 - d| < 1
    close (p051_l20 2) 141666666666666666666666666666666666666666666666666666666667 ∧
    close (p051_l20 3) 141421568627450980392156862745098039215686274509803921568628 ∧
    close (p051_l20 4) 141421356237468991062629557889013491011655962211574404458490 ∧
    close (p051_l20 5) 141421356237309504880168962350253024361498192577619742849829 ∧
    close (p051_l20 6) 141421356237309504880168872420969807856967187537723400156101 := by
  obtain ⟨_, _, h₃, h₄, h₅, h₆, h₇⟩ := p052_l05
  dsimp only
  rw [h₃, h₄, h₅, h₆, h₇]
  norm_num [abs_lt]

abbrev NewtonTableDecimalAccuracy := p052_l07

theorem p052_l17 :
    let d : ℝ := 141421356237309504880168872420969807856967187537694807317668
    |Real.sqrt 2 - d / 10 ^ 59| < 1 / 10 ^ 59 := by
  intro d
  rw [abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add]
  constructor
  · apply Real.lt_sqrt_of_sq_lt
    norm_num [d]
  · rw [Real.sqrt_lt' (by norm_num [d])]
    norm_num [d]

abbrev RootTwoDecimalAccuracy := p052_l17

private theorem nearRoot (q ε : ℝ) (hp : 0 < q + ε)
    (hl : (q - ε) ^ 2 < 2) (hu : 2 < (q + ε) ^ 2) :
    |q - Real.sqrt 2| < ε := by
  have h₁ := Real.lt_sqrt_of_sq_lt hl
  have h₂ := (Real.sqrt_lt' hp).mpr hu
  rw [abs_lt]
  constructor <;> linarith

theorem p052_l21 (n : ℕ) (hn : 4 ≤ n + 1) :
    |p051_l20 n - Real.sqrt 2| < 1 / 10 ^ 5 := by
  refine lt_of_le_of_lt (errorAntitone (show 3 ≤ n from Nat.le_of_succ_le_succ hn)) ?_
  change |p051_l20 3 - Real.sqrt 2| < _
  rw [p052_l05.2.2.2.1]
  apply nearRoot <;> norm_num

abbrev NewtonErrorFromFourthTerm := p052_l21

theorem p052_l25 (n : ℕ) (hn : 7 ≤ n + 1) :
    |p051_l20 n - Real.sqrt 2| < 1 / 10 ^ 47 := by
  refine lt_of_le_of_lt (errorAntitone (show 6 ≤ n from Nat.le_of_succ_le_succ hn)) ?_
  change |p051_l20 6 - Real.sqrt 2| < _
  obtain ⟨_, _, _, _, _, _, h₇⟩ := p052_l05
  rw [h₇]
  apply nearRoot <;> norm_num

abbrev NewtonErrorFromSeventhTerm := p052_l25

/-- Six terms are not six updates from the first term. -/
theorem p052_l29_counterexample :
    1 / 10 ^ 47 < |p051_l20 5 - Real.sqrt 2| := by
  rw [p052_l05.2.2.2.2.2.1]
  apply lt_of_lt_of_le _ (le_abs_self _)
  rw [lt_sub_comm]
  exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

abbrev SixthNewtonTermMissesTolerance := p052_l29_counterexample

theorem p052_l29_corrected : |p051_l20 6 - Real.sqrt 2| < 1 / 10 ^ 47 := by
  exact p052_l25 6 le_rfl

abbrev SixNewtonUpdatesMeetTolerance := p052_l29_corrected

theorem p053_l19 : Tendsto p051_l20 atTop (𝓝 (Real.sqrt 2)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)) (fun _ => dist_nonneg) ?_
  intro n
  change dist (p051_l20 n) (Real.sqrt 2) ≤ (1 / 2 : ℝ) ^ n
  rw [Real.dist_eq]
  induction n with
  | zero =>
    rw [p051_l20, pow_zero, abs_le]
    constructor <;> linarith [rootBounds.1, rootBounds.2]
  | succ n =>
    rw [pow_succ]
    exact (contraction n).trans (by linarith)

abbrev NewtonConvergesToRootTwo := p053_l19

theorem p053_l04 (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |p051_l20 n - Real.sqrt 2| < ε := by
  simpa only [Real.dist_eq] using (Metric.tendsto_atTop.mp p053_l19 ε hε)

abbrev NewtonEventuallyWithinEveryTolerance := p053_l04

theorem p053_l18 (a : ℝ) (ha : Tendsto p051_l20 atTop (𝓝 a)) :
    a = Real.sqrt 2 := by
  exact tendsto_nhds_unique ha p053_l19

abbrev NewtonLimitUnique := p053_l18

end

end Bruckner.ElementaryRealAnalysis.Chapter02
