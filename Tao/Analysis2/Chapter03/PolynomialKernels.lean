import Tao.Analysis2.Chapter03.CompactSupport
import Tao.Analysis2.Chapter03.IntervalPolynomials
import Tao.Analysis1.Chapter11.Fundamental
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.Indicator

/-! Exercises 3.8.2 and 3.8.9. Normalize the truncated powers of 1−x² (PDF 76–78). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Set Filter Topology Polynomial Tao.Analysis1.Chapter10 Tao.Analysis1.Chapter11
open scoped Classical

variable {a b ε δ : ℝ} {f : ℝ → ℝ}

def remark_3_8_17 (a b : ℝ) (f : ℝ → ℝ) := (Icc a b).indicator f
abbrev ExtendByZero := remark_3_8_17

theorem continuousExtensionByZero (hab : a ≤ b) (h : ContinuousOn f (Icc a b))
    (ha : f a = 0) (hb : f b = 0) : Continuous (ExtendByZero a b f) := by
  apply continuous_indicator
  · intro x hx
    rw [frontier_Icc hab] at hx
    rcases hx with rfl|hx
    · exact ha
    · rw [mem_singleton_iff] at hx
      rwa [hx]
  · rwa [isClosed_Icc.closure_eq]

theorem lemma_3_8_16 (h : ContinuousOn f (Icc 0 1)) (ha : f 0 = 0) (hb : f 1 = 0) :
    Continuous (ExtendByZero 0 1 f) :=
  continuousExtensionByZero zero_le_one h ha hb

abbrev ContinuousZeroExtension := @lemma_3_8_16
abbrev exercise_3_8_9 := @lemma_3_8_16
abbrev VerifyContinuousZeroExtension := @exercise_3_8_9

theorem exercise_3_8_2_a (y : ℝ) (hy : 0 ≤ y) (h : y ≤ 1) (n : ℕ) :
    1 - n*y ≤ (1-y)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h))
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (pow_nonneg hy 2)]

abbrev PowerLowerBound := exercise_3_8_2_a

def kernelPower (n : ℕ) (x : ℝ) := (1-x^2)^n

theorem kernelNonneg (n : ℕ) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ kernelPower n x :=
  pow_nonneg (sub_nonneg.mpr (by nlinarith [hx.1,hx.2])) _

theorem quadraticLowerArea (n : ℕ) (hn : 0 < n) :
    let u := 1 / Real.sqrt n
    RI (Icc (-u) u) (fun x => 1 - n*x^2) (4*u/3) := by
  intro u
  have hu : 0 < u := by unfold u; positivity
  have hi : -u < u := by linarith
  have he : (n : ℝ)*u^2 = 1 := by
    unfold u
    rw [div_pow,Real.sq_sqrt (by positivity)]
    field_simp
  let F (x : ℝ) := x - n*x^3/3
  have hd : Antiderivative (Icc (-u) u) (fun x => 1 - n*x^2) F := by
    intro x hx
    refine definition_10_1_1_iff.mpr ⟨hx,closedCluster hi hx,?_⟩
    apply HasDerivAt.hasDerivWithinAt
    apply ((hasDerivAt_id' x).sub (((hasDerivAt_pow 3 x).const_mul (n : ℝ)).div_const 3)).congr_deriv
    norm_num
    ring
  obtain ⟨A,hA⟩ := corollary_11_5_2 (a := -u) (b := u) (f := fun x => 1 - n*x^2) (by fun_prop)
  have h := theorem_11_9_4 hi hA hd
  unfold F at h
  have h' : A = 4*u/3 := by linarith [congrArg (· * u) he]
  rwa [← h']

theorem exercise_3_8_2_b (n : ℕ) (hn : 0 < n) :
    ∃ A, RI (Icc (-1) 1) (kernelPower n) A ∧ 1 / Real.sqrt n ≤ A := by
  let u := 1 / Real.sqrt n
  have hu : 0 < u := by unfold u; positivity
  have ht : u ≤ 1 := by
    have h₀ : (1:ℝ) ≤ Real.sqrt n := by
      simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    simpa [u] using one_div_le_one_div_of_le zero_lt_one h₀
  have hsub := Icc_subset_Icc (neg_le_neg ht) ht
  have hc : Continuous (kernelPower n) := by unfold kernelPower; fun_prop
  obtain ⟨A,hA⟩ := corollary_11_5_2 (hc.continuousOn (s := Icc (-1) 1))
  have h' := hA.restrict boxCC hsub
  have hl := (quadraticLowerArea n hn).mono h' (by
    intro x hx
    have h := hsub hx
    exact exercise_3_8_2_a (x^2) (sq_nonneg _) (by nlinarith [h.1,h.2]) n)
  refine ⟨A,hA,le_trans ?_ (hl.trans (RI.subinterval hA h' hsub (kernelNonneg n)))⟩
  change u ≤ 4*u/3
  linarith

abbrev KernelIntegralLowerBound := exercise_3_8_2_b

end

end Tao.Analysis2.Chapter03
