import Tao.Analysis2.Chapter04.ProductPowerSeries
import Tao.Analysis2.Chapter04.RecenteringBounds
import Tao.Analysis2.Chapter04.RadiusByConvergence
import Tao.Analysis2.Chapter04.PowerSeriesIntegral

/-! Definition 4.5.1 and Theorem 4.5.2(a–c), Exercise 4.5.1
(PDF 92–94). Use the ratio test, recentering and termwise differentiation. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07
  Tao.Analysis1.Chapter10 Tao.Analysis1.Chapter11
open scoped ENNReal

def reciprocalFactorial (n : ℕ) : ℝ := 1 / n.factorial

def definition_4_5_1 := PowerSeriesSum 0 reciprocalFactorial

abbrev seriesExp := definition_4_5_1

def expTerms (x : ℝ) (n : ℕ) := x^n / (n.factorial : ℝ)

theorem expTermsEq (x : ℝ) : terms 0 reciprocalFactorial x = expTerms x := by
  funext n
  simp [terms,PowerTerm,definition_4_1_1,reciprocalFactorial,expTerms,div_eq_mul_inv,mul_comm]

theorem exercise_4_5_1_ratio {x : ℝ} (hx : x ≠ 0) :
    Approaches (ratios (magnitude (expTerms x))) 0 := by
  have h := proposition_6_1_11.mul_const |x|
  rw [zero_mul] at h
  apply h.congr
  intro n
  have h₁ : 0 < |x| := abs_pos.mpr hx
  have h₂ : 0 < (n.factorial:ℝ) := by positivity
  simp only [unitFrac,ratios,magnitude,expTerms,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,
    Nat.cast_one,abs_div,abs_pow,abs_mul,abs_of_pos h₂,abs_of_pos (show 0 < (n:ℝ)+1 by positivity)]
  rw [pow_succ]
  field_simp

abbrev ExponentialTermRatio := @exercise_4_5_1_ratio

theorem exponentialAbsolute (x : ℝ) : Absolute (expTerms x) := by
  by_cases hx : x = 0
  · subst x
    rw [← expTermsEq]
    exact (p079_l25 _ _).2
  have hn (n : ℕ) : expTerms x n ≠ 0 := div_ne_zero (pow_ne_zero n hx) (by positivity)
  have he := ((EqualEnvelopes ..).mp (exercise_4_5_1_ratio hx)).1
  exact (corollary_7_5_3_a 0 hn (he.trans_lt (by norm_num))).1

theorem exponentialSum (x : ℝ) : SumsTo (expTerms x) (seriesExp x) := by
  obtain ⟨L,hL⟩ := (proposition_7_2_9 (exponentialAbsolute x)).choose
  rw [← expTermsEq] at hL ⊢
  rw [seriesExp,definition_4_5_1,sumOfConvergentTerms hL]
  exact hL

theorem exponentialRadius : Radius reciprocalFactorial = ∞ := by
  apply p081_l15 0
  · intro x _
    rw [expTermsEq]
    exact ⟨_,exponentialSum x⟩
  · exact fun _ h => (not_top_lt h).elim

theorem exponentialInside (x : ℝ) : x ∈ convergenceInterval 0 reciprocalFactorial := by
  change ENNReal.ofReal |x-0| < Radius reciprocalFactorial
  rw [exponentialRadius]
  exact ENNReal.ofReal_lt_top

theorem theorem_4_5_2_a :
    (∀ x, Absolute (expTerms x) ∧ SumsTo (expTerms x) (seriesExp x)) ∧
    Radius reciprocalFactorial = ∞ ∧ RealAnalyticOn univ seriesExp := by
  refine ⟨fun x => ⟨exponentialAbsolute x,exponentialSum x⟩,exponentialRadius,isOpen_univ,?_⟩
  intro x _
  have he : Expansion univ seriesExp 0 (|x|+1) reciprocalFactorial :=
    expansionOfSums (by positivity) (subset_univ _) (fun y _ => p080_l49 (exponentialInside y))
  exact exercise_4_2_8_f he (memCentered.mpr (by simp))

abbrev ExponentialEntireRealAnalytic := theorem_4_5_2_a

theorem theorem_4_5_2_b (x : ℝ) : HasDerivAt seriesExp (seriesExp x) x := by
  have he : derivativeCoefficients reciprocalFactorial = reciprocalFactorial := by
    funext n
    simp only [derivativeCoefficients,reciprocalFactorial,Nat.factorial_succ,Nat.cast_mul]
    field_simp
  have hd := theorem_4_1_6_d (exponentialInside x)
  rw [he] at hd
  exact hd

abbrev ExponentialDerivative := theorem_4_5_2_b

theorem primitiveIntegral {f F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Icc a b, HasDerivAt F (f x) x) :
    RI (Icc a b) f (F b - F a) := by
  rcases hab.eq_or_lt with rfl|h
  · rw [sub_self]
    exact Has.small (positiveId _) (by rw [Icc_self]; exact Set.subsingleton_singleton) _
  obtain ⟨t,ht⟩ := corollary_11_5_2 hc
  have hf : Antiderivative (Icc a b) f F := fun x hx =>
    definition_10_1_1_iff.mpr ⟨hx,closedCluster h hx,(hd x hx).hasDerivWithinAt⟩
  rwa [← theorem_11_9_4 h ht hf]

theorem theorem_4_5_2_c :
    Continuous seriesExp ∧ ∀ a b : ℝ, a ≤ b →
      RI (Icc a b) seriesExp (seriesExp b - seriesExp a) := by
  have hc := continuous_iff_continuousAt.mpr (fun x => (theorem_4_5_2_b x).continuousAt)
  exact ⟨hc,fun _ _ h => primitiveIntegral h hc.continuousOn (fun x _ => theorem_4_5_2_b x)⟩

abbrev ExponentialContinuityAndIntegral := theorem_4_5_2_c

end

end Tao.Analysis2.Chapter04
