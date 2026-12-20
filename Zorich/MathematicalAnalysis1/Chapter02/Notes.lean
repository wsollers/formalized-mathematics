import Bruckner.ElementaryRealAnalysis.Chapter02.LindemannPi
import Zorich.MathematicalAnalysis1.Chapter02.Archimedes
import Mathlib.FieldTheory.AbelRuffini
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Rat.Lemmas

namespace Zorich.MathematicalAnalysis1.Chapter02
noncomputable section
open Polynomial

-- 57:32-33 claim RadicalCriterion | Necessary Galois condition, not the nonsolvability of the generic polynomial.
theorem p057_l32_reduction {K L : Type*} [Field K] [Field L] [Algebra K L]
    (p : K[X]) (h : Irreducible p) (k : ¬ IsSolvable p.Gal) :
    ∀ x ∈ solvableByRad K L, aeval x p ≠ 0 :=
  fun _ t e => k (isSolvable_gal_of_irreducible t h e)

def orderedModel (K : Type) (f : Field K) (o : LinearOrder K) : Prop :=
  letI := f
  letI := o
  ∃ t : IsStrictOrderedRing K, @definition_2_1_1 K f o t

-- 59:32-35 claim ModelWitness | Existence of a model in the ambient theory; not a formal relative-consistency result.
theorem p059_l34 : ∃ (K : Type) (f : Field K) (o : LinearOrder K), orderedModel K f o :=
  ⟨ℝ,inferInstance,inferInstance,inferInstance,completeness_2_1⟩

-- 71:9-10 claim CoprimeBridge | Shared signed units characterize Mathlib coprimality over the integers.
theorem p071_l09_iff (a b : ℤ) : p071_l09 a b ↔ IsCoprime a b := by
  constructor
  · intro h
    rw [Int.isCoprime_iff_gcd_eq_one]
    have k := h _ (Int.gcd_dvd_left a b) (Int.gcd_dvd_right a b)
    omega
  · intro h d p q
    exact Int.isUnit_iff.mp (h.isUnit_of_dvd' p q)

-- 96:40-46 claim MinimalDenominator | The reduced denominator divides every positive denominator, and at that denominator the numerator is unique.
theorem p096_l40 (q : ℚ) (a : ℤ) (b : ℕ) (hb : 0 < b) (h : q = a/(b : ℚ)) :
    q.den ∣ b ∧ q.den ≤ b ∧ (q.den = b → q.num = a) := by
  have d : q.den ∣ b := by
    have t := Rat.den_dvd a (b : ℤ)
    rw [Rat.divInt_eq_div,Int.cast_natCast,← h] at t
    exact_mod_cast t
  refine ⟨d,Nat.le_of_dvd hb d,fun e => ?_⟩
  have k := (Rat.num_div_den q).trans h
  rw [e] at k
  exact_mod_cast (div_left_inj' (by positivity : (b : ℚ) ≠ 0)).mp k

open Real

-- 73:30-33 claim CircumferenceRatio | Compute the arc length as the integral of speed over one turn, then divide by the diameter.
theorem p073_l30 (r : ℝ) (h : 0 < r) :
    (∫ t in (0 : ℝ)..2*Real.pi, ‖deriv (circleMap 0 r) t‖)/(2*r) = Real.pi := by
  simp only [deriv_circleMap,norm_mul,Complex.norm_I,mul_one,norm_circleMap_zero,abs_of_pos h,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  field_simp

-- 73:15-20 claim AlgebraicInputs | The suggested base and exponent meet the Gelfond–Schneider hypotheses; irrationality alone does not settle the power.
theorem p073_l18 : IsAlgebraic ℚ (2 : ℝ) ∧ (0 : ℝ) < 2 ∧ (2 : ℝ) ≠ 1 ∧
    IsAlgebraic ℚ (√2 : ℝ) ∧ Irrational (√2) ∧ Irrational Real.pi := by
  have a : IsAlgebraic ℚ (2 : ℝ) := by simpa using (isAlgebraic_algebraMap (A := ℝ) (2 : ℚ))
  exact ⟨a,by norm_num,by norm_num,IsAlgebraic.of_pow (by decide : 0 < 2)
    (by rw [Real.sq_sqrt (by norm_num)]; exact a),irrational_sqrt_two,irrational_pi⟩

-- 73:15-16 Use the rational form of the Lindemann argument.
theorem p073_l15 : Transcendental ℚ Real.pi :=
  Bruckner.ElementaryRealAnalysis.Chapter02.p063_l18_rat
abbrev PiTranscendental := p073_l15

-- 73:34-37 claim CircleConstructionReduction | Transcendence rules out producing the unit-circle ratio or the side of an equal-area square even by arbitrary radicals.
theorem p073_l34_reduction (h : Transcendental ℚ Real.pi) :
    Real.pi ∉ solvableByRad ℚ ℝ ∧ ¬ ∃ t ∈ solvableByRad ℚ ℝ, t^2 = Real.pi := by
  have e : Real.pi ∉ solvableByRad ℚ ℝ :=
    fun t => h (isIntegral_of_mem_solvableByRad t).isAlgebraic
  refine ⟨e,?_⟩
  rintro ⟨t,k,m⟩
  rw [sq] at m
  exact e (m ▸ (solvableByRad ℚ ℝ).mul_mem k k)

abbrev RadicalCriterion := @p057_l32_reduction
abbrev ModelWitness := @p059_l34
abbrev CoprimeBridge := @p071_l09_iff
abbrev MinimalDenominator := @p096_l40
abbrev CircumferenceRatio := @p073_l30
abbrev AlgebraicInputs := @p073_l18
abbrev CircleConstructionReduction := @p073_l34_reduction

end
end Zorich.MathematicalAnalysis1.Chapter02
