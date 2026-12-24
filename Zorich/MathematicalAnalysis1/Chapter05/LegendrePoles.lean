import Zorich.MathematicalAnalysis1.Chapter05.LegendreKernels

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Set Polynomial

namespace LegendreReduction

-- Write T(z) = z(1-z)(1-k²z) and z = x². These are the
-- coefficients of T, expanded about a pole a.
def cubic (k : ℝ) (z : ℂ) := z*(1-z)*(1-(k:ℂ)^2*z)
def slope (k : ℝ) (z : ℂ) := 1 - 2*(1+(k:ℂ)^2)*z + 3*(k:ℂ)^2*z^2
def quadratic (k : ℝ) (a : ℂ) := 3*(k:ℂ)^2*a - (1+(k:ℂ)^2)

variable {k : ℝ} {S : Set ℂ} {a : ℂ}

-- The numerator obtained by differentiating x√P(x)/(x²-a)ᵐ.
def numerator (k : ℝ) (a : ℂ) (m : ℕ) (z : ℂ) :=
  slope k z * (z-a) - 2*m*cubic k z

lemma expand (k : ℝ) (a z : ℂ) (m : ℕ) :
    numerator k a m z = -2*m*cubic k a +
      (1-2*m)*slope k a*(z-a) + (2-2*m)*quadratic k a*(z-a)^2 +
      (3-2*m)*(k:ℂ)^2*(z-a)^3 := by
  unfold numerator slope cubic quadratic
  ring

private lemma simple (modulus : k ∈ Ioo 0 1) (root : cubic k a = 0) :
    slope k a ≠ 0 := by
  have small : (k:ℂ)^2 ≠ 1 := by
    exact_mod_cast (show k^2 ≠ 1 by nlinarith [modulus.1,modulus.2])
  unfold cubic at root
  unfold slope
  rcases mul_eq_zero.mp root with zero | inverse
  · rcases mul_eq_zero.mp zero with rfl | one
    · norm_num
    rw [← sub_eq_zero.mp one]
    intro equal
    apply small
    linear_combination equal
  intro equal
  apply small
  linear_combination -(k:ℂ)^2 * equal - (3*(k:ℂ)^2*a + 1 - 2*(k:ℂ)^2) * inverse

private lemma poleDerivative {x : ℝ} (n : ℕ) (positive : 0 < ellipticPoly k x)
    (safe : (x:ℂ)^2-a ≠ 0) :
    HasDerivAt (fun t : ℝ => ((t * p345_l05 k t : ℝ) : ℂ) / ((t:ℂ)^2-a)^(n+1))
      (numerator k a (n+1) ((x:ℂ)^2) / ((x:ℂ)^2-a)^(n+2) / (p345_l05 k x : ℂ)) x := by
  have radical : (p345_l05 k x : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sqrt_pos.mpr positive).ne'
  have square : (p345_l05 k x : ℂ)^2 = (1-(x:ℂ)^2)*(1-(k:ℂ)^2*(x:ℂ)^2) := by
    exact_mod_cast (show p345_l05 k x ^ 2 = (1-x^2)*(1-k^2*x^2) from sq_sqrt positive.le)
  have top : HasDerivAt (fun t : ℝ => ((t * p345_l05 k t : ℝ) : ℂ))
      (slope k ((x:ℂ)^2)/(p345_l05 k x : ℂ)) x := by
    convert! (exercise_5_7_5_k_power 0 positive).ofReal_comp using 1
    · funext t
      simp
    unfold slope
    push_cast
    ring
  have bottom : HasDerivAt (fun t : ℝ => (t:ℂ)^2-a) (2*(x:ℂ)) x := by
    simpa using ((hasDerivAt_pow 2 x).ofReal_comp.sub_const a)
  convert! top.fun_div (bottom.pow (n+1)) (pow_ne_zero _ safe) using 1
  simp only [Pi.pow_apply,Nat.add_sub_cancel,Nat.cast_succ,Complex.ofReal_mul,
    numerator,cubic,pow_succ ((x:ℂ)^2-a)]
  field_simp
  ring_nf
  rw [square]
  ring

namespace Canonical

lemma poleRate (n : ℕ) (safe : ∀ z ∈ S, z-a ≠ 0) :
    Canonical k S (fun z => numerator k a (n+1) z / (z-a)^(n+2)) := by
  apply elementary _ 1 ((X-C a)^(n+1))
  · intro z hz
    rw [eval_pow,eval_sub,eval_X,eval_C]
    exact pow_ne_zero _ (safe z hz)
  intro x positive hx
  simpa only [eval_one,eval_pow,eval_sub,eval_X,eval_C,mul_one_div] using
    poleDerivative n positive (safe _ hx)

-- Cancel as many factors as possible before using induction.
-- This also handles the polynomial terms at small pole orders.
private lemma lowerOrder {d : ℕ} (modulus : k ∈ Ioo 0 1) (safe : ∀ z ∈ S, z-a ≠ 0)
    (smaller : ∀ m < d, Canonical k S (fun z => 1/(z-a)^m)) (j : ℕ) (positive : 0 < j) :
    Canonical k S (fun z => (z-a)^j/(z-a)^d) := by
  rcases le_or_gt d j with polynomialPart | fraction
  · apply (polynomial modulus ((X-C a)^(j-d))).congr
    intro z hz
    rw [eval_pow,eval_sub,eval_X,eval_C,pow_sub₀ _ (safe z hz) polynomialPart,div_eq_mul_inv]
  apply (smaller (d-j) (by omega)).congr
  intro z hz
  rw [one_div,← inv_pow,inv_pow_sub₀ (safe z hz) fraction.le,div_eq_mul_inv,mul_comm]

lemma pole (modulus : k ∈ Ioo 0 1) (safe : ∀ z ∈ S, z-a ≠ 0) (d : ℕ) :
    Canonical k S (fun z => 1/(z-a)^d) := by
  induction d using Nat.strong_induction_on with
  | h d smaller =>
    have rest := lowerOrder modulus safe smaller
    cases d with
    | zero => simpa using (first (k := k) (S := S))
    | succ n =>
      by_cases branch : cubic k a = 0
      · -- At 0, 1 and 1/k² the constant vanishes. Cancel one
        -- factor exactly as in the exceptional recurrence of (k).
        let d : ℂ := ↑(n+1 : ℕ)
        have odd : 1-2*d ≠ 0 := by
          apply sub_ne_zero.mpr
          unfold d
          exact_mod_cast (show 1 ≠ 2*(n+1) by omega)
        have leading := mul_ne_zero odd (simple modulus branch)
        apply solve leading (poleRate n safe)
          (((rest 1 one_pos).scale ((2-2*d)*quadratic k a)).add
            ((rest 2 (by decide)).scale ((3-2*d)*(k:ℂ)^2)))
        intro z hz
        rw [expand,branch,pow_succ (z-a) (n+1)]
        have away := safe z hz
        unfold d
        field_simp
        ring
      cases n with
      | zero =>
        -- A simple nonbranch pole is the third kind, h = -1/a.
        have nonzero : a ≠ 0 := by
          intro zero
          exact branch (by simp [cubic,zero])
        have regular (z) (hz : z ∈ S) : 1 + (-1/a)*z ≠ 0 := by
          intro equal
          apply safe z hz
          field_simp at equal
          linear_combination -equal
        apply ((third (-1/a) regular).scale (-1/a)).congr
        intro z hz
        have away := safe z hz
        have usable := regular z hz
        rw [pow_one,mul_one_div,div_eq_div_iff usable away]
        field_simp
        ring
      | succ m =>
        -- For every other pole the nonzero constant lowers the
        -- order. This includes both members of a conjugate pair.
        let d : ℂ := ↑(m+1 : ℕ)
        have nonzero : d ≠ 0 := by
          unfold d
          exact_mod_cast m.succ_ne_zero
        have leading := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) nonzero) branch
        apply solve leading (poleRate m safe)
          ((((rest 1 one_pos).scale ((1-2*d)*slope k a)).add
            ((rest 2 (by decide)).scale ((2-2*d)*quadratic k a))).add
            ((rest 3 (by decide)).scale ((3-2*d)*(k:ℂ)^2)))
        intro z _
        rw [expand]
        unfold d
        ring

end Canonical
end LegendreReduction
end
end Zorich.MathematicalAnalysis1.Chapter05
