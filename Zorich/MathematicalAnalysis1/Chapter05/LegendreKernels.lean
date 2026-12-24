import Zorich.MathematicalAnalysis1.Chapter05.ReductionProblems

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Real Set Polynomial

namespace LegendreReduction

-- PDF 348:66–88. A multiplier R stands for R(x²) dx / √P(x).
-- The third kind allows complex parameters so that §5.5 can
-- separate even the conjugate poles of a real denominator.
inductive Canonical (k : ℝ) (S : Set ℂ) : (ℂ → ℂ) → Prop where
  | first : Canonical k S (fun _ => 1)
  | second : Canonical k S (fun z => z)
  | third (h : ℂ) (regular : ∀ z ∈ S, 1+h*z ≠ 0) :
      Canonical k S (fun z => 1/(1+h*z))
  | elementary (R : ℂ → ℂ) (P Q : ℂ[X]) (regular : ∀ z ∈ S, Q.eval z ≠ 0)
      (rate : ∀ x : ℝ, 0 < ellipticPoly k x → (x : ℂ)^2 ∈ S →
        HasDerivAt (fun t : ℝ => ((t * p345_l05 k t : ℝ) : ℂ) *
          (P.eval ((t : ℂ)^2) / Q.eval ((t : ℂ)^2)))
          (R ((x : ℂ)^2) / (p345_l05 k x : ℂ)) x) : Canonical k S R
  | add {R U} (left : Canonical k S R) (right : Canonical k S U) :
      Canonical k S (fun z => R z + U z)
  | scale (c : ℂ) {R} (known : Canonical k S R) : Canonical k S (fun z => c * R z)
  | congr {R U} (known : Canonical k S R) (equal : ∀ z ∈ S, R z = U z) :
      Canonical k S U

namespace Canonical

variable {k : ℝ} {S : Set ℂ}

lemma constant (c : ℂ) : Canonical k S (fun _ => c) :=
  (first.scale c).congr fun _ _ => mul_one _

lemma sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (terms : ∀ i ∈ s, Canonical k S (f i)) :
    Canonical k S (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (constant (k := k) (S := S) 0)
  | @insert i s fresh previous =>
    simp only [Finset.sum_insert fresh]
    exact (terms i (Finset.mem_insert_self _ _)).add
      (previous fun j hj => terms j (Finset.mem_insert_of_mem hj))

-- Solve a recurrence for the term with the highest exponent
-- or pole order once the lower terms have been reduced.
lemma solve {R U V : ℂ → ℂ} {c : ℂ} (nonzero : c ≠ 0) (exactTerm : Canonical k S U)
    (lower : Canonical k S V) (identity : ∀ z ∈ S, U z = c * R z + V z) :
    Canonical k S R := by
  apply ((exactTerm.add (lower.scale (-1))).scale c⁻¹).congr
  intro z hz
  rw [identity z hz,neg_one_mul,add_neg_cancel_right,inv_mul_cancel_left₀ nonzero]

-- The real power recurrence of part (k) also works after
-- scalar extension. Its primitive is x√P(x) times (x²)ⁿ.
lemma powerRate (n : ℕ) : Canonical k S (fun z =>
    z^n*((2*n+1:ℂ)-(2*n+2:ℂ)*(1+(k:ℂ)^2)*z+(2*n+3:ℂ)*(k:ℂ)^2*z^2)) := by
  apply elementary _ (X^n) 1 (fun z _ => by simp)
  intro x positive _
  convert! (exercise_5_7_5_k_power n positive).ofReal_comp using 1
  · funext t
    simp only [eval_pow,eval_X,eval_one,div_one,pow_succ,
      Complex.ofReal_mul,Complex.ofReal_pow,pow_mul]
    ring
  push_cast
  rw [pow_mul]
  ring

lemma power (modulus : k ∈ Ioo 0 1) (n : ℕ) :
    Canonical k S (fun z => z^n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [pow_zero]; exact first
  | one => simp only [pow_one]; exact second
  | more n low next =>
    have large : (2*n+3:ℂ) ≠ 0 := by
      exact_mod_cast (show 2*n+3 ≠ 0 by omega)
    have leading := mul_ne_zero large (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr modulus.1.ne'))
    apply solve leading (powerRate n)
      ((low.scale (2*n+1)).add (next.scale (-(2*n+2)*(1+(k:ℂ)^2))))
    intro z _
    rw [pow_add z n 2,pow_succ z n]
    ring

lemma polynomial (modulus : k ∈ Ioo 0 1) (P : ℂ[X]) :
    Canonical k S (fun z => P.eval z) := by
  induction P using Polynomial.induction_on' with
  | add P Q left right =>
    simp only [eval_add]
    exact left.add right
  | monomial n c =>
    simp only [eval_monomial]
    exact (power modulus n).scale c

end Canonical
end LegendreReduction
end
end Zorich.MathematicalAnalysis1.Chapter05
