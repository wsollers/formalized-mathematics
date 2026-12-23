import Zorich.MathematicalAnalysis1.Chapter05.RationalIntegral

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Polynomial Real Set

namespace BinomialDifferentials

/-- A quotient of polynomials in the new variable x, with no new poles on S. -/
def RationalIn (x : ℝ → ℝ) (S : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ P Q : ℝ[X], ∀ t ∈ S, Q.eval (x t) ≠ 0 ∧ P.eval (x t) / Q.eval (x t) = f t

namespace RationalIn
variable {x f g : ℝ → ℝ} {S : Set ℝ}

lemma congr (F : RationalIn x S f) (same : ∀ t ∈ S, f t = g t) : RationalIn x S g := by
  obtain ⟨P, Q, h⟩ := F
  exact ⟨P, Q, fun t ht => ⟨(h t ht).1, (h t ht).2.trans (same t ht)⟩⟩

lemma const (a : ℝ) : RationalIn x S (fun _ => a) := ⟨C a, 1, by simp⟩

lemma variableRoot : RationalIn x S x := ⟨X, 1, by simp⟩

lemma add (F : RationalIn x S f) (G : RationalIn x S g) :
    RationalIn x S (fun t => f t + g t) := by
  obtain ⟨P, Q, left⟩ := F
  obtain ⟨R, D, right⟩ := G
  refine ⟨P*D+Q*R, Q*D, ?_⟩
  intro t ht
  obtain ⟨u, h⟩ := left t ht
  obtain ⟨v, k⟩ := right t ht
  dsimp only
  rw [eval_add, eval_mul, eval_mul, eval_mul, ← h, ← k]
  exact ⟨mul_ne_zero u v, (div_add_div _ _ u v).symm⟩

lemma sub (F : RationalIn x S f) (G : RationalIn x S g) :
    RationalIn x S (fun t => f t - g t) := by
  obtain ⟨P, Q, left⟩ := F
  obtain ⟨R, D, right⟩ := G
  refine ⟨P*D-Q*R, Q*D, ?_⟩
  intro t ht
  obtain ⟨u, h⟩ := left t ht
  obtain ⟨v, k⟩ := right t ht
  dsimp only
  rw [eval_sub, eval_mul, eval_mul, eval_mul, ← h, ← k]
  exact ⟨mul_ne_zero u v, (div_sub_div _ _ u v).symm⟩

lemma mul (F : RationalIn x S f) (G : RationalIn x S g) :
    RationalIn x S (fun t => f t * g t) := by
  obtain ⟨P, Q, left⟩ := F
  obtain ⟨R, D, right⟩ := G
  refine ⟨P*R, Q*D, ?_⟩
  intro t ht
  obtain ⟨u, h⟩ := left t ht
  obtain ⟨v, k⟩ := right t ht
  dsimp only
  rw [eval_mul, eval_mul, ← h, ← k]
  exact ⟨mul_ne_zero u v, (div_mul_div_comm _ _ _ _).symm⟩

lemma div (F : RationalIn x S f) (G : RationalIn x S g) (away : ∀ t ∈ S, g t ≠ 0) :
    RationalIn x S (fun t => f t / g t) := by
  obtain ⟨P, Q, left⟩ := F
  obtain ⟨R, D, right⟩ := G
  refine ⟨P*D, Q*R, ?_⟩
  intro t ht
  obtain ⟨u, h⟩ := left t ht
  obtain ⟨v, k⟩ := right t ht
  have regular : R.eval (x t) ≠ 0 := by
    intro zero
    exact away t ht (by rw [← k, zero, zero_div])
  dsimp only
  rw [eval_mul, eval_mul, ← h, ← k]
  refine ⟨mul_ne_zero u regular, ?_⟩
  field_simp

lemma power (F : RationalIn x S f) (n : ℕ) : RationalIn x S (fun t => f t ^ n) := by
  obtain ⟨P, Q, h⟩ := F
  refine ⟨P^n, Q^n, ?_⟩
  intro t ht
  dsimp only
  rw [eval_pow, eval_pow, ← (h t ht).2, div_pow]
  exact ⟨pow_ne_zero _ (h t ht).1, rfl⟩

lemma integralPower (F : RationalIn x S f) (away : ∀ t ∈ S, f t ≠ 0) (n : ℤ) :
    RationalIn x S (fun t => f t ^ n) := by
  cases n with
  | ofNat n => simpa using F.power n
  | negSucc n =>
    exact ((const 1).div (F.power (n+1))
      (fun t ht => pow_ne_zero _ (away t ht))).congr (fun _ _ => by simp [zpow_negSucc])

lemma integer (F : RationalIn x S f) (positive : ∀ t ∈ S, 0 < f t)
    (p : ℚ) (h : ∃ n : ℤ, p = n) : RationalIn x S (fun t => f t ^ (p : ℝ)) := by
  obtain ⟨n, rfl⟩ := h
  exact (F.integralPower (fun t ht => (positive t ht).ne') n).congr
    (fun t _ => by push_cast; rw [rpow_intCast])

end RationalIn

/-- Clear the denominator of the exponent p by taking its denominator-th root. -/
def root (g : ℝ → ℝ) (p : ℚ) (t : ℝ) := g t ^ (1 / (p.den : ℝ))

variable {S : Set ℝ} {g : ℝ → ℝ}

lemma base (positive : ∀ t ∈ S, 0 < g t) (p : ℚ) : RationalIn (root g p) S g := by
  apply (RationalIn.variableRoot.power p.den).congr
  intro t ht
  have nonzero : (p.den : ℝ) ≠ 0 := by exact_mod_cast p.den_ne_zero
  rw [root, ← rpow_natCast, ← rpow_mul (positive t ht).le, div_mul_cancel₀ _ nonzero, rpow_one]

lemma radical (positive : ∀ t ∈ S, 0 < g t) (p : ℚ) :
    RationalIn (root g p) S (fun t => g t ^ (p : ℝ)) := by
  have away (t) (ht : t ∈ S) : root g p t ≠ 0 := (rpow_pos_of_pos (positive t ht) _).ne'
  apply (RationalIn.variableRoot.integralPower away p.num).congr
  intro t ht
  rw [root, ← rpow_intCast, ← rpow_mul (positive t ht).le, Rat.cast_def]
  congr 1
  ring

/-- The primitive is a rational function plus a finite linear combination of
logarithms and arctangents, all evaluated in a root of a linear fraction. -/
def Elementary (S : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (a b c d : ℝ) (p : ℚ) (A D : ℝ[X]) (L : ℝ → ℝ) (U : Set ℝ),
    let x := root (fun t => (a+b*t)/(c+d*t)) p
    RealFractions.LogArctan U L ∧ ∀ t ∈ S, x t ∈ U ∧ D.eval (x t) ≠ 0 ∧
      HasDerivAt (fun s => A.eval (x s) / D.eval (x s) + L (x s)) (f t) t

open RationalIn

lemma integrate {f rate : ℝ → ℝ} (p : ℚ)
    (fraction : ∃ a b c d : ℝ, g = fun t => (a+b*t)/(c+d*t))
    (positive : ∀ t ∈ S, 0 < g t)
    (rateFormula : ∀ t ∈ S, HasDerivAt g (rate t) t ∧ rate t ≠ 0)
    (rationalRate : RationalIn (root g p) S rate)
    (integrand : RationalIn (root g p) S f) : Elementary S f := by
  let x := root g p
  let v := fun t => rate t * (1/(p.den : ℝ)) * (x t / g t)
  have nonzero : (p.den : ℝ) ≠ 0 := by exact_mod_cast p.den_ne_zero
  have speed (t) (ht : t ∈ S) : HasDerivAt x (v t) t ∧ v t ≠ 0 := by
    obtain ⟨h, away⟩ := rateFormula t ht
    have regular := (positive t ht).ne'
    have derivative := h.rpow_const (p := 1/(p.den : ℝ)) (.inl regular)
    rw [rpow_sub_one regular] at derivative
    exact ⟨derivative, mul_ne_zero (mul_ne_zero away (one_div_ne_zero nonzero))
      (div_ne_zero (rpow_pos_of_pos (positive t ht) _).ne' regular)⟩
  have rationalSpeed : RationalIn x S v :=
    (rationalRate.mul (const _)).mul (variableRoot.div (base positive p)
      (fun t ht => (positive t ht).ne'))
  obtain ⟨P, Q, transformed⟩ := integrand.div rationalSpeed (fun t ht => (speed t ht).2)
  obtain ⟨a,b,c,d,equation⟩ := fraction
  rcases S.eq_empty_or_nonempty with empty | ⟨t₀,h₀⟩
  · exact ⟨a,b,c,d,p,0,1,_,∅,RealFractions.LogArctan.zero,by simp [empty]⟩
  have denominator : Q ≠ 0 := by
    intro zero
    exact (transformed t₀ h₀).1 (by simp [zero])
  obtain ⟨regular, A, L, form, primitive, _⟩ := proposition_5_7_2 P Q denominator
  let F := RealFractions.factor Q denominator
  let D := ∏ g ∈ F.bases, g ^ (F.order g - 1)
  refine ⟨a,b,c,d,p,A,D,L,{u | Q.eval u ≠ 0},?_⟩
  rw [← equation]
  refine ⟨form, ?_⟩
  intro t ht
  obtain ⟨inside, identity⟩ := transformed t ht
  obtain ⟨derivative, moving⟩ := speed t ht
  have composed := (primitive (x t) inside).comp t derivative
  change P.eval (x t) / Q.eval (x t) = f t / v t at identity
  rw [identity, div_mul_cancel₀ _ moving] at composed
  exact ⟨inside, regular (x t) inside, composed⟩

lemma coordinate {f : ℝ → ℝ} (p : ℚ) (positive : ∀ t ∈ S, 0 < t)
    (integrand : RationalIn (root (fun t => t) p) S f) : Elementary S f := by
  exact integrate (rate := fun _ => 1) p ⟨0,1,1,0,by simp⟩ positive
    (fun t _ => ⟨hasDerivAt_id' t, one_ne_zero⟩) (const _) integrand

end BinomialDifferentials

open BinomialDifferentials

-- 347:53-56 correction BinomialPrimitive | All three sufficient conditions on the positive real branch.
theorem exercise_5_7_4_b_corrected (a b : ℝ) (p q : ℚ)
    (integral : (∃ n : ℤ, p = n) ∨ (∃ n : ℤ, q = n) ∨ (∃ n : ℤ, p + q = n)) :
    Elementary {t | 0 < t ∧ 0 < a + b*t} (fun t => (a+b*t)^(p : ℝ)*t^(q : ℝ)) := by
  let S := {t | 0 < t ∧ 0 < a + b*t}
  have positive (t) (ht : t ∈ S) : 0 < t := ht.1
  have affine (t) (ht : t ∈ S) : 0 < a + b*t := ht.2
  -- A constant binomial, or a single monomial, needs only a root of t.
  by_cases zero : b = 0
  · apply coordinate q positive
    exact ((RationalIn.const (a ^ (p : ℝ))).mul (radical positive q)).congr
      (fun _ _ => by simp [zero])
  by_cases intercept : a = 0
  · apply coordinate (p+q) positive
    apply ((RationalIn.const (b ^ (p : ℝ))).mul (radical positive (p+q))).congr
    intro t ht
    have product := affine t ht
    rw [intercept, zero_add] at product
    have factor := pos_of_mul_pos_left product (positive t ht).le
    rw [intercept, zero_add, mul_rpow factor.le (positive t ht).le, Rat.cast_add,
      rpow_add (positive t ht), mul_assoc]
  rcases integral with first | second | combined
  · -- If p is integral use xⁿ = t, where n is the denominator of q.
    apply coordinate q positive
    have linear := (RationalIn.const a).add ((RationalIn.const b).mul (base positive q))
    exact (linear.integer affine p first).mul (radical positive q)
  · -- If q is integral use xⁿ = a + bt, so t = (xⁿ - a)/b.
    let g := fun t => a + b*t
    have regular (t) (ht : t ∈ S) : 0 < g t := affine t ht
    have inverse : RationalIn (root g p) S (fun t => t) := by
      apply (((base regular p).sub (RationalIn.const a)).div
        (RationalIn.const b) (fun _ _ => zero)).congr
      intro t _
      dsimp [g]
      field_simp
      ring
    have derivative (t) (_ : t ∈ S) : HasDerivAt g b t ∧ b ≠ 0 := by
      exact ⟨by simpa [g] using ((hasDerivAt_id' t).const_mul b).const_add a, zero⟩
    exact integrate (rate := fun _ => b) p ⟨a,b,1,0,by simp [g]⟩ regular derivative
      (RationalIn.const b) ((radical regular p).mul (inverse.integer positive q second))
  · -- If p+q is integral use xⁿ = (a + bt)/t, so t = a/(xⁿ - b).
    let g := fun t => (a + b*t)/t
    have regular (t) (ht : t ∈ S) : 0 < g t := div_pos (affine t ht) (positive t ht)
    have difference (t) (ht : t ∈ S) : g t - b = a/t := by
      have nonzero := (positive t ht).ne'
      unfold g
      field_simp
      ring
    have inverse : RationalIn (root g p) S (fun t => t) := by
      have away (t) (ht : t ∈ S) : g t - b ≠ 0 := by
        rw [difference t ht]
        exact div_ne_zero intercept (positive t ht).ne'
      apply ((RationalIn.const a).div ((base regular p).sub (RationalIn.const b)) away).congr
      intro t ht
      rw [difference t ht]
      field_simp
    have derivative (t) (ht : t ∈ S) : HasDerivAt g (-a/t^2) t ∧ -a/t^2 ≠ 0 := by
      have nonzero := (positive t ht).ne'
      refine ⟨?_, div_ne_zero (neg_ne_zero.mpr intercept) (pow_ne_zero _ nonzero)⟩
      convert! (((hasDerivAt_id' t).const_mul b).const_add a).fun_div
        (hasDerivAt_id' t) nonzero using 1
      ring
    apply integrate (rate := fun t => -a/t^2) p ⟨a,b,0,1,by simp [g]⟩ regular derivative
      ((RationalIn.const (-a)).div (inverse.power 2)
        (fun t ht => pow_ne_zero _ (positive t ht).ne'))
    apply ((radical regular p).mul (inverse.integer positive (p+q) combined)).congr
    intro t ht
    dsimp [g]
    rw [div_rpow (affine t ht).le (positive t ht).le, Rat.cast_add, rpow_add (positive t ht),
      ← mul_assoc, div_mul_cancel₀ _ (rpow_pos_of_pos (positive t ht) _).ne']

abbrev BinomialPrimitive := @exercise_5_7_4_b_corrected

end
end Zorich.MathematicalAnalysis1.Chapter05
