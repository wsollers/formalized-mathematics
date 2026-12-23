import Zorich.MathematicalAnalysis1.Chapter05.Analytic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Polynomial UniqueFactorizationMonoid

namespace RealFractions

/-- Group equal monic irreducibles and retain the scalar separately. -/
structure Factors (Q : ℝ[X]) where
  bases : Finset ℝ[X]
  order : ℝ[X] → ℕ
  positive : ∀ g ∈ bases, 0 < order g
  monic : ∀ g ∈ bases, g.Monic
  irreducible : ∀ g ∈ bases, Irreducible g
  product : C Q.leadingCoeff * (∏ g ∈ bases, g ^ order g) = Q

variable {Q : ℝ[X]}

def factor (Q : ℝ[X]) (nonzero : Q ≠ 0) : Factors Q where
  bases := (normalizedFactors Q).toFinset
  order := fun g => (normalizedFactors Q).count g
  positive _ member := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp member)
  monic _ member :=
    ((Polynomial.mem_normalizedFactors_iff nonzero).mp (Multiset.mem_toFinset.mp member)).2.1
  irreducible _ member :=
    ((Polynomial.mem_normalizedFactors_iff nonzero).mp (Multiset.mem_toFinset.mp member)).1
  product := by
    rw [← Finset.prod_multiset_count, leadingCoeff_mul_prod_normalizedFactors]

namespace Factors

variable (F : Factors Q)

lemma pairwise : Set.Pairwise (↑F.bases : Set ℝ[X]) IsCoprime := by
  intro g hg h hh different
  apply (F.irreducible g hg).coprime_iff_not_dvd.mpr
  intro divides
  exact different (eq_of_monic_of_associated (F.monic g hg) (F.monic h hh)
    ((F.irreducible g hg).associated_of_dvd (F.irreducible h hh) divides))

/-- j ranges from 0 to m−1. Its fraction has denominator g^(m−j). -/
abbrev Numerators := (g : ℝ[X]) → Fin (F.order g) → ℝ[X]

def Proper (R : F.Numerators) := ∀ g ∈ F.bases, ∀ j, (R g j).degree < g.degree

def denominator := ∏ g ∈ F.bases, g ^ F.order g

def otherFactors (g : ℝ[X]) := ∏ h ∈ F.bases.erase g, h ^ F.order h

def remainder (R : F.Numerators) :=
  ∑ g ∈ F.bases, ∑ j, R g j * g ^ j.val * F.otherFactors g

def Cleared (P quotient : ℝ[X]) (R : F.Numerators) :=
  P * C Q.leadingCoeff⁻¹ = quotient * F.denominator + F.remainder R

-- Write out the two real numerator types in (5.173). The constant and
-- linear coefficients can be read off from the unique polynomials.
lemma shapes {R : F.Numerators} (proper : F.Proper R) (g : ℝ[X]) (member : g ∈ F.bases) :
    (g = X - C (-g.coeff 0) ∧ ∀ j, R g j = C ((R g j).coeff 0)) ∨
    (g = X^2 + C (g.coeff 1) * X + C (g.coeff 0) ∧ (∀ x, g.eval x ≠ 0) ∧
      ∀ j, R g j = C ((R g j).coeff 1) * X + C ((R g j).coeff 0)) := by
  have monic := F.monic g member
  have irreducible := F.irreducible g member
  have leading : g.coeff g.natDegree = 1 := monic.leadingCoeff
  have smaller (j) : (R g j).natDegree < g.natDegree := by
    by_cases zero : R g j = 0
    · rw [zero, natDegree_zero]
      exact natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible irreducible)
    apply (natDegree_lt_iff_degree_lt zero).mpr
    rw [← degree_eq_natDegree monic.ne_zero]
    exact proper g member j
  rcases corollary_5_5_2_2 irreducible with linear | quadratic
  · left
    rw [linear] at leading
    constructor
    · have expansion := g.as_sum_range_C_mul_X_pow
      rw [linear] at expansion
      simpa [Finset.sum_range_succ, leading, add_comm] using expansion
    intro j
    have degree := smaller j
    rw [linear] at degree
    exact eq_C_of_natDegree_eq_zero (by omega)
  right
  rw [quadratic] at leading
  refine ⟨?_, fun x => irreducible.not_isRoot_of_natDegree_ne_one (by omega), ?_⟩
  · have expansion := g.as_sum_range_C_mul_X_pow
    rw [quadratic] at expansion
    simp [Finset.sum_range_succ, leading] at expansion
    linear_combination expansion
  intro j
  apply eq_X_add_C_of_degree_le_one
  have degree := smaller j
  rw [quadratic] at degree
  exact degree_le_of_natDegree_le (show (R g j).natDegree ≤ (1:ℕ) from Nat.le_of_lt_succ degree)

private lemma fullProduct (g : ℝ[X]) (member : g ∈ F.bases) :
    g ^ F.order g * F.otherFactors g = F.denominator := by
  exact Finset.mul_prod_erase F.bases (fun h => h ^ F.order h) member

private lemma smallerRemainder {R : F.Numerators} (proper : F.Proper R) :
    (F.remainder R).degree < F.denominator.degree := by
  have nonzero : F.denominator ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun g hg => pow_ne_zero _ (F.monic g hg).ne_zero)
  have above := bot_lt_iff_ne_bot.mpr (degree_ne_bot.mpr nonzero)
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff above).mpr fun g hg => ?_)
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff above).mpr fun j _ => ?_)
  have other : F.otherFactors g ≠ 0 :=
    right_ne_zero_of_mul (show g ^ F.order g * F.otherFactors g ≠ 0 by
      rw [F.fullProduct g hg]; exact nonzero)
  rw [← F.fullProduct g hg, degree_mul, degree_mul (p := g ^ F.order g), add_comm,
    add_comm (degree (g ^ F.order g)), WithBot.add_lt_add_iff_left (degree_ne_bot.mpr other)]
  have monic := F.monic g hg
  have small : (R g j * g ^ j.val).degree < (g ^ (j.val + 1)).degree := by
    rw [pow_succ, mul_comm (R g j), degree_mul, degree_mul,
      WithBot.add_lt_add_iff_left (degree_ne_bot.mpr (monic.pow _).ne_zero)]
    exact proper g hg j
  exact small.trans_le (degree_le_of_dvd (pow_dvd_pow g j.isLt) (monic.pow _).ne_zero)

-- Recover the polynomial part by comparing remainders of degree
-- less than Q. This also covers a constant denominator.
private lemma quotient_eq {P quotient : ℝ[X]} (nonzero : Q ≠ 0)
    {R : F.Numerators} (proper : F.Proper R) (cleared : F.Cleared P quotient R) :
    quotient = P / Q := by
  have scalar := leadingCoeff_ne_zero.mpr nonzero
  have product : C Q.leadingCoeff * F.denominator = Q := F.product
  have split : P = quotient * Q + C Q.leadingCoeff * F.remainder R := by
    have cancel : C Q.leadingCoeff * C Q.leadingCoeff⁻¹ = (1 : ℝ[X]) := by
      rw [← map_mul, mul_inv_cancel₀ scalar, map_one]
    unfold Cleared at cleared
    linear_combination C Q.leadingCoeff * cleared - P * cancel + quotient * product
  have difference : (quotient - P / Q) * Q = P % Q - C Q.leadingCoeff * F.remainder R := by
    linear_combination -EuclideanDomain.div_add_mod P Q - split
  have small : (P % Q - C Q.leadingCoeff * F.remainder R).degree < Q.degree := by
    refine (degree_sub_le _ _).trans_lt (max_lt (degree_mod_lt _ nonzero) ?_)
    rw [degree_C_mul scalar]
    have equal := congrArg degree product
    rw [degree_C_mul scalar] at equal
    exact (F.smallerRemainder proper).trans_eq equal
  have zero := eq_zero_of_dvd_of_degree_lt
    (show Q ∣ P % Q - C Q.leadingCoeff * F.remainder R by
      rw [← difference]; exact dvd_mul_left _ _) small
  rw [zero] at difference
  exact sub_eq_zero.mp ((mul_eq_zero.mp difference).resolve_right nonzero)

/-- The common indexing represents both sums in (5.173). -/
def Expansion (P quotient : ℝ[X]) (R : F.Numerators) :=
  ∀ x : ℝ, Q.eval x ≠ 0 → P.eval x / Q.eval x =
    quotient.eval x + ∑ g ∈ F.bases, ∑ j : Fin (F.order g),
      (R g j).eval x / g.eval x ^ (F.order g - j.val)

private lemma term (R : F.Numerators) (x : ℝ) (away : F.denominator.eval x ≠ 0)
    (g : ℝ[X]) (member : g ∈ F.bases) (j : Fin (F.order g)) :
    (R g j * g ^ j.val * F.otherFactors g).eval x / F.denominator.eval x =
      (R g j).eval x / g.eval x ^ (F.order g - j.val) := by
  have product := congrArg (eval x) (F.fullProduct g member)
  rw [eval_mul, eval_pow] at product
  have nonzero : g.eval x ≠ 0 := by
    intro root
    rw [root, zero_pow (F.positive g member).ne', zero_mul] at product
    exact away product.symm
  rw [div_eq_div_iff away (pow_ne_zero _ nonzero), eval_mul, eval_mul, eval_pow, ← product]
  calc
    _ = (R g j).eval x * (g.eval x ^ j.val * g.eval x ^ (F.order g - j.val)) *
        (F.otherFactors g).eval x := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le j.isLt.le, mul_assoc]

lemma cleared_iff (P quotient : ℝ[X]) (nonzero : Q ≠ 0) (R : F.Numerators) :
    F.Cleared P quotient R ↔ F.Expansion P quotient R := by
  have scalar := leadingCoeff_ne_zero.mpr nonzero
  have atPoint (x : ℝ) (away : Q.eval x ≠ 0) :
      (P * C Q.leadingCoeff⁻¹).eval x =
        (quotient * F.denominator + F.remainder R).eval x ↔
      P.eval x / Q.eval x =
        quotient.eval x + ∑ g ∈ F.bases, ∑ j : Fin (F.order g),
          (R g j).eval x / g.eval x ^ (F.order g - j.val) := by
    have product := congrArg (eval x) F.product
    change (C Q.leadingCoeff * F.denominator).eval x = Q.eval x at product
    rw [eval_mul, eval_C] at product
    have regular : F.denominator.eval x ≠ 0 :=
      right_ne_zero_of_mul (show Q.leadingCoeff * F.denominator.eval x ≠ 0 by rwa [product])
    have terms : (F.remainder R).eval x / F.denominator.eval x =
        ∑ g ∈ F.bases, ∑ j : Fin (F.order g),
          (R g j).eval x / g.eval x ^ (F.order g - j.val) := by
      rw [remainder, eval_finsetSum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro g hg
      rw [eval_finsetSum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => F.term R x regular g hg j
    rw [← terms, ← product, eval_mul, eval_C, eval_add, eval_mul,
      ← div_left_inj' regular, add_div, mul_div_cancel_right₀ _ regular, div_mul_eq_div_div]
    simp only [div_eq_mul_inv]
  constructor
  · exact fun cleared x away => (atPoint x away).mp (congrArg (eval x) cleared)
  intro expansion
  apply eq_of_infinite_eval_eq
  exact (finite_setOf_isRoot nonzero).infinite_compl.mono fun x away =>
    (atPoint x away).mpr (expansion x away)

end Factors
end RealFractions

open RealFractions

-- 335:35-81 claim RealRationalExpansion | Formula (5.173) with arbitrary leading scalar and uniqueness off the poles.
theorem p335_l35 (P Q : ℝ[X]) (nonzero : Q ≠ 0) :
    let F := factor Q nonzero
    (P / Q = 0 ↔ P.degree < Q.degree) ∧
    ∃ R : F.Numerators, F.Proper R ∧ F.Expansion P (P / Q) R ∧
      (∀ g ∈ F.bases,
        (g = X - C (-g.coeff 0) ∧ ∀ j, R g j = C ((R g j).coeff 0)) ∨
        (g = X^2 + C (g.coeff 1) * X + C (g.coeff 0) ∧ (∀ x, g.eval x ≠ 0) ∧
          ∀ j, R g j = C ((R g j).coeff 1) * X + C ((R g j).coeff 0))) ∧
      ∀ (T : ℝ[X]) (S : F.Numerators), F.Proper S → F.Expansion P T S →
        T = P / Q ∧ ∀ g ∈ F.bases, S g = R g := by
  intro F
  -- Apply the real (5.135) after division by the leading coefficient.
  obtain ⟨quotient, R, proper, cleared⟩ := corollary_5_5_2_4_b
    (g := fun g => g) (s := F.bases) (P * C Q.leadingCoeff⁻¹) F.monic F.pairwise F.order
  change F.Proper R at proper
  change F.Cleared P quotient R at cleared
  have polynomialPart := F.quotient_eq nonzero proper cleared
  subst quotient
  refine ⟨Polynomial.div_eq_zero_iff nonzero, R, proper,
    (F.cleared_iff _ _ nonzero _).mp cleared, F.shapes proper, ?_⟩
  intro T S small expansion
  have other := (F.cleared_iff _ _ nonzero _).mpr expansion
  unfold Factors.Cleared at cleared other
  exact p305_l38 (g := fun g => g) (s := F.bases) (n := F.order) F.monic F.pairwise
    small proper (other.symm.trans cleared)

abbrev RealRationalExpansion := @p335_l35

end
end Zorich.MathematicalAnalysis1.Chapter05
