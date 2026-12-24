import Zorich.MathematicalAnalysis1.Chapter05.LegendrePoles
import Zorich.MathematicalAnalysis1.Chapter05.Analytic

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Set Polynomial

namespace LegendreReduction.Canonical

variable {k : ℝ} {S : Set ℂ}

-- PDF 348:78–88. Split over ℂ by §5.5 Corollaries 1 and 4(a).
-- Counting the multiplicities is essential for the recurrence in (k).
theorem rational (modulus : k ∈ Ioo 0 1) (P Q : ℂ[X])
    (regular : ∀ z ∈ S, Q.eval z ≠ 0) :
    Canonical k S (fun z => P.eval z / Q.eval z) := by
  classical
  let roots := Q.roots.toFinset
  let order := fun a => rootMultiplicity a Q
  let factor := fun a => (X-C a : ℂ[X])
  let D := ∏ a ∈ roots, factor a ^ order a
  have product : Q = C Q.leadingCoeff * D := by
    simpa only [prod_multiset_root_eq_finset_root] using corollary_5_5_2_1 Q
  have safe (z) (hz : z ∈ S) : D.eval z ≠ 0 := by
    have nonzero := regular z hz
    rw [product,eval_mul] at nonzero
    exact right_ne_zero_of_mul nonzero
  have noPole (a) (ha : a ∈ roots) (z) (hz : z ∈ S) : z-a ≠ 0 := by
    apply sub_ne_zero.mpr
    intro same
    subst z
    exact regular _ hz (isRoot_of_mem_roots (Multiset.mem_toFinset.mp ha))
  have pairwise : Set.Pairwise (↑roots : Set ℂ) (fun a b => IsCoprime (factor a) (factor b)) :=
    fun _ _ _ _ different => isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr different).isUnit
  obtain ⟨quotient,R,proper,split⟩ := corollary_5_5_2_4_a (g := factor) (s := roots)
    P (fun a _ => monic_X_sub_C a) pairwise order
  let others := fun a => ∏ b ∈ roots.erase a, factor b ^ order b
  let term := fun a (j : Fin (order a)) z =>
    (R a j * factor a ^ j.val * others a).eval z / D.eval z
  have one (a) (ha : a ∈ roots) (j : Fin (order a)) : Canonical k S (term a j) := by
    have coefficient : R a j = C ((R a j).coeff 0) := by
      apply eq_C_of_natDegree_eq_zero
      by_cases zero : R a j = 0
      · simp [zero]
      have small := proper a ha j
      rw [degree_eq_natDegree zero,show (factor a).degree = 1 from degree_X_sub_C a] at small
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (by exact_mod_cast small))
    apply ((pole modulus (noPole a ha) (order a - j.val)).scale ((R a j).coeff 0)).congr
    intro z hz
    have denominator : factor a ^ order a * others a = D :=
      Finset.mul_prod_erase _ (fun b => factor b ^ order b) ha
    have full := congrArg (eval z) denominator
    rw [eval_mul,eval_pow,show (factor a).eval z = z-a by simp [factor]] at full
    unfold term
    rw [mul_one_div,div_eq_div_iff (pow_ne_zero _ (noPole a ha z hz)) (safe z hz),
      eval_mul,eval_mul,eval_pow,show (factor a).eval z = z-a by simp [factor],← full]
    have value : (R a j).eval z = (R a j).coeff 0 := by
      exact (congrArg (eval z) coefficient).trans eval_C
    rw [value,show (z-a)^order a = (z-a)^j.val*(z-a)^(order a-j.val) by
      rw [← pow_add,Nat.add_sub_of_le j.isLt.le]]
    ring
  have terms : Canonical k S (fun z => ∑ a ∈ roots, ∑ j, term a j z) :=
    sum roots (fun a z => ∑ j, term a j z) fun a ha =>
      sum Finset.univ (term a) fun j _ => one a ha j
  have normalized : Canonical k S (fun z => P.eval z / D.eval z) := by
    apply ((polynomial modulus quotient).add terms).congr
    intro z hz
    have decomposition : P = quotient * D +
        ∑ a ∈ roots, ∑ j, R a j * factor a ^ j.val * others a := split
    rw [decomposition,eval_add,eval_mul,add_div,mul_div_cancel_right₀ _ (safe z hz)]
    simp only [eval_finsetSum,Finset.sum_div,term]
  apply (normalized.scale Q.leadingCoeff⁻¹).congr
  intro z _
  rw [congrArg (eval z) product,eval_mul,eval_C]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end LegendreReduction.Canonical

-- In particular, all real multipliers admit this reduction. Taking
-- the real part recovers the given real integrand exactly.
theorem p348_l78 {k : ℝ} (modulus : k ∈ Ioo 0 1) (P Q : ℝ[X]) :
    let S := {z : ℂ | (Q.map Complex.ofRealHom).eval z ≠ 0}
    ∃ R : ℂ → ℂ, LegendreReduction.Canonical k S R ∧
      ∀ x : ℝ, Q.eval (x^2) ≠ 0 → (x:ℂ)^2 ∈ S ∧
        R ((x:ℂ)^2) = ((P.eval (x^2)/Q.eval (x^2) : ℝ) : ℂ) := by
  intro S
  refine ⟨_,LegendreReduction.Canonical.rational modulus (P.map Complex.ofRealHom)
    (Q.map Complex.ofRealHom) (fun _ hz => hz),?_⟩
  intro x away
  have evaluate (F : ℝ[X]) : (F.map Complex.ofRealHom).eval ((x:ℂ)^2) =
      ((F.eval (x^2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow]
    exact eval_map_apply (p := F) Complex.ofRealHom (x^2)
  exact ⟨(evaluate Q).trans_ne (Complex.ofReal_ne_zero.mpr away),
    by rw [evaluate,evaluate,Complex.ofReal_div]⟩

abbrev RationalLegendreKernels := @p348_l78

end
end Zorich.MathematicalAnalysis1.Chapter05
