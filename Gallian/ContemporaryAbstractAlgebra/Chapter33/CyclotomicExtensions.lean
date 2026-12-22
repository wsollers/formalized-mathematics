import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.InformationTheory.Hamming

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter33
open Polynomial IntermediateField
open scoped Cyclotomic Pointwise
variable {n : ℕ} {ζ : ℂ}

theorem p577_l04 [NeZero n] (h : IsPrimitiveRoot ζ n) (x : ℂ) (hx : x ^ n = 1) :
    ∃ i < n, ζ ^ i = x := h.eq_pow_of_pow_eq_one hx
abbrev AllRootsArePowers := @p577_l04

theorem p577_l08 [NeZero n] (h : IsPrimitiveRoot ζ n) :
    IsCyclotomicExtension {n} ℚ (adjoin ℚ {ζ}) :=
  (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin
    (n := n) (K := ℚ) (L := ℂ) (F := adjoin ℚ {ζ}) h).mpr rfl
abbrev PrimitiveRootGeneratesCyclotomicField := @p577_l08

theorem p577_l07 [NeZero n] (h : IsPrimitiveRoot ζ n) :
    IsSplittingField ℚ (adjoin ℚ {ζ}) (X ^ n - 1) := by
  letI := p577_l08 h
  infer_instance
abbrev RootsOfUnitySplittingField := @p577_l07

theorem p577_l11 (hn : 0 < n) (h : IsPrimitiveRoot ζ n) (i : ℕ) :
    IsPrimitiveRoot (ζ ^ i) n ↔ i.Coprime n := h.pow_iff_coprime hn i
abbrev CoprimePowersArePrimitive := @p577_l11

theorem p577_l17 (h : IsPrimitiveRoot ζ n) : (primitiveRoots n ℂ).card = n.totient :=
  h.card_primitiveRoots
abbrev PrimitiveRootCount := @p577_l17

abbrev p577_l22 (m : ℕ) := cyclotomic m ℚ
abbrev CyclotomicPolynomial := @p577_l22

theorem p577_l24 (hn : 0 < n) :
    (p577_l22 n).map (algebraMap ℚ ℂ) = ∏ z ∈ primitiveRoots n ℂ, (X - C z) := by
  rw [p577_l22, map_cyclotomic]
  exact cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp n hn.ne')
abbrev ProductOverPrimitiveRoots := @p577_l24

theorem p577_l26 (m : ℕ) : (p577_l22 m).Monic ∧ (p577_l22 m).natDegree = m.totient :=
  ⟨cyclotomic.monic m ℚ, natDegree_cyclotomic m ℚ⟩
abbrev MonicAndTotientDegree := @p577_l26

theorem example_33_1  :
    cyclotomic 1 ℚ = X - 1 ∧ cyclotomic 2 ℚ = X + 1 ∧
    cyclotomic 3 ℚ = X ^ 2 + X + 1 ∧ cyclotomic 4 ℚ = X ^ 2 + 1 := by
  refine ⟨cyclotomic_one _, cyclotomic_two _, cyclotomic_three _, ?_⟩
  simpa [Finset.sum_range_succ, add_comm] using
    (cyclotomic_prime_pow_eq_geom_sum (R := ℚ) (n := 1) Nat.prime_two)
abbrev FirstFourCyclotomicPolynomials := @example_33_1

theorem theorem_33_1 (hn : 0 < n) :
    (X ^ n - 1 : ℤ[X]) = ∏ d ∈ n.divisors, cyclotomic d ℤ :=
  (prod_cyclotomic_eq_X_pow_sub_one hn ℤ).symm
abbrev FactorIntoCyclotomicPolynomials := @theorem_33_1

theorem theorem_33_2 (m : ℕ) : ∃ f : ℤ[X], f.map (Int.castRingHom ℚ) = cyclotomic m ℚ :=
  ⟨cyclotomic m ℤ, map_cyclotomic_int m ℚ⟩
abbrev IntegerCoefficients := @theorem_33_2

theorem theorem_33_3 (hn : 0 < n) : Irreducible (cyclotomic n ℤ) := cyclotomic.irreducible hn
abbrev GaussIrreducibility := @theorem_33_3

theorem p580_l29 (hn : 0 < n) :
    (X ^ n - 1 : ℚ[X]) = ∏ d ∈ n.divisors, cyclotomic d ℚ ∧
    ∀ d ∈ n.divisors, Irreducible (cyclotomic d ℚ) :=
  ⟨(prod_cyclotomic_eq_X_pow_sub_one hn ℚ).symm,
    fun _ hd => cyclotomic.irreducible_rat (Nat.pos_of_mem_divisors hd)⟩
abbrev RationalIrreducibleFactorization := @p580_l29

theorem p580_l35  :
    (X ^ 6 - 1 : ℤ[X]) = (X - 1) * (X + 1) * (X ^ 2 + X + 1) * (X ^ 2 - X + 1) := by ring
abbrev SixthPowerFactorization := @p580_l35

theorem theorem_33_4 [NeZero n] (h : IsPrimitiveRoot ζ n) :
    Nonempty (Gal(adjoin ℚ {ζ}/ℚ) ≃* (ZMod n)ˣ) := by
  letI := p577_l08 h
  exact ⟨IsCyclotomicExtension.autEquivPow (adjoin ℚ {ζ}) (cyclotomic.irreducible_rat (NeZero.pos n))⟩
abbrev CyclotomicGaloisGroup := @theorem_33_4

theorem p581_l41 (z : ℂ) :
    adjoin ℚ {Complex.cos z} ≤ adjoin ℚ {Complex.exp (z * Complex.I)} := by
  let K := adjoin ℚ {Complex.exp (z * Complex.I)}
  have hx : Complex.exp (z * Complex.I) ∈ K := subset_adjoin ℚ _ (Set.mem_singleton _)
  have htwo : (2 : ℂ) ∈ K := by simpa using K.add_mem K.one_mem K.one_mem
  have he : Complex.cos z = (Complex.exp (z * Complex.I) + (Complex.exp (z * Complex.I))⁻¹) / 2 := by
    rw [eq_div_iff (by norm_num : (2 : ℂ) ≠ 0), mul_comm, Complex.two_cos, neg_mul, Complex.exp_neg]
  apply adjoin_le_iff.mpr
  apply Set.singleton_subset_iff.mpr
  rw [he]
  exact K.div_mem (K.add_mem hx (K.inv_mem hx)) htwo
abbrev CosineInCyclotomicField := @p581_l41

theorem p582_l10 (hn : 0 < n) (h : IsPrimitiveRoot ζ n) :
    Module.finrank ℚ (adjoin ℚ {ζ}) = n.totient := by
  have hint : IsIntegral ℚ ζ := (h.isIntegral hn).tower_top
  rw [IntermediateField.adjoin.finrank hint, ← cyclotomic_eq_minpoly_rat h hn, natDegree_cyclotomic]
abbrev CyclotomicDegree := @p582_l10

theorem exercise_33_2  :
    (X ^ 12 - 1 : ℤ[X]) = ∏ d ∈ (12 : ℕ).divisors, cyclotomic d ℤ ∧
    ∀ d ∈ (12 : ℕ).divisors, Irreducible (cyclotomic d ℤ) :=
  ⟨theorem_33_1 (by decide), fun _ hd => theorem_33_3 (Nat.pos_of_mem_divisors hd)⟩
abbrev TwelfthPowerIrreducibleFactorization := @exercise_33_2

theorem exercise_33_4 (hn : 1 < n) (h : IsPrimitiveRoot ζ n) : ∑ i ∈ Finset.range n, ζ ^ i = 0 :=
  h.geom_sum_eq_zero hn
abbrev RootsOfUnitySum := @exercise_33_4

theorem exercise_33_6 (h : IsPrimitiveRoot ζ 12) : minpoly ℚ (ζ ^ 4) = X ^ 2 + X + 1 := by
  have h₃ : IsPrimitiveRoot (ζ ^ 4) 3 := h.pow_of_dvd (p := 4) (by decide) (by decide)
  rw [← cyclotomic_eq_minpoly_rat h₃ (by decide), cyclotomic_three]
abbrev FourthPowerOfTwelfthRoot := @exercise_33_6

theorem exercise_33_8 (hn : 1 < n) :
    (∑ i ∈ Finset.range n, (X : ℤ[X]) ^ i) = ∏ d ∈ n.divisors.erase 1, cyclotomic d ℤ ∧
    ∀ d ∈ n.divisors.erase 1, Irreducible (cyclotomic d ℤ) :=
  ⟨(prod_cyclotomic_eq_geom_sum (by omega : 0 < n) ℤ).symm,
    fun _ hd => theorem_33_3 (Nat.pos_of_mem_divisors (Finset.mem_of_mem_erase hd))⟩
abbrev GeometricSumIrreducibleFactors := @exercise_33_8

theorem exercise_33_10 (hn : 1 < n) : (cyclotomic n ℤ).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℤ hn]
abbrev ConstantCoefficientOne := @exercise_33_10

theorem exercise_33_14 {p : ℕ} (hp : p.Prime) (k : ℕ) :
    cyclotomic (p ^ (k + 1)) ℤ = expand ℤ (p ^ k) (cyclotomic p ℤ) ∧
    cyclotomic 8 ℤ = X ^ 4 + 1 ∧ cyclotomic 27 ℤ = X ^ 18 + X ^ 9 + 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [cyclotomic_prime_pow_eq_geom_sum hp, cyclotomic_prime ℤ p]
    simp only [_root_.map_sum, _root_.map_pow, expand_X]
  · simpa [Finset.sum_range_succ, add_comm] using
      (cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 2) Nat.prime_two)
  · have h := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 2) Nat.prime_three
    change cyclotomic (3 ^ (2 + 1)) ℤ = _
    rw [h, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    ring
abbrev CyclotomicPrimePowers := @exercise_33_14

theorem exercise_33_17 {p : ℕ} (hp : p.Prime) (hpn : ¬p ∣ n) :
    expand ℤ p (cyclotomic n ℤ) = cyclotomic (p * n) ℤ * cyclotomic n ℤ := by
  rw [Nat.mul_comm p n]
  exact cyclotomic_expand_eq_cyclotomic_mul hp hpn ℤ
abbrev CoprimePrimeExpansion := @exercise_33_17

section Supplement
variable {G : Type*} [Group G]

theorem supplement_33_7 {p : ℕ} [Fact p.Prime] (H : Subgroup G) [H.Normal]
    [Finite (Sylow p H)] (K : Sylow p H) (hk : K.Normal) : ((K : Subgroup H).map H.subtype).Normal := by
  letI : (K : Subgroup H).Characteristic := K.characteristic_of_normal hk
  infer_instance
abbrev NormalSylowOfNormalSubgroup := @supplement_33_7

theorem supplement_33_9 (H K : Subgroup G) (h : H ≤ Subgroup.normalizer K) :
    ∃ L : Subgroup G, (L : Set G) = (H : Set G) * (K : Set G) :=
  ⟨H ⊔ K, Subgroup.coe_mul_of_left_le_normalizer_right H K h⟩
abbrev SubgroupProductUnderNormalizer := @supplement_33_9

theorem supplement_33_18 {F : Type*} [Field F] (C : Submodule F (Fin n → F)) :
    ∃ D : Submodule F (Fin n → F),
      (∀ v, v ∈ D ↔ ∀ u ∈ C, ∑ i, v i * u i = 0) ∧
      Module.finrank F D = n - Module.finrank F C := by
  let B := (1 : Matrix (Fin n) (Fin n) F).toBilin'
  have hB : B.Nondegenerate :=
    LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _ (by simp)
  refine ⟨B.orthogonal C, ?_, ?_⟩
  · intro v
    simp only [LinearMap.BilinForm.mem_orthogonal_iff, B, Matrix.toBilin'_apply', Matrix.one_mulVec,
      dotProduct, mul_comm]
  · simpa only [Module.finrank_pi, Fintype.card_fin] using LinearMap.BilinForm.finrank_orthogonal hB C
abbrev DualCodeDimension := @supplement_33_18

theorem supplement_33_22 (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    (h : ∀ u ∈ C, ∑ i, (1 : ZMod 2) * u i = 0) (v : Fin n → ZMod 2) (hv : v ∈ C) :
    Even (hammingNorm v) := by
  apply ZMod.natCast_eq_zero_iff_even.mp
  have hbit : ∀ x : ZMod 2, (if x ≠ 0 then (1 : ZMod 2) else 0) = x := by decide
  have hsum : (hammingNorm v : ZMod 2) = ∑ i, v i := by
    calc
      _ = ∑ _i ∈ Finset.univ.filter (fun i => v i ≠ 0), (1 : ZMod 2) := by simp [hammingNorm]
      _ = ∑ i, v i := by rw [Finset.sum_filter]; simp only [hbit]
  rw [hsum]
  simpa using h v hv
abbrev AllOnesInDualImpliesEvenWeight := @supplement_33_22

theorem supplement_33_20 (C : Submodule (ZMod 2) (Fin n → ZMod 2))
    (h : ∀ v ∈ C, ∀ u ∈ C, ∑ i, v i * u i = 0) (v : Fin n → ZMod 2) (hv : v ∈ C) :
    Even (hammingNorm v) := by
  have sq : ∀ x : ZMod 2, x * x = x := by decide
  refine supplement_33_22 C ?_ v hv
  intro u hu
  simpa only [sq, one_mul] using h u hu u hu
abbrev SelfOrthogonalCodeHasEvenWeight := @supplement_33_20

end Supplement

end Gallian.ContemporaryAbstractAlgebra.Chapter33
