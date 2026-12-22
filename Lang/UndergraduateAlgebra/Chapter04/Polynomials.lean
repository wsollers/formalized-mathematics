import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.IntegralDomain
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Ring

noncomputable section

namespace Lang.UndergraduateAlgebra.Chapter04

open Polynomial
variable {K : Type*} [Field K]

theorem theorem_1_1 {f : K[X]} (hf : f ≠ 0) : (f.roots.card : WithBot ℕ) ≤ f.degree := card_roots hf
abbrev NumberOfRoots := @theorem_1_1

theorem corollary_1_3 [Infinite K] {f g : K[X]} (h : ∀ a, f.eval a = g.eval a) : f = g := by
  apply eq_of_infinite_eval_eq
  exact Set.infinite_univ.mono (fun x _ => h x)
abbrev InfiniteFieldDetermination := @corollary_1_3

theorem theorem_1_4 (f g : K[X]) : (f * g).degree = f.degree + g.degree := Polynomial.degree_mul
abbrev DegreeOfProduct := @theorem_1_4

theorem corollary_1_5 (K : Type*) [Field K] : IsDomain K[X] := inferInstance
abbrev PolynomialDomain := @corollary_1_5

theorem theorem_1_6 (f : K[X]) {g : K[X]} (hg : g ≠ 0) :
    ∃! z : K[X] × K[X], f = z.1 * g + z.2 ∧ z.2.degree < g.degree := by
  refine ⟨(f / g, f % g), ⟨(EuclideanDomain.div_add_mod' f g).symm, degree_mod_lt f hg⟩, ?_⟩
  rintro ⟨q,r⟩ ⟨he,hr⟩
  change f = q * g + r at he
  change r.degree < g.degree at hr
  have h : q * g + r = f / g * g + f % g := he.symm.trans (EuclideanDomain.div_add_mod' f g).symm
  have hd : g ∣ r - f % g := by
    refine ⟨f / g - q, ?_⟩
    calc
      r - f % g = (q * g + r) - q * g - f % g := by ring
      _ = g * (f / g - q) := by rw [h]; ring
  have hr' : r = f % g := by
    by_contra hne
    exact (not_lt_of_ge (degree_le_of_dvd hd (sub_ne_zero.mpr hne)))
      ((degree_sub_le _ _).trans_lt (max_lt hr (degree_mod_lt f hg)))
  rw [hr'] at h
  exact Prod.ext (mul_right_cancel₀ hg (add_right_cancel h)) hr'
abbrev DivisionWithRemainder := @theorem_1_6

theorem corollary_1_7 {f : K[X]} {a : K} (h : f.eval a = 0) : ∃ q, f = (X - C a) * q :=
  (Polynomial.dvd_iff_isRoot.mpr h : X - C a ∣ f)
abbrev FactorAtRoot := @corollary_1_7

theorem corollary_1_9 (f : K[X]) : f.roots.card ≤ f.natDegree := card_roots' f
abbrev RootBoundByNaturalDegree := @corollary_1_9

theorem theorem_1_10 (G : Subgroup Kˣ) [Finite G] : IsCyclic G := inferInstance
abbrev FiniteUnitSubgroup := @theorem_1_10

theorem exercise_1_2 (f : ℤ[X]) {g : ℤ[X]} (hg : g.Monic) :
    ∃ q r : ℤ[X], f = q * g + r ∧ r.degree < g.degree := by
  refine ⟨f /ₘ g, f %ₘ g, ?_, degree_modByMonic_lt f hg⟩
  rw [mul_comm, add_comm, modByMonic_add_div]
abbrev MonicIntegerDivision := @exercise_1_2

theorem exercise_1_10 [Fintype K] (a : K) : (X ^ Fintype.card K : K[X]).eval a = a := by
  rw [eval_pow, eval_X, FiniteField.pow_card]
abbrev CardinalityPowerFunction := @exercise_1_10

theorem exercise_1_11 [Fintype K] {f g : K[X]} (hf : f.degree < Fintype.card K)
    (hg : g.degree < Fintype.card K) (h : ∀ x, f.eval x = g.eval x) : f = g := by
  apply eq_of_degrees_lt_of_eval_finset_eq Finset.univ
  · simpa using hf
  · simpa using hg
  · exact fun x _ => h x
abbrev FiniteFieldDetermination := @exercise_1_11

theorem exercise_1_15 [Fintype K] (v : K → K) : ∃ f : K[X], ∀ x, f.eval x = v x := by
  classical
  refine ⟨Lagrange.interpolate Finset.univ id v, fun x => ?_⟩
  exact Lagrange.eval_interpolate_at_node v (v := id) (fun _ _ _ _ h => h) (Finset.mem_univ x)
abbrev FiniteFieldInterpolation := @exercise_1_15

theorem exercise_1_13 [Fintype K] (a : K) : ∃ f : K[X], f.eval a = 0 ∧ ∀ x, x ≠ a → f.eval x = 1 := by
  classical
  obtain ⟨f, hf⟩ := exercise_1_15 (fun x => if x = a then 0 else 1)
  exact ⟨f, by simp [hf], fun x hx => by simp [hf, hx]⟩
abbrev IndicatorAwayFrom := @exercise_1_13

theorem exercise_1_14 [Fintype K] (a : K) : ∃ f : K[X], f.eval a = 1 ∧ ∀ x, x ≠ a → f.eval x = 0 := by
  classical
  obtain ⟨f, hf⟩ := exercise_1_15 (fun x => if x = a then 1 else 0)
  exact ⟨f, by simp [hf], fun x hx => by simp [hf, hx]⟩
abbrev IndicatorAt := @exercise_1_14

theorem theorem_2_1 (I : Ideal K[X]) : I.IsPrincipal := IsPrincipalIdealRing.principal I
abbrev PrincipalPolynomialIdeals := @theorem_2_1

theorem exercise_2_1 (n : ℕ) : (X - 1 : K[X]) ∣ X ^ n - 1 := by
  simpa only [map_one] using (Polynomial.dvd_iff_isRoot (a := (1 : K)) (p := X ^ n - 1)).mpr
    (by simp [IsRoot])
abbrev DividePowerMinusOne := @exercise_2_1

theorem exercise_2_2 : (X ^ 4 + 4 : ℤ[X]) = (X ^ 2 - 2 * X + 2) * (X ^ 2 + 2 * X + 2) := by ring
abbrev QuarticFactorization := @exercise_2_2

theorem lemma_3_2 {p f g : K[X]} (hp : Irreducible p) (h : p ∣ f * g) : p ∣ f ∨ p ∣ g :=
  hp.prime.dvd_or_dvd h
abbrev IrreducibleDividesProduct := @lemma_3_2

theorem proposition_3_5 (f g : K[X]) (c : K) : derivative (C c * f) = C c * derivative f ∧
    derivative (f + g) = derivative f + derivative g ∧
    derivative (f * g) = f * derivative g + derivative f * g :=
  ⟨derivative_C_mul c f, derivative_add, derivative_mul.trans (add_comm _ _)⟩
abbrev FormalDerivativeLaws := @proposition_3_5

theorem theorem_3_6 {f : K[X]} (hf : f ≠ 0) {a : K} (ha : f.IsRoot a) :
    1 < f.rootMultiplicity a ↔ (derivative f).IsRoot a := by
  rw [one_lt_rootMultiplicity_iff_isRoot hf, and_iff_right ha]
abbrev MultipleRoot := @theorem_3_6

abbrev p149_l21 (f : ℤ[X]) := f.IsPrimitive
abbrev PrimitivePolynomial := @p149_l21

theorem lemma_5_2 {f g : ℤ[X]} (hf : f.IsPrimitive) (hg : g.IsPrimitive) : (f * g).IsPrimitive := hf.mul hg
abbrev PrimitiveProductIntegers := @lemma_5_2

theorem p151_l06_irreducibility {f : ℤ[X]} (hf : f.IsPrimitive) :
    Irreducible f ↔ Irreducible (f.map (Int.castRingHom ℚ)) :=
  Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hf
abbrev IntegralGaussCriterion := @p151_l06_irreducibility

theorem theorem_6_2 (D : Type*) [CommRing D] [IsDomain D] [IsPrincipalIdealRing D] :
    UniqueFactorizationMonoid D := inferInstance
abbrev PrincipalDomainsFactorial := @theorem_6_2

theorem lemma_6_3 {D : Type*} [CommRing D] [IsDomain D] [IsPrincipalIdealRing D]
    {p a b : D} (hp : Irreducible p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := hp.prime.dvd_or_dvd h
abbrev IrreducibleInPrincipalDomain := @lemma_6_3

theorem proposition_6_4 {D : Type*} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    {p : D} (hp : p ≠ 0) : Irreducible p ↔ (Ideal.span {p}).IsPrime := by
  rw [Ideal.span_singleton_prime hp]
  exact ⟨fun h => h.prime, fun h => h.irreducible⟩
abbrev PrimePrincipalIdeal := @proposition_6_4

theorem lemma_6_6 {D : Type*} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
    {f g : D[X]} (hf : f.IsPrimitive) (hg : g.IsPrimitive) : (f * g).IsPrimitive := by
  letI := Classical.arbitrary (NormalizedGCDMonoid D)
  exact hf.mul hg
abbrev PrimitiveProductFactorial := @lemma_6_6

theorem theorem_6_9 (D : Type*) [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D] :
    UniqueFactorizationMonoid D[X] := inferInstance
abbrev FactorialPolynomialRing := @theorem_6_9

theorem theorem_7_1 {σ : Type*} {f g : MvPolynomial σ K} (hf : f ≠ 0) (hg : g ≠ 0) :
    (f * g).totalDegree = f.totalDegree + g.totalDegree :=
  MvPolynomial.totalDegree_mul_of_isDomain hf hg
abbrev TotalDegreeOfProduct := @theorem_7_1

theorem theorem_7_2 [Infinite K] {σ : Type*} {f g : MvPolynomial σ K}
    (h : ∀ x, MvPolynomial.eval x f = MvPolynomial.eval x g) : f = g := MvPolynomial.funext h
abbrev MultivariableDetermination := @theorem_7_2

theorem p135_l37 (p : K[X]) (m : ℕ) :
    derivative (p ^ m) = C (m : K) * p ^ (m - 1) * derivative p := Polynomial.derivative_pow p m
abbrev DerivativeOfPower := @p135_l37

theorem p175_l12 (x y z : K) (h : z = -(x + y)) :
    (x - y) ^ 2 * (x - z) ^ 2 * (y - z) ^ 2 =
      -4 * (x * y + x * z + y * z) ^ 3 - 27 * (-(x * y * z)) ^ 2 := by
  subst z
  ring
abbrev DepressedCubicDiscriminant := @p175_l12

end Lang.UndergraduateAlgebra.Chapter04
