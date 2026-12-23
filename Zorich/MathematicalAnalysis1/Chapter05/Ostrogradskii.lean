import Zorich.MathematicalAnalysis1.Chapter05.ReductionProblems
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Polynomial

namespace Ostrogradskii

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

-- A repeated factor of q would contribute another factor to the gcd.
-- No splitting field or factorization of the input polynomial is needed.
omit [CharZero K] [DecidableEq K] in
private lemma extraPower {Q D q f rest : K[X]} {m : ℕ}
    (product : D * q = Q) (greatest : ∀ g, g ∣ Q → g ∣ Q.derivative → g ∣ D)
    (valuation : D = f^m * rest) (twice : f * f ∣ q) : f^(m+1) ∣ D := by
  have power : f^(m+2) ∣ Q := by
    rw [← product, valuation, pow_add, sq]
    exact mul_dvd_mul (dvd_mul_right (f^m) rest) twice
  have diff := pow_sub_one_dvd_derivative_of_pow_dvd power
  rw [show m + 2 - 1 = m + 1 by omega] at diff
  exact greatest _ ((pow_dvd_pow f (by omega : m+1 ≤ m+2)).trans power) diff

omit [CharZero K] [DecidableEq K] in
private theorem simpleDenominator {Q D q : K[X]} (nonzero : Q ≠ 0)
    (product : D * q = Q) (greatest : ∀ f, f ∣ Q → f ∣ Q.derivative → f ∣ D) :
    Squarefree q := by
  have away : D * q ≠ 0 := by rwa [product]
  intro f twice
  change f * f ∣ q at twice
  by_contra nonunit
  have factor : f ≠ 0 := by
    intro zero
    rw [zero, zero_mul, zero_dvd_iff] at twice
    exact right_ne_zero_of_mul away twice
  obtain ⟨m, rest, maximal, valuation⟩ :=
    WfDvdMonoid.max_power_factor' (left_ne_zero_of_mul away) nonunit
  have common := extraPower product greatest valuation twice
  rw [valuation, pow_succ] at common
  exact maximal ((mul_dvd_mul_iff_left (pow_ne_zero m factor)).mp common)

omit [CharZero K] [DecidableEq K] in
private lemma removeSimple {q b W : K[X]} (nonzero : q ≠ 0) (simple : Squarefree q)
    (divides : b^2 ∣ q * W) : b ∣ W := by
  obtain ⟨h, identity⟩ := divides
  have multiple : q ∣ (b*h)^2 := by
    exact ⟨W*h, by rw [← mul_assoc, identity]; ring⟩
  obtain ⟨k, reduced⟩ := (simple.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp multiple
  exact ⟨k, mul_left_cancel₀ nonzero (by rw [identity, sq, mul_assoc, reduced]; ring)⟩

-- The derivative of a reduced nonconstant proper fraction cannot have
-- a squarefree denominator. After cancellation b would divide b′.
private theorem impossiblePole {A D p q : K[X]} (denominator : D ≠ 0)
    (nonzero : q ≠ 0) (simple : Squarefree q) (proper : A.degree < D.degree)
    (identity : q * (A.derivative * D - A * D.derivative) + p * D^2 = 0) :
    A = 0 := by
  let G := EuclideanDomain.gcd A D
  obtain ⟨a, first⟩ : G ∣ A := EuclideanDomain.gcd_dvd_left _ _
  obtain ⟨b, second⟩ : G ∣ D := EuclideanDomain.gcd_dvd_right _ _
  have product : G * b ≠ 0 := by rwa [← second]
  have common := left_ne_zero_of_mul product
  have reduced : IsCoprime a b := by
    refine ⟨EuclideanDomain.gcdA A D, EuclideanDomain.gcdB A D, mul_left_cancel₀ common ?_⟩
    calc
      _ = A * EuclideanDomain.gcdA A D + D * EuclideanDomain.gcdB A D := by
        linear_combination -EuclideanDomain.gcdA A D * first - EuclideanDomain.gcdB A D * second
      _ = G * 1 := by rw [← EuclideanDomain.gcd_eq_gcd_ab, mul_one]
  have cancel : q * (a.derivative * b - a * b.derivative) + p * b^2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 common)
    rw [first, second, derivative_mul, derivative_mul] at identity
    linear_combination identity
  have multiple : b^2 ∣ q * (a.derivative * b - a * b.derivative) :=
    ⟨-p, by linear_combination cancel⟩
  have smaller := removeSimple nonzero simple multiple
  have divides : b ∣ a * b.derivative := by
    simpa only [sub_sub_cancel] using dvd_sub (dvd_mul_left b a.derivative) smaller
  have fixed := dvd_derivative_iff.mp (reduced.symm.dvd_of_dvd_mul_left divides)
  have degreeZero := derivative_eq_zero.mp fixed
  have unit : IsUnit b := isUnit_iff_degree_eq_zero.mpr
    ((degree_eq_natDegree (right_ne_zero_of_mul product)).trans (by rw [degreeZero]; rfl))
  refine eq_zero_of_dvd_of_degree_lt ?_ proper
  rw [first, second]
  exact mul_dvd_mul_left _ unit.dvd

-- The space of polynomials of degree strictly less than that of B
-- includes zero even for a nonzero constant B.
abbrev Numerators (B : K[X]) := ↥(degreeLT K B.natDegree)

omit [CharZero K] [DecidableEq K] in
private lemma proper {B : K[X]} (nonzero : B ≠ 0) (A : Numerators B) :
    A.val.degree < B.degree := by
  rw [degree_eq_natDegree nonzero]
  exact mem_degreeLT.mp A.property

omit [CharZero K] [DecidableEq K] in
private lemma degreeBound {D q L A p : K[X]} (denominator : D ≠ 0)
    (nonzero : q ≠ 0) (cleared : D * L = q * D.derivative)
    (first : A.degree < D.degree) (second : p.degree < q.degree) :
    (A.derivative*q - A*L + p*D).degree < (D*q).degree := by
  have repeated := degree_ne_bot.mpr denominator
  have simple := degree_ne_bot.mpr nonzero
  have small : L.degree ≤ q.degree := by
    rw [← WithBot.add_le_add_iff_left repeated, ← degree_mul, cleared, degree_mul, add_comm]
    exact add_le_add_left degree_derivative_le _
  rw [degree_mul]
  apply (degree_add_le _ _).trans_lt
  apply max_lt
  · apply (degree_sub_le _ _).trans_lt
    rw [degree_mul, degree_mul]
    apply max_lt
    · rw [add_comm, add_comm D.degree, WithBot.add_lt_add_iff_left simple]
      exact degree_derivative_le.trans_lt first
    exact (add_le_add_right small _).trans_lt
      (by rw [add_comm, add_comm D.degree, WithBot.add_lt_add_iff_left simple]; exact first)
  · rw [degree_mul, add_comm, WithBot.add_lt_add_iff_left repeated]
    exact second

-- Coefficients of P = A′q − AL + pD, where DL = qD′.
private def coefficientMap (D q L : K[X]) (denominator : D ≠ 0) (nonzero : q ≠ 0)
    (cleared : D * L = q * D.derivative) :
    Numerators D × Numerators q →ₗ[K] Numerators (D*q) where
  toFun pair := ⟨pair.1.val.derivative * q - pair.1.val * L + pair.2.val * D, by
    rw [mem_degreeLT, ← degree_eq_natDegree (mul_ne_zero denominator nonzero)]
    exact degreeBound denominator nonzero cleared (proper denominator pair.1)
      (proper nonzero pair.2)⟩
  map_add' u v := by
    apply Subtype.ext
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]
    ring
  map_smul' c u := by
    apply Subtype.ext
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
      RingHom.id_apply, smul_eq_C_mul, derivative_mul, derivative_C]
    ring

private lemma trivialKernel {D q L : K[X]} (denominator : D ≠ 0) (nonzero : q ≠ 0)
    (simple : Squarefree q) (cleared : D * L = q * D.derivative) :
    Function.Injective (coefficientMap D q L denominator nonzero cleared) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨A, p⟩ zero
  have equation : A.val.derivative*q - A.val*L + p.val*D = 0 := congrArg Subtype.val zero
  have first : A.val = 0 := by
    apply impossiblePole (p := p.val) denominator nonzero simple (proper denominator A)
    linear_combination D * equation + A.val * cleared
  have second : p.val = 0 := by
    rw [first, derivative_zero, zero_mul, zero_mul, sub_zero, zero_add] at equation
    exact (mul_eq_zero.mp equation).resolve_right denominator
  exact Prod.ext (Subtype.ext first) (Subtype.ext second)

omit [CharZero K] [DecidableEq K] in
private lemma dimension (B : K[X]) : Module.finrank K (Numerators B) = B.natDegree := by
  rw [(degreeLTEquiv K B.natDegree).finrank_eq, Module.finrank_pi, Fintype.card_fin]

private theorem solve {D q L : K[X]} (denominator : D ≠ 0) (nonzero : q ≠ 0)
    (simple : Squarefree q) (cleared : D * L = q * D.derivative) :
    ∃ system : Numerators (D*q) ≃ₗ[K] (Numerators D × Numerators q),
      ∀ P, let pair := system P
           pair.1.val.derivative*q - pair.1.val*L + pair.2.val*D = P.val := by
  letI finite (B : K[X]) : Module.Finite K (Numerators B) :=
    Module.Finite.of_surjective (degreeLTEquiv K B.natDegree).symm.toLinearMap
      (degreeLTEquiv K B.natDegree).symm.surjective
  have dim : Module.finrank K (Numerators D × Numerators q) =
      Module.finrank K (Numerators (D*q)) := by
    rw [Module.finrank_prod, dimension, dimension, dimension, natDegree_mul denominator nonzero]
  let equations := coefficientMap D q L denominator nonzero cleared
  have injective : Function.Injective equations := trivialKernel denominator nonzero simple cleared
  have surjective : Function.Surjective equations :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp injective
  let e := LinearEquiv.ofBijective equations ⟨injective, surjective⟩
  exact ⟨e.symm, fun P => congrArg Subtype.val (e.apply_symm_apply P)⟩

end Ostrogradskii

open Ostrogradskii

-- 346:39-42 exercise OstrogradskiiSystem | The gcd and a square linear system determine the numerators without roots.
theorem exercise_5_7_1_c {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    (Q : K[X]) (nonzero : Q ≠ 0) :
    let D := EuclideanDomain.gcd Q Q.derivative
    let q := Q / D
    let L := q * D.derivative / D
    D * q = Q ∧ Squarefree q ∧ D * L = q * D.derivative ∧
      ∃ system : Numerators Q ≃ₗ[K] (Numerators D × Numerators q),
        ∀ P, let pair := system P
             pair.1.val.derivative*q - pair.1.val*L + pair.2.val*D = P.val := by
  intro D q L
  have product : D * q = Q := (exercise_5_3_12_c Q nonzero).1
  have away : D * q ≠ 0 := by rwa [product]
  have denominator := left_ne_zero_of_mul away
  have simple := Ostrogradskii.simpleDenominator nonzero product
    (fun _ => EuclideanDomain.dvd_gcd)
  have cleared : D * L = q * D.derivative :=
    EuclideanDomain.mul_div_cancel' denominator (p346_l37 Q nonzero)
  refine ⟨product, simple, cleared, ?_⟩
  have bijection := Ostrogradskii.solve denominator (right_ne_zero_of_mul away) simple cleared
  rw [product] at bijection
  exact bijection

abbrev OstrogradskiiSystem := @exercise_5_7_1_c

end
end Zorich.MathematicalAnalysis1.Chapter05
