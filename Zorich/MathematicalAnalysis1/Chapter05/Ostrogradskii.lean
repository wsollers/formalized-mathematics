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
private theorem noPole {A D p q : K[X]} (denominator : D ≠ 0)
    (nonzero : q ≠ 0) (simple : Squarefree q)
    (identity : q * (A.derivative * D - A * D.derivative) + p * D^2 = 0) :
    D ∣ A := by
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
    refine eq_zero_of_dvd_of_degree_lt (noPole (p := p.val) denominator nonzero simple ?_)
      (proper denominator A)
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

namespace Ostrogradskii
open Set Filter Topology

/-- A function is transcendental on S if no polynomial relation in x and
the function with nonzero leading polynomial holds throughout S. -/
def TranscendentalOn (S : Set ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (A : ℕ → ℝ[X]), (∀ x ∈ S, ∑ i ∈ Finset.range (n+1), (A i).eval x * F x ^ i = 0) →
    A n = 0

private lemma differentiateRelation {F : ℝ → ℝ} {x v : ℝ} (rate : HasDerivAt F v x)
    (A : ℕ → ℝ[X]) (n : ℕ) :
    HasDerivAt (fun y => ∑ i ∈ Finset.range (n+1), (A i).eval y * F y ^ i)
      ((∑ i ∈ Finset.range (n+1), (A i).derivative.eval x * F x ^ i) +
        ∑ i ∈ Finset.range n, (A (i+1)).eval x * (i+1 : ℝ) * F x ^ i * v) x := by
  induction n with
  | zero => simpa using (A 0).hasDerivAt x
  | succ n previous =>
    simp_rw [Finset.sum_range_succ _ (n+1), Finset.sum_range_succ _ n] at *
    convert! previous.add (((A (n+1)).hasDerivAt x).mul (rate.pow (n+1))) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.pow_apply]
    ring

-- Multiplying the differentiated relation by the leading coefficient
-- and subtracting its derivative times the original removes the top term.
private def lowerCoefficient (p q : ℝ[X]) (A : ℕ → ℝ[X]) (n i : ℕ) :=
  q * ((A i).derivative * A (n+1) - A i * (A (n+1)).derivative) +
    C (i+1 : ℝ) * p * A (i+1) * A (n+1)

private theorem lowerRelation {S : Set ℝ} {F : ℝ → ℝ} {p q : ℝ[X]}
    (opened : IsOpen S) (away : ∀ x ∈ S, q.eval x ≠ 0)
    (primitive : definition_5_7_1 S F (fun x => p.eval x / q.eval x))
    (n : ℕ) (A : ℕ → ℝ[X])
    (relation : ∀ x ∈ S, ∑ i ∈ Finset.range (n+1+1), (A i).eval x * F x ^ i = 0) :
    ∀ x ∈ S, ∑ i ∈ Finset.range (n+1), (lowerCoefficient p q A n i).eval x * F x ^ i = 0 := by
  intro x member
  have rate := (primitive x member).hasDerivAt (opened.mem_nhds member)
  have differential := differentiateRelation rate A (n+1)
  have vanishes := differential.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
    ((opened.eventually_mem member).mono fun y hy => relation y hy))
  have original := relation x member
  simp only [Finset.sum_range_succ _ (n+1)] at vanishes original
  let B := A (n+1)
  have combine :
      (∑ i ∈ Finset.range (n+1), (lowerCoefficient p q A n i).eval x * F x ^ i) =
      q.eval x * B.eval x *
        ((∑ i ∈ Finset.range (n+1), (A i).derivative.eval x * F x ^ i) +
          ∑ i ∈ Finset.range (n+1), (A (i+1)).eval x * (i+1 : ℝ) * F x ^ i * (p.eval x / q.eval x)) -
      q.eval x * B.derivative.eval x *
        (∑ i ∈ Finset.range (n+1), (A i).eval x * F x ^ i) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [B, lowerCoefficient, eval_add, eval_mul, eval_sub, eval_C]
    field_simp [away x member]
    ring
  rw [combine]
  unfold B
  linear_combination q.eval x * (A (n+1)).eval x * vanishes -
    q.eval x * (A (n+1)).derivative.eval x * original

-- If the residual primitive were algebraic, the top coefficient of
-- the lowered relation would exhibit a rational primitive of p/q.
private theorem residualTranscendence {S : Set ℝ} {F : ℝ → ℝ} {p q : ℝ[X]}
    (opened : IsOpen S) (inhabited : S.Nonempty) (away : ∀ x ∈ S, q.eval x ≠ 0)
    (simple : Squarefree q) (small : p.degree < q.degree) (nonzero : p ≠ 0)
    (primitive : definition_5_7_1 S F (fun x => p.eval x / q.eval x)) :
    TranscendentalOn S F := by
  intro n
  induction n with
  | zero =>
    intro A relation
    obtain ⟨x, member⟩ := inhabited
    apply eq_zero_of_infinite_isRoot
    apply (infinite_of_mem_nhds x (opened.mem_nhds member)).mono
    intro y inside
    simpa [IsRoot] using relation y inside
  | succ n previous =>
    intro A relation
    have zero := previous _ (lowerRelation opened away primitive n A relation)
    have identity : q * ((A n).derivative * A (n+1) - A n * (A (n+1)).derivative) +
        C (n+1 : ℝ) * p * A (n+1)^2 = 0 := by
      unfold lowerCoefficient at zero
      linear_combination zero
    by_contra leading
    obtain ⟨B, quotient⟩ := noPole leading simple.ne_zero simple identity
    have rational : q * B.derivative + C (n+1 : ℝ) * p = 0 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 leading)
      rw [quotient, derivative_mul] at identity
      linear_combination identity
    have factor : q ∣ p := by
      refine ⟨-(B.derivative * C (n+1 : ℝ)⁻¹), ?_⟩
      have unit : C (n+1 : ℝ) * C (n+1 : ℝ)⁻¹ = (1 : ℝ[X]) := by
        rw [← map_mul, mul_inv_cancel₀ (by positivity), map_one]
      linear_combination C (n+1 : ℝ)⁻¹ * rational - p * unit
    exact nonzero (eq_zero_of_dvd_of_degree_lt factor small)

end Ostrogradskii

-- 345:60-346:26 correction ProperOstrogradskiiSplit | Formula (5.191), with the nonzero residual hypothesis only for transcendence.
theorem exercise_5_7_1_a_corrected (P Q : ℝ[X]) (nonzero : Q ≠ 0)
    (proper : P.degree < Q.degree) :
    let D := EuclideanDomain.gcd Q Q.derivative
    let q := Q / D
    D * q = Q ∧ Squarefree q ∧ ∃ A p : ℝ[X], A.degree < D.degree ∧ p.degree < q.degree ∧
      (∀ S : Set ℝ, S.OrdConnected → S.Nonempty → (∀ x ∈ S, Q.eval x ≠ 0) →
        ∃ F : ℝ → ℝ, definition_5_7_1 S F (fun x => p.eval x / q.eval x) ∧
          definition_5_7_1 S (fun x => A.eval x / D.eval x + F x)
            (fun x => P.eval x / Q.eval x)) ∧
      (p ≠ 0 → ∀ U : Set ℝ, IsOpen U → U.Nonempty → (∀ x ∈ U, q.eval x ≠ 0) →
        ∀ F : ℝ → ℝ, definition_5_7_1 U F (fun x => p.eval x / q.eval x) →
          TranscendentalOn U F) := by
  intro D q
  obtain ⟨product, simple, cleared, system, solve⟩ := exercise_5_7_1_c Q nonzero
  let L := q * D.derivative / D
  change D * q = Q at product
  change D * L = q * D.derivative at cleared
  have regular : D * q ≠ 0 := by rwa [product]
  let input : Numerators Q := ⟨P, mem_degreeLT.mpr (by rwa [← degree_eq_natDegree nonzero])⟩
  let A := (system input).1.val
  let p := (system input).2.val
  have first : A.degree < D.degree :=
    Ostrogradskii.proper (left_ne_zero_of_mul regular) (system input).1
  have second : p.degree < q.degree :=
    Ostrogradskii.proper (right_ne_zero_of_mul regular) (system input).2
  have equation : A.derivative*q - A*L + p*D = P := solve input
  refine ⟨product, simple, A, p, first, second, ?_, ?_⟩
  · intro S interval inhabited away
    have denominators (x) (member : x ∈ S) : D.eval x ≠ 0 ∧ q.eval x ≠ 0 := by
      have excludes := away x member
      rw [← product, eval_mul] at excludes
      exact ⟨left_ne_zero_of_mul excludes, right_ne_zero_of_mul excludes⟩
    obtain ⟨a, start⟩ := inhabited
    have continuous : ContinuousOn (fun x => p.eval x / q.eval x) S :=
      p.continuous.continuousOn.div q.continuous.continuousOn
        (fun x member => (denominators x member).2)
    have remainder := p327_l36 interval start continuous
    refine ⟨_, remainder, ?_⟩
    intro x member
    obtain ⟨repeated, distinct⟩ := denominators x member
    have atPoint := congrArg (eval x) cleared
    have atInput := congrArg (eval x) equation
    simp only [eval_mul, eval_add, eval_sub] at atPoint atInput
    have rational := ((A.hasDerivAt x).div (D.hasDerivAt x) repeated).hasDerivWithinAt
      (s := S)
    convert! rational.add (remainder x member) using 1
    rw [exercise_5_7_1_b repeated distinct atPoint, atInput, mul_comm (q.eval x),
      ← eval_mul, product]
  · intro residual U opened inhabited away F primitive
    exact Ostrogradskii.residualTranscendence opened inhabited away simple second
      residual primitive

abbrev ProperOstrogradskiiSplit := @exercise_5_7_1_a_corrected

end
end Zorich.MathematicalAnalysis1.Chapter05
