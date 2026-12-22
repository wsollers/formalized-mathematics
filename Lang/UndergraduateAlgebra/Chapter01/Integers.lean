import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

noncomputable section

namespace Lang.UndergraduateAlgebra.Chapter01

open Set Finset

abbrev p013_l11 {α : Type*} (s t : Set α) := s ⊆ t
abbrev ContainedIn := @p013_l11

theorem p013_l16 : Set.Ioi (0 : ℤ) ⊂ Set.univ := by
  refine ⟨Set.subset_univ _, fun h => ?_⟩
  exact lt_irrefl (0 : ℤ) (h (Set.mem_univ 0))
abbrev PositiveIntegersProper := @p013_l16

theorem p013_l20 : Set.Ici (1 : ℤ) ∩ Set.Iic 1 = {1} := by
  ext x
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => by
    have hx : x = 1 := h
    exact ⟨hx.ge, hx.le⟩⟩
abbrev OneAtIntersection := @p013_l20

theorem p013_l25 : Set.Ici (0 : ℤ) ∪ Set.Iic 0 = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun x => le_total 0 x
abbrev IntegerRaysCover := @p013_l25

theorem p014_l07 : {x : ℤ | 0 < x ∧ x < 0} = ∅ := by
  ext x
  exact ⟨fun h => (not_lt_of_ge h.1.le h.2).elim, fun h => h.elim⟩
abbrev NoOppositeStrictSigns := @p014_l07

theorem p015_l10 (n : ℕ) : 2 * (∑ i ∈ Finset.range n, ((i : ℤ) + 1)) = (n : ℤ) * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring
abbrev TriangularSum := @p015_l10

theorem theorem_2_1 (n m : ℤ) (hm : 0 < m) :
    ∃ q r : ℤ, ∀ a b : ℤ, (n = a * m + b ∧ 0 ≤ b ∧ b < m) ↔ q = a ∧ r = b := by
  refine ⟨n / m, n % m, fun a b => ?_⟩
  rw [Int.ediv_emod_unique'' hm.ne', abs_of_pos hm, add_comm b, mul_comm m]
  exact and_congr eq_comm Iff.rfl
abbrev EuclideanDivision := @theorem_2_1

theorem exercise_2_3_a (n : ℕ) : (∑ i ∈ Finset.range n, (2 * i + 1)) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring
abbrev SumOfOddNumbers := @exercise_2_3_a

theorem exercise_2_3_b (n : ℕ) : 6 * (∑ i ∈ Finset.range n, (i + 1) ^ 2) = n * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
abbrev SumOfSquares := @exercise_2_3_b

theorem exercise_2_3_c (n : ℕ) : 4 * (∑ i ∈ Finset.range n, (i + 1) ^ 3) = (n * (n + 1)) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
abbrev SumOfCubes := @exercise_2_3_c

abbrev p019_l28 (p : ℕ) := Nat.Prime p
abbrev PositivePrime := @p019_l28

theorem lemma_4_2 {p m n : ℤ} (hp : Prime p) (h : p ∣ m * n) : p ∣ m ∨ p ∣ n := hp.dvd_or_dvd h
abbrev PrimeDividesProduct := @lemma_4_2

theorem exercise_4_1 (n : ℕ) : ∃ p : ℕ, n < p ∧ Nat.Prime p := Nat.exists_infinite_primes (n + 1)
abbrev UnboundedPrimes := @exercise_4_1

theorem p025_l04 (n : ℤ) : Equivalence (Int.ModEq n) :=
  ⟨Int.ModEq.refl, fun h => h.symm, fun h k => h.trans k⟩
abbrev CongruenceEquivalence := @p025_l04

theorem p025_l13 {x y n : ℤ} (h : x ≡ y [ZMOD n]) (z : ℤ) : x * z ≡ y * z [ZMOD n] := h.mul_right z
abbrev MultiplyCongruence := @p025_l13

theorem p025_l14 {x y u v n : ℤ} (h : x ≡ y [ZMOD n]) (k : u ≡ v [ZMOD n]) :
    x * u ≡ y * v [ZMOD n] ∧ x + u ≡ y + v [ZMOD n] := ⟨h.mul k, h.add k⟩
abbrev CongruenceArithmetic := @p025_l14

end Lang.UndergraduateAlgebra.Chapter01
