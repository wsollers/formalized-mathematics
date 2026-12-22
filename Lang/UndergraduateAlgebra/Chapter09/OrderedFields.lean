import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Topology.UniformSpace.Cauchy

noncomputable section

namespace Lang.UndergraduateAlgebra.Chapter09

open Filter Polynomial
open scoped Topology ComplexConjugate
variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

abbrev p338_l13 (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] := Set.Ioi (0 : R)
abbrev PositiveCone := @p338_l13

theorem p338_l15 (n : ℕ) (hn : 0 < n) : (0 : R) < 1 ∧ (0 : R) < n :=
  ⟨zero_lt_one, Nat.cast_pos.mpr hn⟩
abbrev PositiveNumerals := @p338_l15

theorem p338_l19 {x y : R} (hy : y < 0) : (x < 0 → 0 < x * y) ∧ (0 < x → x * y < 0) :=
  ⟨fun hx => mul_pos_of_neg_of_neg hx hy, fun hx => mul_neg_of_pos_of_neg hx hy⟩
abbrev SignsOfProducts := @p338_l19

theorem p338_l25 {x : R} (h : x ≠ 0) : 0 < x ^ 2 := sq_pos_of_ne_zero h
abbrev NonzeroSquare := @p338_l25

theorem p339_l12 (x y : R) : x < y ↔ 0 < y - x := sub_pos.symm
abbrev PositiveDifference := @p339_l12

theorem p339_l18 {x y z : R} (h : x < y) (k : y < z) : x < z := lt_trans h k
abbrev StrictTransitivity := @p339_l18

theorem p339_l20 {x y z : R} (h : x < y) (k : 0 < z) : x * z < y * z := mul_lt_mul_of_pos_right h k
abbrev StrictPositiveMultiplication := @p339_l20

theorem p339_l22 {x y : R} (h : x < y) (z : R) : x + z < y + z := add_lt_add_left h z
abbrev StrictTranslation := @p339_l22

theorem p339_l25 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x y : K}
    (hx : 0 < x) (h : x < y) : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx h
abbrev ReciprocalReversal := @p339_l25

theorem p340_l27 (x : R) : ∃! z : R, 0 ≤ z ∧ z ^ 2 = x ^ 2 :=
  ⟨|x|, ⟨abs_nonneg x, sq_abs x⟩,
    fun _ h => (sq_eq_sq₀ h.1 (abs_nonneg x)).mp (h.2.trans (sq_abs x).symm)⟩
abbrev AbsoluteSquareRoot := @p340_l27

theorem p341_l05 (x : R) : 0 ≤ |x| ∧ (x ≠ 0 → 0 < |x|) := ⟨abs_nonneg _, abs_pos.mpr⟩
abbrev AbsolutePositivity := @p341_l05

theorem p341_l06 (x y : R) : |x * y| = |x| * |y| := abs_mul x y
abbrev AbsoluteMultiplication := @p341_l06

theorem p341_l07 (x y : R) : |x + y| ≤ |x| + |y| := abs_add_le x y
abbrev TriangleInequality := @p341_l07

theorem exercise_1_1_a (x : R) : x ≤ |x| := le_abs_self x
abbrev BoundByAbsolute := @exercise_1_1_a

theorem exercise_1_1_b {a b x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : x ^ 2 = a) (hb : y ^ 2 = b)
    (h : a ≤ b) : x ≤ y := (sq_le_sq₀ hx hy).mp (by rw [ha, hb]; exact h)
abbrev MonotoneSquareRoots := @exercise_1_1_b

theorem exercise_1_3 (x y : R) : |-x| = |x| ∧ |x| - |y| ≤ |x - y| ∧ |x| - |y| ≤ |x + y| ∧
    |x| ≤ |x + y| + |y| := by
  have h : |x| ≤ |x + y| + |y| := by simpa using abs_add_le (x + y) (-y)
  exact ⟨abs_neg x, sub_le_iff_le_add.mpr (by simpa using abs_add_le (x - y) y),
    sub_le_iff_le_add.mpr h, h⟩
abbrev ReverseTriangles := @exercise_1_3

theorem exercise_1_4 {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (f : ℚ →+* K) :
    StrictMono f := by
  intro a b h
  have eq (q : ℚ) : f q = (q : K) := by simpa using map_ratCast f q
  rw [eq, eq]
  exact Rat.cast_strictMono h
abbrev RationalEmbeddingOrder := @exercise_1_4

abbrev p342_l09 (S : Type*) := ℕ+ → S
abbrev Sequence := @p342_l09

theorem theorem_3_8 (x : ℝ) : ∃ n : ℕ, x < n := exists_nat_gt x
abbrev RealArchimedean := @theorem_3_8

theorem theorem_3_11 {u : ℕ+ → ℝ} (h : CauchySeq u) : ∃ x, Tendsto u atTop (𝓝 x) :=
  cauchySeq_tendsto_of_complete h
abbrev RealCompleteness := @theorem_3_11

theorem exercise_3_1 {x : ℝ} (hx : 0 < x) : ∃! y : ℝ, 0 < y ∧ y ^ 2 = x := by
  refine ⟨Real.sqrt x, ⟨Real.sqrt_pos.mpr hx, Real.sq_sqrt hx.le⟩, fun y h => ?_⟩
  exact (sq_eq_sq₀ h.1.le (Real.sqrt_nonneg _)).mp (h.2.trans (Real.sq_sqrt hx.le).symm)
abbrev UniquePositiveSquareRoot := @exercise_3_1

theorem exercise_3_2 (f : ℝ ≃+* ℝ) (x : ℝ) : f x = x := by
  have hm : Monotone f := by
    intro a b hab
    rw [← sub_nonneg, ← map_sub, ← Real.sq_sqrt (sub_nonneg.mpr hab), map_pow]
    exact sq_nonneg _
  rcases lt_trichotomy (f x) x with h | h | h
  · obtain ⟨q, hq, hqx⟩ := exists_rat_btwn h
    exact (not_le_of_gt hq (by simpa only [map_ratCast] using hm hqx.le)).elim
  · exact h
  · obtain ⟨q, hq, hqx⟩ := exists_rat_btwn h
    exact (not_le_of_gt hqx (by simpa only [map_ratCast] using hm hq.le)).elim
abbrev RealAutomorphismIdentity := @exercise_3_2

theorem p355_l19_normalized {b : ℕ} (hb : 1 < b) (m : ℕ) : ∃! d : List ℕ,
    Nat.ofDigits b d = m ∧ (∀ i ∈ d, i < b) ∧ (∀ h : d ≠ [], d.getLast h ≠ 0) := by
  refine ⟨Nat.digits b m, ⟨Nat.ofDigits_digits b m, fun _ h => Nat.digits_lt_base hb h,
    fun h => Nat.getLast_digit_ne_zero b (Nat.digits_ne_nil_iff_ne_zero.mp h)⟩, ?_⟩
  rintro d ⟨hd, hi, hl⟩
  rw [← hd, Nat.digits_ofDigits b hb d hi hl]
abbrev NormalizedRadixExpansion := @p355_l19_normalized

theorem corollary_4_4 : ¬ (Set.univ : Set ℝ).Countable := Cardinal.not_countable_real
abbrev RealUncountability := @corollary_4_4

theorem p358_l22 (z : ℂ) : (z.re : ℂ) + z.im * Complex.I = z := Complex.re_add_im z
abbrev ComplexCoordinates := @p358_l22

theorem p358_l30 (z w : ℂ) : (z * w).re = z.re * w.re - z.im * w.im ∧
    (z * w).im = z.re * w.im + z.im * w.re := ⟨Complex.mul_re z w, Complex.mul_im z w⟩
abbrev ComplexProduct := @p358_l30

theorem p359_l19 : Function.Injective ((↑) : ℝ → ℂ) := Complex.ofReal_injective
abbrev RealEmbedding := @p359_l19

theorem p359_l22 (z : ℂ) : z * conj z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_apply, sq, sq]
abbrev ProductWithConjugate := @p359_l22

theorem p360_l04 (z : ℂ) : ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
abbrev ComplexModulus := @p360_l04

theorem p360_l08 (z w : ℂ) : ‖z + w‖ ≤ ‖z‖ + ‖w‖ ∧ ‖z * w‖ = ‖z‖ * ‖w‖ ∧
    conj (z + w) = conj z + conj w ∧ conj (z * w) = conj z * conj w :=
  ⟨norm_add_le _ _, norm_mul _ _, map_add _ _ _, map_mul _ _ _⟩
abbrev ModulusAndConjugation := @p360_l08

theorem theorem_5_1 {f : ℂ[X]} (hf : 0 < f.degree) : ∃ z, f.IsRoot z := Complex.exists_root hf
abbrev FundamentalTheoremOfAlgebra := @theorem_5_1

theorem exercise_5_1 {f : ℝ[X]} (hf : Irreducible f) : f.natDegree = 1 ∨ f.natDegree = 2 := by
  have h := hf.natDegree_le_two
  have h' := hf.natDegree_pos
  omega
abbrev RealIrreducibleDegrees := @exercise_5_1

end Lang.UndergraduateAlgebra.Chapter09
