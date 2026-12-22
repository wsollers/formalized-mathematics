import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.PNat.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic

namespace OSearcoid.MetricSpaces.AppendixB

open Set
noncomputable section

abbrev p269_l29 := ℕ+
abbrev CountingNumbers := p269_l29

abbrev p269_l30 := ℤ
abbrev SignedIntegers := p269_l30

theorem p269_l31 (q : ℚ) : ∃ p : ℤ, ∃ n : ℕ+, q = (p : ℚ) / (n.val : ℚ) :=
  ⟨q.num, ⟨q.den, q.den_pos⟩, (Rat.num_div_den q).symm⟩
abbrev FractionWithPositiveDenominator := p269_l31

abbrev p269_l33 := ℝ
abbrev RealNumbers := p269_l33

theorem p269_l34 : {x : ℝ | Irrational x} = (range ((↑) : ℚ → ℝ))ᶜ := rfl
abbrev IrrationalsAreTheRationalComplement := p269_l34

theorem p270_l03 :
    range (fun n : ℕ+ => (n.val : ℤ)) ⊂ univ ∧
    range ((↑) : ℤ → ℚ) ⊂ univ ∧ range ((↑) : ℚ → ℝ) ⊂ univ := by
  refine ⟨⟨subset_univ _, fun all => ?_⟩, ⟨subset_univ _, fun all => ?_⟩,
    ⟨subset_univ _, fun all => irrational_sqrt_two (all (mem_univ _))⟩⟩
  · obtain ⟨n, zero⟩ := all (mem_univ (0 : ℤ))
    change (n.val : ℤ) = 0 at zero
    exact n.ne_zero (Nat.cast_eq_zero.mp zero)
  · obtain ⟨z, half⟩ := all (mem_univ (1 / 2 : ℚ))
    have positive : 0 < z := by exact_mod_cast (show (0 : ℚ) < z by rw [half]; norm_num)
    have small : z < 1 := by exact_mod_cast (show (z : ℚ) < 1 by rw [half]; norm_num)
    omega
abbrev ProperNumberSystemInclusions := p270_l03

theorem p270_l06 (z : ℂ) :
    z = z.re + Complex.I * z.im ∧ Complex.I ^ 2 = -1 ∧
      range ((↑) : ℝ → ℂ) ⊂ univ := by
  refine ⟨by rw [mul_comm, Complex.re_add_im], Complex.I_sq, subset_univ _, fun all => ?_⟩
  obtain ⟨r, equal⟩ := all (mem_univ Complex.I)
  simpa using congrArg Complex.im equal
abbrev ComplexDecompositionAndProperRealAxis := p270_l06

theorem theorem_b_4_1 {z : ℂ} {a b : ℝ} (parts : z = a + Complex.I * b) :
    z.re = a ∧ z.im = b := by simp [parts]
abbrev UniqueRealAndImaginaryParts := @theorem_b_4_1

theorem definition_b_6_9 (x : ℝ) : IsGreatest {z : ℤ | (z : ℝ) ≤ x} ⌊x⌋ :=
  ⟨Int.floor_le x, fun _ member => Int.le_floor.mpr member⟩
abbrev IntegerPartAsGreatestInteger := definition_b_6_9

theorem definition_b_6_10 (z : ℂ) : ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply, sq, sq]
abbrev ModulusInCoordinates := definition_b_6_10

theorem p273_l13 (x : ℝ) : ‖(x : ℂ)‖ = |x| ∧
    (0 ≤ x → |x| = x) ∧ (x < 0 → |x| = -x) :=
  ⟨by simp, abs_of_nonneg, abs_of_neg⟩
abbrev RealModulusCases := p273_l13

theorem theorem_b_6_11 {a b : ℝ} (ordered : a < b) :
    (∃ r : ℚ, a < r ∧ (r : ℝ) < b) ∧ (∃ s, Irrational s ∧ a < s ∧ s < b) :=
  ⟨exists_rat_btwn ordered, exists_irrational_btwn ordered⟩
abbrev BothKindsOfNumbersBetweenDistinctReals := @theorem_b_6_11

private theorem infiniteBetween (P : ℝ → Prop)
    (dense : ∀ {u v : ℝ}, u < v → ∃ x, P x ∧ u < x ∧ x < v)
    {a b : ℝ} (ordered : a < b) : {x | P x ∧ a < x ∧ x < b}.Infinite := by
  intro finite
  obtain ⟨largest, inSet, bound⟩ := Set.exists_max_image _ id finite (dense ordered)
  obtain ⟨larger, property, above, below⟩ := dense inSet.2.2
  exact above.not_ge (bound larger ⟨property, inSet.2.1.trans above, below⟩)

theorem p273_l20 {a b : ℝ} (ordered : a < b) :
    {x | x ∈ range ((↑) : ℚ → ℝ) ∧ a < x ∧ x < b}.Infinite ∧
    {x | Irrational x ∧ a < x ∧ x < b}.Infinite := by
  refine ⟨infiniteBetween _ ?_ ordered, infiniteBetween _ (fun inequality =>
    (theorem_b_6_11 inequality).2) ordered⟩
  intro u v inequality
  obtain ⟨r, bounds⟩ := (theorem_b_6_11 inequality).1
  exact ⟨r, ⟨r, rfl⟩, bounds⟩
abbrev InfinitelyManyRationalAndIrrationalInteriorPoints := @p273_l20

theorem theorem_b_6_12 {r : ℝ} (positive : 0 < r) :
    ∃ m : ℕ+, 0 < 1 / (m.val : ℝ) ∧ 1 / (m.val : ℝ) < r ∧ r < m.val := by
  obtain ⟨n, large⟩ := exists_nat_gt (max r (1 / r))
  have above := (le_max_left _ _).trans_lt large
  have nonzero := positive.trans above
  exact ⟨⟨n, by exact_mod_cast nonzero⟩, one_div_pos.mpr nonzero,
    (one_div_lt nonzero positive).mpr ((le_max_right _ _).trans_lt large), above⟩
abbrev SimultaneousArchimedeanBounds := @theorem_b_6_12

theorem p273_l23 : IsGLB (Ioi (0 : ℝ)) 0 ∧
    IsGLB (range fun n : ℕ+ => 1 / (n.val : ℝ)) 0 := by
  refine ⟨isGLB_Ioi, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (one_div_pos.mpr (show (0 : ℝ) < n.val by exact_mod_cast n.pos)).le
  · intro r lower
    by_contra! positive
    obtain ⟨m, _, smaller, _⟩ := theorem_b_6_12 positive
    exact smaller.not_ge (lower (mem_range_self m))
abbrev PositiveAndReciprocalInfima := p273_l23

end
end OSearcoid.MetricSpaces.AppendixB
