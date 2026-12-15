import Bartle.RealAnalysis.Chapter01.Diagonals
import Bartle.RealAnalysis.Chapter01.Sums
import Mathlib.Algebra.BigOperators.Intervals

/-! Appendix B, p. 344. Both the coordinates and the ranks here are positive labels. -/
namespace Bartle.RealAnalysis.AppendixB

open Chapter01 Set

abbrev lattice : Set (ℕ × ℕ) := Ioi (0 : ℕ) ×ˢ Ioi (0 : ℕ)

def layer (k : ℕ) := {z : ℕ × ℕ | 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ z.1 + z.2 - 1 = k}
def triangle (k : ℕ) := {z : ℕ × ℕ | 1 ≤ z.1 ∧ 1 ≤ z.2 ∧ z.1 + z.2 - 1 ≤ k}

def p356_l12 (k : ℕ) : Fin k ≃ layer k where
  toFun i := ⟨(i.val + 1, k - i.val), by
    change 1 ≤ i.val + 1 ∧ 1 ≤ k - i.val ∧ i.val + 1 + (k - i.val) - 1 = k
    have := i.isLt
    omega⟩
  invFun z := ⟨z.val.1 - 1, by
    obtain ⟨ha, hb, hs⟩ := z.property
    omega⟩
  left_inv i := Fin.ext (Nat.add_sub_cancel _ _)
  right_inv z := by
    obtain ⟨ha, hb, hs⟩ := z.property
    apply Subtype.ext
    change (z.val.1 - 1 + 1, k - (z.val.1 - 1)) = z.val
    exact Prod.ext (Nat.sub_add_cancel ha) (show k - (z.val.1 - 1) = z.val.2 by omega)

abbrev p356_l16 := diagonalStart

theorem p356_l18 (k : ℕ) : p356_l16 (k + 1) = p356_l16 k + (k + 1) := by
  change p356_l16 k + k + 1 = _
  exact Nat.add_assoc _ _ _

theorem p356_l17 : StrictMono p356_l16 :=
  strictMono_nat_of_lt_succ fun k => by rw [p356_l18]; omega

theorem p356_l13 (k : ℕ) : definition_1_3_1_b (triangle k) (p356_l16 k) := by
  induction k with
  | zero =>
    have empty : triangle 0 = ∅ := by
      ext z
      simp only [triangle, mem_setOf_eq, mem_empty_iff_false, iff_false]
      omega
    rw [empty]
    exact definition_1_3_1_a _
  | succ k ih =>
    have decomp : triangle (k + 1) = triangle k ∪ layer (k + 1) := by
      ext z
      simp only [triangle, layer, mem_union, mem_setOf_eq]
      omega
    have disj : triangle k ∩ layer (k + 1) = ∅ := by
      ext z
      simp only [triangle, layer, mem_inter_iff, mem_setOf_eq, mem_empty_iff_false, iff_false]
      omega
    rw [decomp, p356_l18]
    exact theorem_1_3_4_a ih ⟨p356_l12 (k + 1)⟩ disj

theorem p356_l16_sum (k : ℕ) :
    p356_l16 k = (∑ i ∈ Finset.range k, (i + 1)) ∧ p356_l16 k = k * (k + 1) / 2 ∧
    (p356_l16 k : ℝ) = (k : ℝ) * (k + 1) / 2 := by
  have hs : p356_l16 k = ∑ i ∈ Finset.range k, (i + 1) := by
    induction k with
    | zero => exact (Finset.sum_range_zero (fun i : ℕ => i + 1)).symm
    | succ k ih => rw [p356_l18, Finset.sum_range_succ, ih]
  have h := Finset.sum_range_id (k + 1)
  rw [Finset.sum_range_succ', Nat.add_zero, Nat.add_sub_cancel, Nat.mul_comm (k + 1)] at h
  refine ⟨hs, hs.trans h, ?_⟩
  by_cases hk : k = 0
  · subst k
    norm_num [p356_l16, diagonalStart]
  rw [hs, ← example_1_2_4_a k (by omega)]
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_one]

theorem p356_l20 {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (p356_l12 (m + n - 1) ⟨m - 1, by omega⟩).val = (m, n) := by
  change (m - 1 + 1, m + n - 1 - (m - 1)) = (m, n)
  exact Prod.ext (Nat.sub_add_cancel hm) (show m + n - 1 - (m - 1) = n by omega)

theorem p356_l23 : (p356_l12 4 ⟨2, by decide⟩).val = (3, 2) := rfl

def p356_l28 (z : ℕ × ℕ) := p356_l16 (z.1 + z.2 - 2) + z.1

theorem p356_l25 (i j : ℕ) : p356_l28 (i + 1, j + 1) = rankPair (i, j) + 1 := by
  change diagonalStart (i + 1 + (j + 1) - 2) + (i + 1) = diagonalStart (i + j) + i + 1
  rw [show i + 1 + (j + 1) - 2 = i + j by omega, Nat.add_assoc]

theorem p356_l30 : p356_l16 3 = 6 ∧ p356_l28 (3, 2) = 9 := by decide

theorem p356_l31 : p356_l16 40 = 820 ∧ p356_l28 (17, 25) = 837 := by decide

theorem p356_l42 {x y : ℕ × ℕ} (hx : x ∈ lattice) (hy : y ∈ lattice)
    (hs : x.1 + x.2 < y.1 + y.2) :
    p356_l28 x ≤ p356_l16 (x.1 + x.2 - 1) ∧
    p356_l16 (x.1 + x.2 - 1) ≤ p356_l16 (y.1 + y.2 - 2) ∧
    p356_l16 (y.1 + y.2 - 2) < p356_l28 y := by
  change 0 < x.1 ∧ 0 < x.2 at hx
  change 0 < y.1 ∧ 0 < y.2 at hy
  have h := p356_l18 (x.1 + x.2 - 2)
  rw [show x.1 + x.2 - 2 + 1 = x.1 + x.2 - 1 by omega] at h
  unfold p356_l28
  exact ⟨by omega, p356_l17.monotone (by omega), by omega⟩

theorem p356_l48 {x y : ℕ × ℕ} (hs : x.1 + x.2 = y.1 + y.2) (hm : x.1 ≠ y.1) :
    p356_l28 x - x.1 = p356_l28 y - y.1 ∧ p356_l28 x ≠ p356_l28 y := by
  unfold p356_l28
  rw [hs]
  omega

theorem p356_l39 : InjOn p356_l28 lattice := by
  intro x hx y hy he
  rcases lt_trichotomy (x.1 + x.2) (y.1 + y.2) with h | h | h
  · obtain ⟨a, b, c⟩ := p356_l42 hx hy h
    exact ((a.trans_lt (b.trans_lt c)).ne he).elim
  · have e : x.1 = y.1 := by
      by_contra hn
      exact (p356_l48 h hn).2 he
    exact Prod.ext e (by omega)
  · obtain ⟨a, b, c⟩ := p356_l42 hy hx h
    exact ((a.trans_lt (b.trans_lt c)).ne he.symm).elim

abbrev DiagonalByFirstCoordinate := @p356_l12
abbrev CountCompletedDiagonals := @p356_l16
abbrev DiagonalCountRecurrence := @p356_l18
abbrev StrictDiagonalGrowth := @p356_l17
abbrev EnumerateTriangularRegion := @p356_l13
abbrev DiagonalCountFormula := @p356_l16_sum
abbrev PositionWithinDiagonal := @p356_l20
abbrev ThirdPointOnFourthDiagonal := @p356_l23
abbrev PositiveLatticeRank := @p356_l28
abbrev ShiftLatticeRank := @p356_l25
abbrev NinthLatticePoint := @p356_l30
abbrev RankSeventeenTwentyFive := @p356_l31
abbrev SeparateSuccessiveDiagonals := @p356_l42
abbrev EqualSumRankOffsets := @p356_l48
abbrev PositiveRankInjective := @p356_l39

end Bartle.RealAnalysis.AppendixB
