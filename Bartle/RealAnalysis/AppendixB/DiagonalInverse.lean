import Bartle.RealAnalysis.AppendixB.DiagonalCounts
import Mathlib.Tactic.ByContra

/-! Appendix B, pp. 344–345. Recover the point at a prescribed positive rank. -/
namespace Bartle.RealAnalysis.AppendixB

open Chapter01 Set

def p356_l54 (p : ℕ) := {k : ℕ | 1 ≤ k ∧ p ≤ p356_l16 k}

theorem p356_l53 : p356_l28 (1, 1) = 1 := rfl

theorem p356_l54_bound {p : ℕ} (hp : 2 ≤ p) :
    p < p356_l16 p ∧ (p356_l54 p).Nonempty := by
  have pos : 0 < p356_l16 (p - 1) := p356_l17 (show 0 < p - 1 by omega)
  have step := p356_l18 (p - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at step
  have h : p < p356_l16 p := by omega
  exact ⟨h, p, by omega, h.le⟩

theorem p357_l03 {p : ℕ} (hp : 2 ≤ p) :
    ∃ k, IsLeast (p356_l54 p) k ∧ 1 < k ∧
      p356_l16 (k - 1) < p ∧ p ≤ p356_l16 k ∧ p356_l16 k = p356_l16 (k - 1) + k := by
  obtain ⟨k, hk⟩ := property_1_2_1 (p356_l54 p) (fun _ h => h.1) (p356_l54_bound hp).2
  have pos : 1 ≤ k := hk.1.1
  have hi : p ≤ p356_l16 k := hk.1.2
  have big : 1 < k := by
    rcases pos.eq_or_lt with h | h
    · rw [← h] at hi
      change p ≤ 1 at hi
      omega
    · exact h
  have lo : p356_l16 (k - 1) < p := by
    by_contra! h
    have bad : k ≤ k - 1 := hk.2 (show k - 1 ∈ p356_l54 p from ⟨by omega, h⟩)
    omega
  have step := p356_l18 (k - 1)
  rw [Nat.sub_add_cancel pos] at step
  exact ⟨k, hk, big, lo, hi, step⟩

private theorem firstCut {p k : ℕ} (hk : 1 ≤ k) (lo : p356_l16 (k - 1) < p)
    (hi : p ≤ p356_l16 k) : IsLeast (p356_l54 p) k := by
  refine ⟨⟨hk, hi⟩, ?_⟩
  intro j hj
  by_contra! h
  exact lo.not_ge (le_trans hj.2 (p356_l17.monotone (show j ≤ k - 1 by omega)))

theorem p357_l10_counterexample :
    let m := 5 - p356_l16 (3 - 1)
    let n := 3 - m + 1
    IsLeast (p356_l54 5) 3 ∧ m = 2 ∧ n = 2 ∧ IsLeast (p356_l54 n) 2 ∧ m + n - 1 ≠ 2 := by
  change IsLeast (p356_l54 5) 3 ∧ (2 : ℕ) = 2 ∧ (2 : ℕ) = 2 ∧
    IsLeast (p356_l54 2) 2 ∧ (3 : ℕ) ≠ 2
  exact ⟨firstCut (by decide) (by decide) (by decide), rfl, rfl,
    firstCut (by decide) (by decide) (by decide), by decide⟩

theorem p357_l10_corrected {p k : ℕ} (hk : 1 < k) (lo : p356_l16 (k - 1) < p)
    (hi : p ≤ p356_l16 k) :
    let m := p - p356_l16 (k - 1)
    let n := k - m + 1
    1 ≤ m ∧ m ≤ k ∧ 1 ≤ n ∧ n ≤ k ∧ m + n - 1 = k := by
  have step := p356_l18 (k - 1)
  rw [Nat.sub_add_cancel hk.le] at step
  dsimp only
  omega

theorem p357_l12 {p k : ℕ} (hk : 1 < k) (lo : p356_l16 (k - 1) < p)
    (hi : p ≤ p356_l16 k) :
    let m := p - p356_l16 (k - 1)
    let n := k - m + 1
    (m, n) ∈ lattice ∧ p356_l28 (m, n) = p := by
  intro m n
  obtain ⟨hm, _, hn, _, he⟩ := p357_l10_corrected hk lo hi
  refine ⟨⟨hm, hn⟩, ?_⟩
  change p356_l16 (m + n - 2) + m = p
  have hs : m + n - 1 = k := he
  rw [show m + n - 2 = k - 1 by omega]
  exact Nat.add_sub_of_le lo.le

theorem p356_l51 : SurjOn p356_l28 lattice (Ioi 0) := by
  intro p hp
  change 0 < p at hp
  by_cases h : p = 1
  · exact ⟨(1, 1), ⟨Nat.zero_lt_one, Nat.zero_lt_one⟩, p356_l53.trans h.symm⟩
  obtain ⟨k, _, hk, lo, hi, _⟩ := p357_l03 (by omega : 2 ≤ p)
  exact ⟨_, p357_l12 hk lo hi⟩

theorem p357_l13 : BijOn p356_l28 lattice (Ioi 0) ∧ definition_1_3_6_a lattice := by
  have maps : MapsTo p356_l28 lattice (Ioi 0) := by
    intro x hx
    have pos : 0 < x.1 := hx.1
    change 0 < p356_l16 (x.1 + x.2 - 2) + x.1
    omega
  have h : BijOn p356_l28 lattice (Ioi 0) := ⟨maps, p356_l39, p356_l51⟩
  exact ⟨h, (p030_l09 lattice).1.mpr ⟨(Set.BijOn.equiv p356_l28 h).symm⟩⟩

abbrev ReachedDiagonals := @p356_l54
abbrev FirstLatticeRank := @p356_l53
abbrev TriangularBoundForRank := @p356_l54_bound
abbrev LeastDiagonalAtRank := @p357_l03
abbrev RankFiveIndexMismatch := @p357_l10_counterexample
abbrev RecoveredDiagonalCoordinates := @p357_l10_corrected
abbrev RecoverPointAtRank := @p357_l12
abbrev PositiveRankSurjective := @p356_l51
abbrev OneBasedLatticeBijection := @p357_l13

end Bartle.RealAnalysis.AppendixB
