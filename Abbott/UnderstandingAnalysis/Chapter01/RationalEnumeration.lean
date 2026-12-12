import Abbott.UnderstandingAnalysis.Chapter01.Cardinality
import Mathlib.Data.PNat.Interval

namespace Abbott.UnderstandingAnalysis.Chapter01

/-- Mathlib stores rationals in lowest terms, with a positive denominator. -/
def definition_P040L022 (n : ℕ+) : Set ℚ :=
  {r | r.num.natAbs + r.den = (n : ℕ)}
abbrev RationalHeightBlock := definition_P040L022

theorem theorem_P040L026 (r : ℚ) :
    r = r.num / (r.den : ℚ) ∧ r.num.natAbs.Coprime r.den ∧ 0 < r.den :=
  ⟨r.num_div_den.symm, r.reduced, r.den_pos⟩
abbrev RationalBlocksUseReducedFractions := theorem_P040L026

theorem theorem_P040L062 (n : ℕ+) : (RationalHeightBlock n).Finite := by
  have hf := (Set.finite_Icc (-(n : ℤ)) (n : ℤ)).prod (Set.finite_Icc 1 (n : ℕ))
  apply (hf.image (fun p : ℤ × ℕ => (p.1 : ℚ) / p.2)).subset
  intro r hr
  have he : r.num.natAbs + r.den = (n : ℕ) := hr
  have hn : r.num.natAbs ≤ (n : ℕ) := by omega
  have hn' : (r.num.natAbs : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  refine ⟨(r.num, r.den), ⟨⟨?_, ?_⟩, ⟨r.den_pos, by omega⟩⟩, r.num_div_den⟩
  · have h : -(r.num.natAbs : ℤ) ≤ r.num := by
      rw [Int.natCast_natAbs]; exact neg_abs_le _
    linarith
  · exact (Int.le_natAbs (a := r.num)).trans hn'
abbrev RationalHeightBlocksAreFinite := theorem_P040L062

theorem theorem_P040L063 (r : ℚ) : ∃! n : ℕ+, r ∈ RationalHeightBlock n := by
  refine ⟨⟨r.num.natAbs + r.den, by have := r.den_pos; omega⟩, rfl, ?_⟩
  intro n hn
  apply Subtype.ext
  exact hn.symm
abbrev EveryRationalInExactlyOneBlock := theorem_P040L063

theorem theorem_P040L038 : RationalHeightBlock 1 = {0} := by
  ext r
  constructor
  · intro hr
    have he : r.num.natAbs + r.den = 1 := hr
    have hd := r.den_pos
    have hn : r.num = 0 := by omega
    have hz : r = 0 := by rw [← r.num_div_den, hn]; simp
    exact hz
  · rintro rfl; change (0 : ℚ).num.natAbs + (0 : ℚ).den = 1; decide
abbrev FirstRationalBlockIsZero := theorem_P040L038

theorem theorem_P041L108 : (22 / 7 : ℚ) ∈ RationalHeightBlock 29 := by
  change (22 / 7 : ℚ).num.natAbs + (22 / 7 : ℚ).den = 29
  norm_num
abbrev TwentyTwoSeventhsInBlockTwentyNine := theorem_P041L108

theorem theorem_P041L109 (n : ℕ+) :
    (⋃ k ∈ Set.Icc (1 : ℕ+) n, RationalHeightBlock k).Finite := by
  exact (Set.finite_Icc 1 n).biUnion (fun k _ => theorem_P040L062 k)
abbrev FiniteInitialUnionOfRationalBlocks := theorem_P041L109

theorem theorem_P041L112 : Pairwise (fun m n => Disjoint (RationalHeightBlock m)
    (RationalHeightBlock n)) := by
  intro m n hmn
  apply Set.disjoint_left.mpr
  intro r hm hn
  exact hmn (Subtype.ext (hm.symm.trans hn))
abbrev RationalHeightBlocksPairwiseDisjoint := theorem_P041L112

theorem theorem_P041L111 : (⋃ n, RationalHeightBlock n) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro r
  obtain ⟨n, hn, _⟩ := theorem_P040L063 r
  exact Set.mem_iUnion.mpr ⟨n, hn⟩
abbrev RationalHeightBlocksCoverRationals := theorem_P041L111

theorem theorem_P040L039 : RationalHeightBlock 2 = ({1, -1} : Set ℚ) := by
  ext r
  constructor
  · intro hr
    have hs : r.num.natAbs + r.den = 2 := hr
    have hd := r.den_pos
    have ha : r.num.natAbs ≤ 2 := by omega
    have hn : -(r.num.natAbs : ℤ) ≤ r.num := by
      rw [Int.natCast_natAbs]; exact neg_abs_le _
    have hp : r.num ≤ (r.num.natAbs : ℤ) := Int.le_natAbs
    have hb : (r.num.natAbs : ℤ) ≤ 2 := by exact_mod_cast ha
    have hnl : -2 ≤ r.num := by omega
    have hnu : r.num ≤ 2 := by omega
    have hdu : r.den ≤ 2 := by omega
    have hred := r.reduced
    interval_cases hnum : r.num <;> interval_cases hden : r.den
    all_goals norm_num [hnum, hden] at hs
    all_goals norm_num [hnum, hden] at hred
    all_goals (rw [← r.num_div_den, hnum, hden]; norm_num)
  · intro hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl <;>
      norm_num [RationalHeightBlock, definition_P040L022]

abbrev RationalBlock2 := theorem_P040L039

theorem theorem_P040L040 : RationalHeightBlock 3 = ({1/2, -1/2, 2, -2} : Set ℚ) := by
  ext r
  constructor
  · intro hr
    have hs : r.num.natAbs + r.den = 3 := hr
    have hd := r.den_pos
    have ha : r.num.natAbs ≤ 3 := by omega
    have hn : -(r.num.natAbs : ℤ) ≤ r.num := by
      rw [Int.natCast_natAbs]; exact neg_abs_le _
    have hp : r.num ≤ (r.num.natAbs : ℤ) := Int.le_natAbs
    have hb : (r.num.natAbs : ℤ) ≤ 3 := by exact_mod_cast ha
    have hnl : -3 ≤ r.num := by omega
    have hnu : r.num ≤ 3 := by omega
    have hdu : r.den ≤ 3 := by omega
    have hred := r.reduced
    interval_cases hnum : r.num <;> interval_cases hden : r.den
    all_goals norm_num [hnum, hden] at hs
    all_goals norm_num [hnum, hden] at hred
    all_goals (rw [← r.num_div_den, hnum, hden]; norm_num)
  · intro hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      norm_num [RationalHeightBlock, definition_P040L022]

abbrev RationalBlock3 := theorem_P040L040

theorem theorem_P040L055 : RationalHeightBlock 4 = ({1/3, -1/3, 3, -3} : Set ℚ) := by
  ext r
  constructor
  · intro hr
    have hs : r.num.natAbs + r.den = 4 := hr
    have hd := r.den_pos
    have ha : r.num.natAbs ≤ 4 := by omega
    have hn : -(r.num.natAbs : ℤ) ≤ r.num := by
      rw [Int.natCast_natAbs]; exact neg_abs_le _
    have hp : r.num ≤ (r.num.natAbs : ℤ) := Int.le_natAbs
    have hb : (r.num.natAbs : ℤ) ≤ 4 := by exact_mod_cast ha
    have hnl : -4 ≤ r.num := by omega
    have hnu : r.num ≤ 4 := by omega
    have hdu : r.den ≤ 4 := by omega
    have hred := r.reduced
    interval_cases hnum : r.num <;> interval_cases hden : r.den
    all_goals norm_num [hnum, hden] at hs
    all_goals norm_num [hnum, hden] at hred
    all_goals (rw [← r.num_div_den, hnum, hden]; norm_num)
  · intro hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      norm_num [RationalHeightBlock, definition_P040L022]

abbrev RationalBlock4 := theorem_P040L055

theorem theorem_P040L057 : RationalHeightBlock 5 = ({1/4, -1/4, 2/3, -2/3, 3/2, -3/2, 4, -4} : Set ℚ) := by
  ext r
  constructor
  · intro hr
    have hs : r.num.natAbs + r.den = 5 := hr
    have hd := r.den_pos
    have ha : r.num.natAbs ≤ 5 := by omega
    have hn : -(r.num.natAbs : ℤ) ≤ r.num := by
      rw [Int.natCast_natAbs]; exact neg_abs_le _
    have hp : r.num ≤ (r.num.natAbs : ℤ) := Int.le_natAbs
    have hb : (r.num.natAbs : ℤ) ≤ 5 := by exact_mod_cast ha
    have hnl : -5 ≤ r.num := by omega
    have hnu : r.num ≤ 5 := by omega
    have hdu : r.den ≤ 5 := by omega
    have hred := r.reduced
    interval_cases hnum : r.num <;> interval_cases hden : r.den
    all_goals norm_num [hnum, hden] at hs
    all_goals norm_num [hnum, hden] at hred
    all_goals (rw [← r.num_div_den, hnum, hden]; norm_num)
  · intro hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [RationalHeightBlock, definition_P040L022]

abbrev RationalBlock5 := theorem_P040L057

end Abbott.UnderstandingAnalysis.Chapter01
