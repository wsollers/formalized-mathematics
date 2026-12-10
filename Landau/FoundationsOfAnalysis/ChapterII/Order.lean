import Landau.FoundationsOfAnalysis.ChapterII.Fractions

/-!
# Ordering fractions

Source: SRC-000372, Chapter II §2, printed pp. 21–25 (PDF 35–39).
The subscripted comparisons are defined by cross products. In particular,
`≤ₑ` means less than or *equivalent*, not less than or identical as pairs.
No lexicographic order on pairs is used.
-/

set_option autoImplicit false

namespace Landau.FoundationsOfAnalysis.ChapterII

local infix:50 " ∼ " => definition_8

/-- Definition 9, printed p. 21 (PDF 35). -/
def definition_9 (x y : Fraction) : Prop := x.1 * y.2 > y.1 * x.2
abbrev FractionGreaterThan := definition_9

/-- Definition 10, printed p. 21 (PDF 35). -/
def definition_10 (x y : Fraction) : Prop := x.1 * y.2 < y.1 * x.2
abbrev FractionLessThan := definition_10

local infix:50 " >ₑ " => definition_9
local infix:50 " <ₑ " => definition_10

theorem theorem_41 (x y : Fraction) : ExactlyOneOfThree (x ∼ y) (x >ₑ y) (x <ₑ y) :=
  ChapterI.theorem_10 (x.1 * y.2) (y.1 * x.2)
abbrev FractionOrderTrichotomy := theorem_41

theorem theorem_42 {x y : Fraction} (h : x >ₑ y) : y <ₑ x := h
abbrev FractionGreaterThanReverses := @theorem_42

theorem theorem_43 {x y : Fraction} (h : x <ₑ y) : y >ₑ x := h
abbrev FractionLessThanReverses := @theorem_43

/-- Theorem 44, printed p. 22 (PDF 36). All four fractions are arbitrary pairs. -/
theorem theorem_44 {x y z u : Fraction}
    (hxy : x >ₑ y) (hxz : x ∼ z) (hyu : y ∼ u) : z >ₑ u := by
  change x.1 * y.2 > y.1 * x.2 at hxy
  change x.1 * z.2 = z.1 * x.2 at hxz
  change y.1 * u.2 = u.1 * y.2 at hyu
  change z.1 * u.2 > u.1 * z.2
  have rearranged : (y.1 * x.2) * (z.1 * u.2) = (u.1 * z.2) * (x.1 * y.2) := by
    calc
      (y.1 * x.2) * (z.1 * u.2) = (y.1 * u.2) * (z.1 * x.2) :=
        Section1.FourFactorRearrangement _ _ _ _
      _ = (u.1 * y.2) * (x.1 * z.2) := by rw [hyu, ← hxz]
      _ = (u.1 * z.2) * (x.1 * y.2) := Section1.FourFactorRearrangement _ _ _ _
  apply (ChapterI.theorem_33 _ _ (y.1 * x.2)).1
  rw [ChapterI.theorem_29 (z.1 * u.2) (y.1 * x.2), rearranged,
    ChapterI.theorem_29 (u.1 * z.2) (x.1 * y.2),
    ChapterI.theorem_29 (u.1 * z.2) (y.1 * x.2)]
  exact (ChapterI.theorem_32 _ _ (u.1 * z.2)).1 hxy
abbrev FractionGreaterThanRespectsEquivalence := @theorem_44

theorem theorem_45 {x y z u : Fraction}
    (hxy : x <ₑ y) (hxz : x ∼ z) (hyu : y ∼ u) : z <ₑ u :=
  theorem_44 (x := y) (y := x) (z := u) (u := z) hxy hyu hxz
abbrev FractionLessThanRespectsEquivalence := @theorem_45

namespace Section2

/-- Preliminary remark to Theorem 44: all representatives have the same strict comparison. -/
theorem unnumbered_supporting_result_p036_l023_o01 {x y : Fraction} (h : x >ₑ y) :
    ∀ z u, Section1.FractionEquivalenceClass x z →
      Section1.FractionEquivalenceClass y u → z >ₑ u := by
  intro z u hz hu
  exact theorem_44 h (theorem_38 hz) (theorem_38 hu)
abbrev GreaterThanIsIndependentOfRepresentatives := @unnumbered_supporting_result_p036_l023_o01

/-- Preliminary remark to Theorem 45, with the reversed comparison. -/
theorem unnumbered_supporting_result_p036_l058_o01 {x y : Fraction} (h : x <ₑ y) :
    ∀ z u, Section1.FractionEquivalenceClass x z →
      Section1.FractionEquivalenceClass y u → z <ₑ u := by
  intro z u hz hu
  exact theorem_45 h (theorem_38 hz) (theorem_38 hu)
abbrev LessThanIsIndependentOfRepresentatives := @unnumbered_supporting_result_p036_l058_o01

end Section2

/-- Definition 11, printed p. 23 (PDF 37). -/
def definition_11 (x y : Fraction) : Prop := x >ₑ y ∨ x ∼ y
abbrev FractionGreaterOrEquivalent := definition_11

/-- Definition 12, printed p. 23 (PDF 37). -/
def definition_12 (x y : Fraction) : Prop := x <ₑ y ∨ x ∼ y
abbrev FractionLessOrEquivalent := definition_12

local infix:50 " ≥ₑ " => definition_11
local infix:50 " ≤ₑ " => definition_12

theorem theorem_46 {x y z u : Fraction}
    (hxy : x ≥ₑ y) (hxz : x ∼ z) (hyu : y ∼ u) : z ≥ₑ u := by
  rcases hxy with h | h
  · exact Or.inl (theorem_44 h hxz hyu)
  · exact Or.inr (theorem_39 (theorem_38 hxz) (theorem_39 h hyu))
abbrev FractionGreaterOrEquivalentRespectsEquivalence := @theorem_46

theorem theorem_47 {x y z u : Fraction}
    (hxy : x ≤ₑ y) (hxz : x ∼ z) (hyu : y ∼ u) : z ≤ₑ u := by
  rcases hxy with h | h
  · exact Or.inl (theorem_45 h hxz hyu)
  · exact Or.inr (theorem_39 (theorem_38 hxz) (theorem_39 h hyu))
abbrev FractionLessOrEquivalentRespectsEquivalence := @theorem_47

theorem theorem_48 {x y : Fraction} (h : x ≥ₑ y) : y ≤ₑ x := by
  rcases h with h | h
  · exact Or.inl (theorem_42 h)
  · exact Or.inr (theorem_38 h)
abbrev FractionGreaterOrEquivalentReverses := @theorem_48

theorem theorem_49 {x y : Fraction} (h : x ≤ₑ y) : y ≥ₑ x := by
  rcases h with h | h
  · exact Or.inl (theorem_43 h)
  · exact Or.inr (theorem_38 h)
abbrev FractionLessOrEquivalentReverses := @theorem_49

/-- Theorem 50, printed p. 24 (PDF 38). -/
theorem theorem_50 {x y z : Fraction} (hxy : x <ₑ y) (hyz : y <ₑ z) : x <ₑ z := by
  have hprod := ChapterI.theorem_34 hyz hxy
  have left_eq : (z.1 * y.2) * (y.1 * x.2) = (z.1 * x.2) * (y.1 * y.2) :=
    Section1.FourFactorRearrangement _ _ _ _
  have right_eq : (y.1 * z.2) * (x.1 * y.2) = (x.1 * z.2) * (y.1 * y.2) := by
    apply ChapterI.natural_ext
    simp only [ChapterI.mul_val, Nat.mul_comm, Nat.mul_left_comm]
  change (z.1 * y.2) * (y.1 * x.2) > (y.1 * z.2) * (x.1 * y.2) at hprod
  rw [left_eq, right_eq] at hprod
  exact (ChapterI.theorem_33 _ _ (y.1 * y.2)).1 hprod
abbrev FractionStrictOrderIsTransitive := @theorem_50

theorem theorem_51 {x y z : Fraction}
    (h : (x ≤ₑ y ∧ y <ₑ z) ∨ (x <ₑ y ∧ y ≤ₑ z)) : x <ₑ z := by
  rcases h with ⟨hxy, hyz⟩ | ⟨hxy, hyz⟩
  · rcases hxy with hxy | hxy
    · exact theorem_50 hxy hyz
    · exact theorem_45 hyz (theorem_38 hxy) (theorem_37 z)
  · rcases hyz with hyz | hyz
    · exact theorem_50 hxy hyz
    · exact theorem_45 hxy (theorem_37 x) hyz
abbrev FractionMixedOrderIsTransitive := @theorem_51

theorem theorem_52 {x y z : Fraction} (hxy : x ≤ₑ y) (hyz : y ≤ₑ z) : x ≤ₑ z := by
  rcases hxy with hxy | hxy
  · exact Or.inl (theorem_51 (Or.inr ⟨hxy, hyz⟩))
  · rcases hyz with hyz | hyz
    · exact Or.inl (theorem_51 (Or.inl ⟨Or.inr hxy, hyz⟩))
    · exact Or.inr (theorem_39 hxy hyz)
abbrev FractionNonStrictOrderIsTransitive := @theorem_52

theorem theorem_53 (x : Fraction) : ∃ z, z >ₑ x := by
  refine ⟨(x.1 + x.1, x.2), ?_⟩
  have hp := (x.1 * x.2).positive
  simp only [ChapterI.mul_val] at hp
  change (x.1 + x.1) * x.2 > x.1 * x.2
  simp only [ChapterI.lt_iff_val, ChapterI.mul_val, ChapterI.add_val, Nat.add_mul]
  omega
abbrev LargerFractionExists := theorem_53

theorem theorem_54 (x : Fraction) : ∃ z, z <ₑ x := by
  refine ⟨(x.1, x.2 + x.2), ?_⟩
  have hp := (x.1 * x.2).positive
  simp only [ChapterI.mul_val] at hp
  change x.1 * x.2 < x.1 * (x.2 + x.2)
  simp only [ChapterI.lt_iff_val, ChapterI.mul_val, ChapterI.add_val, Nat.mul_add]
  omega
abbrev SmallerFractionExists := theorem_54

/-- Theorem 55 uses Landau's mediant, which stays in the positive domain. -/
theorem theorem_55 {x y : Fraction} (h : x <ₑ y) : ∃ z, x <ₑ z ∧ z <ₑ y := by
  refine ⟨(x.1 + y.1, x.2 + y.2), ?_⟩
  change x.1 * y.2 < y.1 * x.2 at h
  rw [ChapterI.lt_iff_val] at h
  simp only [ChapterI.mul_val] at h
  change x.1 * (x.2 + y.2) < (x.1 + y.1) * x.2 ∧
    (x.1 + y.1) * y.2 < y.1 * (x.2 + y.2)
  simp only [ChapterI.lt_iff_val, ChapterI.mul_val, ChapterI.add_val, Nat.mul_add, Nat.add_mul]
  omega
abbrev FractionOrderIsDense := @theorem_55

end Landau.FoundationsOfAnalysis.ChapterII
