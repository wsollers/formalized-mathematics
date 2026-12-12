import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.Bounds

/-! Chapter 1 appendix, Steps 1–3: rational cuts, order, and bounded union; PDF 26–27.
This construction does not use real-number completeness. -/
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

def appendix_cut_predicate (s : Set ℚ) : Prop :=
  s.Nonempty ∧ s ≠ Set.univ ∧
  (∀ p ∈ s, ∀ q : ℚ, q < p → q ∈ s) ∧
  ∀ p ∈ s, ∃ r ∈ s, p < r
abbrev IsRationalDedekindCut := @appendix_cut_predicate

@[reducible] def appendix_cut := {s : Set ℚ // appendix_cut_predicate s}
abbrev RationalDedekindCut := @appendix_cut

theorem appendix_cut_nonempty_proper (a : appendix_cut) :
    a.val.Nonempty ∧ a.val ≠ Set.univ := ⟨a.property.1, a.property.2.1⟩
abbrev DedekindCutNonemptyAndProper := @appendix_cut_nonempty_proper

theorem appendix_cut_lower (a : appendix_cut) {p q : ℚ} (hp : p ∈ a.val)
    (hqp : q < p) : q ∈ a.val := a.property.2.2.1 p hp q hqp
abbrev DedekindCutLowerClosure := @appendix_cut_lower

theorem appendix_cut_no_largest (a : appendix_cut) {p : ℚ} (hp : p ∈ a.val) :
    ∃ r ∈ a.val, p < r := a.property.2.2.2 p hp
abbrev DedekindCutHasNoLargestMember := @appendix_cut_no_largest

theorem appendix_cut_member_lt_nonmember (a : appendix_cut) {p q : ℚ}
    (hp : p ∈ a.val) (hq : q ∉ a.val) : p < q := by
  by_contra h
  rcases lt_or_eq_of_le (le_of_not_gt h) with hlt | heq
  · exact hq (appendix_cut_lower a hp hlt)
  · exact hq (heq ▸ hp)
abbrev DedekindCutMemberBelowNonmember := @appendix_cut_member_lt_nonmember

theorem appendix_cut_complement_upper (a : appendix_cut) {r s : ℚ}
    (hr : r ∉ a.val) (hrs : r < s) : s ∉ a.val := by
  intro hs
  exact hr (appendix_cut_lower a hs hrs)
abbrev DedekindCutComplementUpperClosure := @appendix_cut_complement_upper

theorem helper_rational_lower_ray_cut (q : ℚ) : appendix_cut_predicate (Set.Iio q) := by
  refine ⟨⟨q - 1, by simp⟩, ?_, ?_, ?_⟩
  · intro h
    have : q ∈ Set.Iio q := h.symm ▸ Set.mem_univ q
    exact (lt_irrefl q) this
  · intro p hp r hr
    exact lt_trans hr hp
  · intro p hp
    obtain ⟨r, hpr, hrq⟩ := exists_between (show p < q from hp)
    exact ⟨r, hrq, hpr⟩
abbrev RationalLowerRaysAreCuts := @helper_rational_lower_ray_cut

def appendix_cut_order (a b : appendix_cut) : Prop := a.val ⊂ b.val
abbrev DedekindCutStrictInclusion := @appendix_cut_order

theorem helper_cut_order_agrees (a b : appendix_cut) :
    appendix_cut_order a b ↔ a < b := Iff.rfl
abbrev DedekindCutOrderAgreesWithSubtype := @helper_cut_order_agrees

theorem appendix_cut_order_trans {a b c : appendix_cut} (hab : a < b) (hbc : b < c) :
    a < c := lt_trans hab hbc
abbrev DedekindCutOrderTransitive := @appendix_cut_order_trans

theorem appendix_cut_order_exclusive (a b : appendix_cut) :
    (a < b → a ≠ b ∧ ¬ b < a) ∧ (a = b → ¬ a < b ∧ ¬ b < a) := by
  constructor
  · intro h
    exact ⟨ne_of_lt h, not_lt_of_ge h.le⟩
  · rintro rfl
    exact ⟨lt_irrefl _, lt_irrefl _⟩
abbrev DedekindCutOrderAlternativesExclusive := @appendix_cut_order_exclusive

theorem appendix_cut_reverse_subset {a b : appendix_cut} (h : ¬ a ≤ b) : b ≤ a := by
  classical
  change ¬ a.val ⊆ b.val at h
  obtain ⟨p, hpa, hpb⟩ := Set.not_subset.mp h
  intro q hqb
  exact appendix_cut_lower a hpa (appendix_cut_member_lt_nonmember b hqb hpb)
abbrev DedekindCutsComparableByInclusion := @appendix_cut_reverse_subset

theorem appendix_cut_trichotomy (a b : appendix_cut) : a < b ∨ a = b ∨ b < a := by
  classical
  by_cases hab : a ≤ b
  · by_cases hba : b ≤ a
    · exact Or.inr (Or.inl (le_antisymm hab hba))
    · exact Or.inl (lt_iff_le_not_ge.mpr ⟨hab, hba⟩)
  · exact Or.inr (Or.inr (lt_iff_le_not_ge.mpr ⟨appendix_cut_reverse_subset hab, hab⟩))
abbrev DedekindCutTrichotomy := @appendix_cut_trichotomy

theorem appendix_step_2 : StrictTotalOrderRelation appendix_cut (· < ·) where
  trichotomous := by
    intro a b hab hba
    rcases appendix_cut_trichotomy a b with h | h | h
    · exact (hab h).elim
    · exact h
    · exact (hba h).elim
  trans := fun _ _ _ => appendix_cut_order_trans
abbrev DedekindCutsFormAnOrderedSet := @appendix_step_2

def appendix_cut_union (A : Set appendix_cut) : Set ℚ := {p | ∃ a ∈ A, p ∈ a.val}
abbrev UnionOfDedekindCuts := @appendix_cut_union

theorem appendix_cut_union_is_cut (A : Set appendix_cut) (hne : A.Nonempty)
    (hb : BddAbove A) : appendix_cut_predicate (appendix_cut_union A) := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨p, hp⟩ := a.property.1
  obtain ⟨b, hb⟩ := hb
  refine ⟨⟨p, a, ha, hp⟩, ?_, ?_, ?_⟩
  · intro h
    apply b.property.2.1
    apply Set.eq_univ_of_forall
    intro q
    have hq : q ∈ appendix_cut_union A := h.symm ▸ Set.mem_univ q
    obtain ⟨c, hc, hqc⟩ := hq
    exact hb hc hqc
  · rintro q ⟨c, hc, hqc⟩ r hrq
    exact ⟨c, hc, appendix_cut_lower c hqc hrq⟩
  · rintro q ⟨c, hc, hqc⟩
    obtain ⟨r, hrc, hqr⟩ := appendix_cut_no_largest c hqc
    exact ⟨r, ⟨c, hc, hrc⟩, hqr⟩
abbrev BoundedNonemptyUnionIsDedekindCut := @appendix_cut_union_is_cut

def appendix_union_cut (A : Set appendix_cut) (hne : A.Nonempty) (hb : BddAbove A) :
    appendix_cut := ⟨appendix_cut_union A, appendix_cut_union_is_cut A hne hb⟩
abbrev DedekindSupremumCut := @appendix_union_cut

theorem appendix_union_upper_bound (A : Set appendix_cut) (hne : A.Nonempty)
    (hb : BddAbove A) : appendix_union_cut A hne hb ∈ upperBounds A := by
  intro a ha p hp
  exact ⟨a, ha, hp⟩
abbrev DedekindUnionIsUpperBound := @appendix_union_upper_bound

theorem appendix_below_union_not_upper (A : Set appendix_cut) (hne : A.Nonempty)
    (hb : BddAbove A) {d : appendix_cut} (hd : d < appendix_union_cut A hne hb) :
    d ∉ upperBounds A := by
  intro hu
  have hle : appendix_union_cut A hne hb ≤ d := by
    rintro p ⟨a, ha, hp⟩
    exact hu ha hp
  exact (not_le_of_gt hd) hle
abbrev CutBelowUnionIsNotUpperBound := @appendix_below_union_not_upper

theorem appendix_union_is_lub (A : Set appendix_cut) (hne : A.Nonempty) (hb : BddAbove A) :
    IsLUB A (appendix_union_cut A hne hb) := by
  refine ⟨appendix_union_upper_bound A hne hb, ?_⟩
  intro d hd p hp
  obtain ⟨a, ha, hpa⟩ := hp
  exact hd ha hpa
abbrev DedekindUnionIsLeastUpperBound := @appendix_union_is_lub

theorem appendix_step_3 : LeastUpperBoundProperty appendix_cut := by
  intro A hne hb
  exact ⟨appendix_union_cut A hne hb, appendix_union_is_lub A hne hb⟩
abbrev DedekindCutsHaveLeastUpperBoundProperty := @appendix_step_3

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter01
