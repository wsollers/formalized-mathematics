import OSearcoid.MetricSpaces.Chapter02.Diameter
import Mathlib.Data.EReal.Inv
import Mathlib.Data.PNat.Basic
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Tactic

noncomputable section
namespace OSearcoid.MetricSpaces.AppendixB

open Set Chapter02

abbrev definition_b_7_1_real := EReal
abbrev ExtendedRealLine := definition_b_7_1_real

abbrev definition_b_7_1_natural := WithTop ℕ+
abbrev ExtendedCountingNumbers := definition_b_7_1_natural

theorem definition_b_7_1_order (s : EReal) :
    (s = ⊥ ∨ (∃ r : ℝ, s = r) ∨ s = ⊤) ∧
    (s ≠ ⊥ → ⊥ < s) ∧ (s ≠ ⊤ → s < ⊤) ∧
    (∀ r : ℝ, ⊥ < (r : EReal) ∧ (r : EReal) < ⊤) := by
  refine ⟨?_, bot_lt_iff_ne_bot.mpr, lt_top_iff_ne_top.mpr,
    fun r => ⟨EReal.bot_lt_coe r, EReal.coe_lt_top r⟩⟩
  cases s using EReal.rec with
  | bot => exact Or.inl rfl
  | coe r => exact Or.inr (Or.inl ⟨r, rfl⟩)
  | top => exact Or.inr (Or.inr rfl)
abbrev ExtendedOrderAndEndpoints := definition_b_7_1_order

def definition_b_7_1_sum (a b : EReal) : Option EReal :=
  if (a = ⊤ ∧ b = ⊥) ∨ (a = ⊥ ∧ b = ⊤) then none else some (a + b)
abbrev PartialSumOfExtendedReals := definition_b_7_1_sum

def definition_b_7_1_product (a b : EReal) : Option EReal :=
  if (a = 0 ∧ (b = ⊥ ∨ b = ⊤)) ∨ (b = 0 ∧ (a = ⊥ ∨ a = ⊤))
  then none else some (a * b)
abbrev PartialProductOfExtendedReals := definition_b_7_1_product

theorem p274_l08 (s : EReal) :
    (s ≠ ⊥ → PartialSumOfExtendedReals s ⊤ = some ⊤ ∧
      PartialSumOfExtendedReals ⊤ s = some ⊤) ∧
    (s ≠ ⊤ → PartialSumOfExtendedReals s ⊥ = some ⊥ ∧
      PartialSumOfExtendedReals ⊥ s = some ⊥) := by
  constructor
  · intro allowed
    simp [PartialSumOfExtendedReals, definition_b_7_1_sum, allowed,
      EReal.top_add_of_ne_bot allowed, EReal.add_top_of_ne_bot allowed]
  · intro allowed
    simp [PartialSumOfExtendedReals, definition_b_7_1_sum, allowed]
abbrev InfinityAdditionTable := p274_l08

theorem p274_l10 (s : EReal) :
    (0 < s → PartialProductOfExtendedReals s ⊤ = some ⊤ ∧
      PartialProductOfExtendedReals ⊤ s = some ⊤ ∧
      PartialProductOfExtendedReals s ⊥ = some ⊥ ∧
      PartialProductOfExtendedReals ⊥ s = some ⊥) ∧
    (s < 0 → PartialProductOfExtendedReals s ⊤ = some ⊥ ∧
      PartialProductOfExtendedReals ⊤ s = some ⊥ ∧
      PartialProductOfExtendedReals s ⊥ = some ⊤ ∧
      PartialProductOfExtendedReals ⊥ s = some ⊤) := by
  constructor
  · intro positive
    simp [PartialProductOfExtendedReals, definition_b_7_1_product, positive.ne',
      EReal.top_mul_of_pos positive, EReal.mul_top_of_pos positive,
      EReal.bot_mul_of_pos positive, EReal.mul_bot_of_pos positive]
  · intro negative
    simp [PartialProductOfExtendedReals, definition_b_7_1_product, negative.ne,
      EReal.top_mul_of_neg negative, EReal.mul_top_of_neg negative,
      EReal.bot_mul_of_neg negative, EReal.mul_bot_of_neg negative]
abbrev InfinityMultiplicationTable := p274_l10

theorem p274_l21 : (⊤ : EReal).abs = ⊤ ∧ (⊥ : EReal).abs = ⊤ :=
  ⟨EReal.abs_top, EReal.abs_bot⟩
abbrev BothInfiniteMagnitudes := p274_l21

theorem definition_b_7_2 : sInf (∅ : Set EReal) = ⊤ ∧ sSup (∅ : Set EReal) = ⊥ :=
  ⟨sInf_empty, sSup_empty⟩
abbrev EmptyExtendedBounds := definition_b_7_2

theorem p274_l27 {S : Set ℝ} (inhabited : S.Nonempty) (bounded : BddBelow S) :
    IsGLB S (-sSup ((fun x => -x) '' S)) := by
  obtain ⟨lower, bound⟩ := bounded
  have upper : BddAbove ((fun x => -x) '' S) := by
    refine ⟨-lower, ?_⟩
    rintro _ ⟨x, member, rfl⟩
    exact neg_le_neg (bound member)
  have sharp := isLUB_csSup (inhabited.image (fun x => -x)) upper
  refine ⟨fun x member => neg_le.mp (sharp.1 (mem_image_of_mem _ member)), ?_⟩
  intro other below
  apply le_neg.mpr
  apply sharp.2
  rintro _ ⟨x, member, rfl⟩
  exact neg_le_neg (below member)
abbrev InfimumFromNegatedSupremum := @p274_l27

theorem p274_l30 (S : Set EReal) : ⊥ ∈ lowerBounds S ∧ ⊤ ∈ upperBounds S :=
  ⟨fun _ _ => bot_le, fun _ _ => le_top⟩
abbrev UniversalExtendedBounds := p274_l30

theorem theorem_b_7_3 (S : Set EReal) : IsLUB S (sSup S) ∧ IsGLB S (sInf S) :=
  ⟨isLUB_sSup S, isGLB_sInf S⟩
abbrev AllExtendedSetsHaveSharpBounds := theorem_b_7_3

theorem p274_l39 : sSup (∅ : Set EReal) < sInf (∅ : Set EReal) ∧
    ∀ S : Set EReal, S.Nonempty → sInf S ≤ sSup S := by
  refine ⟨by simp, ?_⟩
  rintro S ⟨x, member⟩
  exact (sInf_le member).trans (le_sSup member)
abbrev EmptySetReversesEndpointOrder := p274_l39

theorem theorem_b_7_4 {A B : Set EReal} (left : A.Nonempty) (_right : B.Nonempty)
    (included : A ⊆ B) : sInf B ≤ sInf A ∧ sInf A ≤ sSup A ∧ sSup A ≤ sSup B :=
  ⟨sInf_le_sInf included, p274_l39.2 A left, sSup_le_sSup included⟩
abbrev NestedSetsHaveNestedBounds := @theorem_b_7_4

abbrev definition_b_8_1_segment (k : ℕ+) := Icc (1 : ℕ+) k
abbrev InitialCountingSegment := definition_b_8_1_segment

abbrev definition_b_8_1_positive := Ioi (0 : ℝ)
abbrev PositiveRealRay := definition_b_8_1_positive
abbrev definition_b_8_1_negative := Iio (0 : ℝ)
abbrev NegativeRealRay := definition_b_8_1_negative
abbrev definition_b_8_1_nonnegative := Ici (0 : ℝ)
abbrev NonnegativeRealRay := definition_b_8_1_nonnegative
abbrev definition_b_8_1_nonpositive := Iic (0 : ℝ)
abbrev NonpositiveRealRay := definition_b_8_1_nonpositive

def definition_b_8_2 (S : Set ℝ) : Prop :=
  S.Nonempty ∧ ∀ x : ℝ, lowerEnd S < x → (x : EReal) < upperEnd S → x ∈ S
abbrev RealInterval := definition_b_8_2

theorem p275_l21 {S : Set ℝ} : RealInterval S ↔ S.Nonempty ∧ S.OrdConnected := by
  constructor
  · rintro ⟨inhabited, interior⟩
    refine ⟨inhabited, ordConnected_of_Ioo ?_⟩
    intro a left b right _ x between
    exact interior x ((lowerEnd_le left).trans_lt (EReal.coe_lt_coe_iff.mpr between.1))
      ((EReal.coe_lt_coe_iff.mpr between.2).trans_le (le_upperEnd right))
  · rintro ⟨inhabited, connected⟩
    refine ⟨inhabited, fun x lower upper => ?_⟩
    simp only [lowerEnd, upperEnd, iInf_lt_iff, lt_iSup_iff, EReal.coe_lt_coe_iff] at lower upper
    obtain ⟨a, memberA, below⟩ := lower
    obtain ⟨b, memberB, above⟩ := upper
    exact connected.out memberA memberB ⟨below.le, above.le⟩
abbrev IntervalsAreNonemptyOrderConnectedSets := @p275_l21

theorem p275_l22 {S : Set ℝ} : RealInterval S ↔
    (∃ a, S = {a}) ∨
    (∃ a b, a < b ∧ (S = Ioo a b ∨ S = Ico a b ∨ S = Ioc a b ∨ S = Icc a b)) ∨
    (∃ a, S = Ioi a ∨ S = Ici a) ∨ (∃ b, S = Iio b ∨ S = Iic b) ∨ S = univ := by
  constructor
  · rintro ⟨⟨point, member⟩, interior⟩
    have ends : ∀ x ∈ S, lowerEnd S ≤ x ∧ (x : EReal) ≤ upperEnd S :=
      fun _ inside => ⟨lowerEnd_le inside, le_upperEnd inside⟩
    have bounds := ends point member
    have lowerCases : lowerEnd S = ⊥ ∨ ∃ a : ℝ, lowerEnd S = a := by
      rcases (definition_b_7_1_order (lowerEnd S)).1 with low | finite | high
      · exact Or.inl low
      · exact Or.inr finite
      · exact ((EReal.coe_lt_top point).not_ge (high ▸ bounds.1)).elim
    have upperCases : (∃ b : ℝ, upperEnd S = b) ∨ upperEnd S = ⊤ := by
      rcases (definition_b_7_1_order (upperEnd S)).1 with low | finite | high
      · exact ((EReal.bot_lt_coe point).not_ge (low ▸ bounds.2)).elim
      · exact Or.inl finite
      · exact Or.inr high
    rcases lowerCases with low | ⟨a, low⟩ <;> rcases upperCases with ⟨b, high⟩ | high <;>
      simp only [low, high, EReal.coe_le_coe_iff, EReal.coe_lt_coe_iff, bot_le,
        le_top, EReal.bot_lt_coe, EReal.coe_lt_top, and_true, true_and,
        true_implies] at bounds ends interior
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨b, ?_⟩)))
      by_cases endpoint : b ∈ S
      · right; ext x; rw [mem_Iic]; grind
      · left; ext x; rw [mem_Iio]; grind
    · exact Or.inr (Or.inr (Or.inr (Or.inr (eq_univ_of_forall interior))))
    · rcases (bounds.1.trans bounds.2).eq_or_lt with equal | ordered
      · left; use a; ext x; rw [mem_singleton_iff]; grind
      refine Or.inr (Or.inl ⟨a, b, ordered, ?_⟩)
      by_cases left : a ∈ S <;> by_cases right : b ∈ S
      · right; right; right; ext x; rw [mem_Icc]; grind
      · right; left; ext x; rw [mem_Ico]; grind
      · right; right; left; ext x; rw [mem_Ioc]; grind
      · left; ext x; rw [mem_Ioo]; grind
    · refine Or.inr (Or.inr (Or.inl ⟨a, ?_⟩))
      by_cases endpoint : a ∈ S
      · right; ext x; rw [mem_Ici]; grind
      · left; ext x; rw [mem_Ioi]; grind
  · rw [p275_l21]
    rintro (⟨a, rfl⟩ | ⟨a, b, ordered, rfl | rfl | rfl | rfl⟩ |
      ⟨a, rfl | rfl⟩ | ⟨b, rfl | rfl⟩ | rfl)
    · exact ⟨singleton_nonempty _, inferInstance⟩
    · exact ⟨nonempty_Ioo.mpr ordered, inferInstance⟩
    · exact ⟨nonempty_Ico.mpr ordered, inferInstance⟩
    · exact ⟨nonempty_Ioc.mpr ordered, inferInstance⟩
    · exact ⟨nonempty_Icc.mpr ordered.le, inferInstance⟩
    · exact ⟨nonempty_Ioi, inferInstance⟩
    · exact ⟨nonempty_Ici, inferInstance⟩
    · exact ⟨nonempty_Iio, inferInstance⟩
    · exact ⟨nonempty_Iic, inferInstance⟩
    · exact ⟨univ_nonempty, inferInstance⟩
abbrev TenFormsOfRealInterval := @p275_l22

theorem p275_l23 (a : ℝ) : Icc a a = {a} := Icc_self a
abbrev DegenerateIntervalIsSingleton := p275_l23

end OSearcoid.MetricSpaces.AppendixB
