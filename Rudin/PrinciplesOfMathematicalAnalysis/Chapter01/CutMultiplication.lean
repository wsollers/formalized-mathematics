import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.CutOrder

/-! Chapter 1 appendix, Step 6: positive cuts and the multiplicative axioms. -/
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

@[reducible] def appendix_positive_cut := {a : appendix_cut // appendix_cut_zero < a}
abbrev PositiveDedekindCut := @appendix_positive_cut

theorem helper_cut_positive_iff (a : appendix_cut) :
    appendix_cut_zero < a ↔ ∃ r ∈ a.val, (0 : ℚ) < r := by
  constructor
  · intro ha
    have hn : ¬ a.val ⊆ appendix_cut_zero.val := (lt_iff_le_not_ge.mp ha).2
    obtain ⟨p, hp, hn⟩ := Set.not_subset.mp hn
    obtain ⟨r, hr, hpr⟩ := appendix_cut_no_largest a hp
    change ¬ p < 0 at hn
    exact ⟨r, hr, lt_of_le_of_lt (le_of_not_gt hn) hpr⟩
  · rintro ⟨r, hr, hpos⟩
    refine lt_iff_le_not_ge.mpr ⟨?_, ?_⟩
    · intro p hp
      exact appendix_cut_lower a hr (lt_trans (show p < 0 from hp) hpos)
    · intro h
      exact (not_lt_of_ge hpos.le) (h hr)
abbrev PositiveCutContainsPositiveRational := @helper_cut_positive_iff

theorem helper_positive_member_above (a : appendix_positive_cut) {p : ℚ} (hp : p ∈ a.val.val) :
    ∃ r ∈ a.val.val, p < r ∧ 0 < r := by
  obtain ⟨u, hu, hpos⟩ := (helper_cut_positive_iff a.val).mp a.property
  have hm : max p u ∈ a.val.val := by
    rcases le_total p u with h | h
    · simpa [max_eq_right h] using hu
    · simpa [max_eq_left h] using hp
  obtain ⟨r, hr, hmr⟩ := appendix_cut_no_largest a.val hm
  exact ⟨r, hr, lt_of_le_of_lt (le_max_left _ _) hmr,
    hpos.trans (lt_of_le_of_lt (le_max_right _ _) hmr)⟩
abbrev PositiveCutMemberHasPositiveLargerMember := @helper_positive_member_above

def appendix_cut_product_set (a b : appendix_cut) : Set ℚ :=
  {p | ∃ r ∈ a.val, ∃ s ∈ b.val, 0 < r ∧ 0 < s ∧ p ≤ r * s}
abbrev PositiveCutProductSet := @appendix_cut_product_set

theorem appendix_positive_product_is_cut (a b : appendix_positive_cut) :
    appendix_cut_predicate (appendix_cut_product_set a.val b.val) := by
  obtain ⟨r, hr, hr0⟩ := (helper_cut_positive_iff a.val).mp a.property
  obtain ⟨s, hs, hs0⟩ := (helper_cut_positive_iff b.val).mp b.property
  obtain ⟨u, hu⟩ := (Set.ne_univ_iff_exists_notMem a.val.val).mp a.val.property.2.1
  obtain ⟨v, hv⟩ := (Set.ne_univ_iff_exists_notMem b.val.val).mp b.val.property.2.1
  have hu0 := hr0.trans (appendix_cut_member_lt_nonmember a.val hr hu)
  have hv0 := hs0.trans (appendix_cut_member_lt_nonmember b.val hs hv)
  refine ⟨⟨r * s, r, hr, s, hs, hr0, hs0, le_rfl⟩, ?_, ?_, ?_⟩
  · intro h
    have hm : u * v ∈ appendix_cut_product_set a.val b.val := h.symm ▸ Set.mem_univ _
    obtain ⟨x, hx, y, hy, hx0, hy0, hxy⟩ := hm
    have hxu := appendix_cut_member_lt_nonmember a.val hx hu
    have hyv := appendix_cut_member_lt_nonmember b.val hy hv
    exact (not_le_of_gt (mul_lt_mul hxu hyv.le hy0 hu0.le)) hxy
  · rintro p ⟨x, hx, y, hy, hx0, hy0, hp⟩ q hqp
    exact ⟨x, hx, y, hy, hx0, hy0, hqp.le.trans hp⟩
  · rintro p ⟨x, hx, y, hy, hx0, hy0, hp⟩
    obtain ⟨t, ht, hxt⟩ := appendix_cut_no_largest a.val hx
    exact ⟨t * y, ⟨t, ht, y, hy, hx0.trans hxt, hy0, le_rfl⟩,
      lt_of_le_of_lt hp (mul_lt_mul_of_pos_right hxt hy0)⟩
abbrev PositiveCutProductIsCut := @appendix_positive_product_is_cut

theorem appendix_positive_product_positive (a b : appendix_positive_cut) :
    appendix_cut_zero < (⟨appendix_cut_product_set a.val b.val,
      appendix_positive_product_is_cut a b⟩ : appendix_cut) := by
  apply (helper_cut_positive_iff _).mpr
  obtain ⟨r, hr, hr0⟩ := (helper_cut_positive_iff a.val).mp a.property
  obtain ⟨s, hs, hs0⟩ := (helper_cut_positive_iff b.val).mp b.property
  exact ⟨r * s, ⟨r, hr, s, hs, hr0, hs0, le_rfl⟩, mul_pos hr0 hs0⟩
abbrev ProductOfPositiveCutsIsPositive := @appendix_positive_product_positive

def appendix_positive_mul (a b : appendix_positive_cut) : appendix_positive_cut :=
  ⟨⟨appendix_cut_product_set a.val b.val, appendix_positive_product_is_cut a b⟩,
    appendix_positive_product_positive a b⟩
abbrev PositiveDedekindMultiplication := @appendix_positive_mul

def appendix_cut_one : appendix_cut := ⟨Set.Iio 1, helper_rational_lower_ray_cut 1⟩
abbrev DedekindUnitCut := @appendix_cut_one

theorem appendix_cut_one_positive : appendix_cut_zero < appendix_cut_one := by
  apply (helper_cut_positive_iff _).mpr
  exact ⟨1 / 2, by norm_num [appendix_cut_one], by norm_num⟩
abbrev DedekindUnitCutPositive := @appendix_cut_one_positive

def appendix_positive_one : appendix_positive_cut := ⟨appendix_cut_one, appendix_cut_one_positive⟩
abbrev PositiveDedekindUnit := @appendix_positive_one

theorem appendix_positive_mul_comm (a b : appendix_positive_cut) :
    appendix_positive_mul a b = appendix_positive_mul b a := by
  apply Subtype.ext; apply Subtype.ext; apply Set.ext
  intro p
  constructor <;> rintro ⟨r, hr, s, hs, hr0, hs0, hp⟩
  · exact ⟨s, hs, r, hr, hs0, hr0, by simpa only [mul_comm] using hp⟩
  · exact ⟨s, hs, r, hr, hs0, hr0, by simpa only [mul_comm] using hp⟩
abbrev PositiveDedekindMultiplicationCommutative := @appendix_positive_mul_comm

theorem appendix_positive_mul_assoc (a b c : appendix_positive_cut) :
    appendix_positive_mul (appendix_positive_mul a b) c =
      appendix_positive_mul a (appendix_positive_mul b c) := by
  apply Subtype.ext; apply Subtype.ext; apply Set.ext
  intro p
  constructor
  · rintro ⟨r, ⟨u, hu, v, hv, hu0, hv0, hr⟩, s, hs, hr0, hs0, hp⟩
    refine ⟨u, hu, v * s, ⟨v, hv, s, hs, hv0, hs0, le_rfl⟩,
      hu0, mul_pos hv0 hs0, ?_⟩
    calc p ≤ r * s := hp
         _ ≤ (u * v) * s := mul_le_mul_of_nonneg_right hr hs0.le
         _ = u * (v * s) := mul_assoc _ _ _
  · rintro ⟨r, hr, s, ⟨u, hu, v, hv, hu0, hv0, hs⟩, hr0, hs0, hp⟩
    refine ⟨r * u, ⟨r, hr, u, hu, hr0, hu0, le_rfl⟩,
      v, hv, mul_pos hr0 hu0, hv0, ?_⟩
    calc p ≤ r * s := hp
         _ ≤ r * (u * v) := mul_le_mul_of_nonneg_left hs hr0.le
         _ = (r * u) * v := (mul_assoc _ _ _).symm
abbrev PositiveDedekindMultiplicationAssociative := @appendix_positive_mul_assoc

theorem helper_positive_mul_one (a : appendix_positive_cut) :
    appendix_positive_mul a appendix_positive_one = a := by
  apply Subtype.ext; apply Subtype.ext; apply Set.ext
  intro p
  constructor
  · rintro ⟨r, hr, s, hs, hr0, hs0, hp⟩
    have hs1 : s < 1 := hs
    exact appendix_cut_lower a.val hr (lt_of_le_of_lt hp (by nlinarith))
  · intro hp
    obtain ⟨r, hr, hpr, hr0⟩ := helper_positive_member_above a hp
    have hdiv : p / r < 1 := (div_lt_one hr0).mpr hpr
    obtain ⟨s, hs, hs1⟩ := exists_between (max_lt hdiv (by norm_num : (0 : ℚ) < 1))
    refine ⟨r, hr, s, hs1, hr0, lt_of_le_of_lt (le_max_right _ _) hs, ?_⟩
    have hps : p / r < s := lt_of_le_of_lt (le_max_left _ _) hs
    have h := (div_lt_iff₀ hr0).mp hps
    simpa only [mul_comm] using h.le
abbrev PositiveDedekindMultiplicationUnit := @helper_positive_mul_one

theorem appendix_positive_unit_axiom (a : appendix_positive_cut) :
    appendix_cut_one ≠ appendix_cut_zero ∧ appendix_positive_mul appendix_positive_one a = a := by
  refine ⟨ne_of_gt appendix_cut_one_positive, ?_⟩
  rw [appendix_positive_mul_comm, helper_positive_mul_one]
abbrev PositiveDedekindUnitAxiom := @appendix_positive_unit_axiom

def helper_positive_inverse_set (a : appendix_positive_cut) : Set ℚ :=
  {p | ∃ t : ℚ, 0 < t ∧ t ∉ a.val.val ∧ p < t⁻¹}
abbrev PositiveCutInverseWitnessSet := @helper_positive_inverse_set

theorem helper_positive_inverse_is_cut (a : appendix_positive_cut) :
    appendix_cut_predicate (helper_positive_inverse_set a) := by
  obtain ⟨u, hu, hu0⟩ := (helper_cut_positive_iff a.val).mp a.property
  obtain ⟨t, ht⟩ := (Set.ne_univ_iff_exists_notMem a.val.val).mp a.val.property.2.1
  have hut := appendix_cut_member_lt_nonmember a.val hu ht
  have ht0 := hu0.trans hut
  refine ⟨⟨0, t, ht0, ht, inv_pos.mpr ht0⟩, ?_, ?_, ?_⟩
  · intro h
    have hm : u⁻¹ ∈ helper_positive_inverse_set a := h.symm ▸ Set.mem_univ _
    obtain ⟨v, hv0, hv, huv⟩ := hm
    have huv' := appendix_cut_member_lt_nonmember a.val hu hv
    exact (not_lt_of_ge (inv_anti₀ hu0 huv'.le)) huv
  · rintro p ⟨v, hv0, hv, hp⟩ q hqp
    exact ⟨v, hv0, hv, hqp.trans hp⟩
  · rintro p ⟨v, hv0, hv, hp⟩
    obtain ⟨q, hpq, hq⟩ := exists_between hp
    exact ⟨q, ⟨v, hv0, hv, hq⟩, hpq⟩
abbrev PositiveCutInverseWitnessIsCut := @helper_positive_inverse_is_cut

theorem helper_positive_inverse_positive (a : appendix_positive_cut) :
    appendix_cut_zero < (⟨helper_positive_inverse_set a,
      helper_positive_inverse_is_cut a⟩ : appendix_cut) := by
  apply (helper_cut_positive_iff _).mpr
  obtain ⟨p, t, ht0, ht, hi⟩ := (helper_positive_inverse_is_cut a).1
  obtain ⟨q, hq0, hqt⟩ := exists_between (inv_pos.mpr ht0)
  exact ⟨q, ⟨t, ht0, ht, hqt⟩, hq0⟩
abbrev PositiveCutInverseWitnessPositive := @helper_positive_inverse_positive

def helper_positive_inverse (a : appendix_positive_cut) : appendix_positive_cut :=
  ⟨⟨helper_positive_inverse_set a, helper_positive_inverse_is_cut a⟩,
    helper_positive_inverse_positive a⟩
abbrev PositiveDedekindInverseWitness := @helper_positive_inverse

theorem helper_positive_mul_inverse (a : appendix_positive_cut) :
    appendix_positive_mul a (helper_positive_inverse a) = appendix_positive_one := by
  apply Subtype.ext; apply Subtype.ext; apply Set.ext
  intro p
  constructor
  · rintro ⟨r, hr, s, ⟨t, ht0, ht, hst⟩, hr0, hs0, hp⟩
    change p < 1
    have hrt := appendix_cut_member_lt_nonmember a.val hr ht
    have hrs : r * s < r * t⁻¹ := mul_lt_mul_of_pos_left hst hr0
    have hrt1 : r * t⁻¹ < 1 := by
      rw [← div_eq_mul_inv]; exact (div_lt_one ht0).mpr hrt
    exact lt_of_le_of_lt hp (hrs.trans hrt1)
  · intro hp
    change p < 1 at hp
    let q := max p 0
    have hq0 : 0 ≤ q := le_max_right _ _
    have hq1 : q < 1 := max_lt hp (by norm_num)
    obtain ⟨u, hu, hu0⟩ := (helper_cut_positive_iff a.val).mp a.property
    let w := u * (1 - q) / 2
    have hw : 0 < w := by dsimp [w]; positivity
    obtain ⟨n, hn, hnext⟩ := appendix_cut_archimedean_boundary a.val hw
    let r : ℚ := (n : ℚ) * w
    let t : ℚ := ((n : ℚ) + 1) * w
    have hut : u < t := appendix_cut_member_lt_nonmember a.val hu hnext
    have ht0 : 0 < t := hu0.trans hut
    have hqt : q * t < r := by
      have hmul : u * (1 - q) < t * (1 - q) := mul_lt_mul_of_pos_right hut (by linarith)
      have htr : t - r = w := by dsimp [t, r]; ring
      have hwval : 2 * w = u * (1 - q) := by dsimp [w]; ring
      nlinarith
    have hr0 : 0 < r := lt_of_le_of_lt (mul_nonneg hq0 ht0.le) hqt
    have hdiv : q / r < t⁻¹ := by
      rw [← one_div]
      exact (div_lt_div_iff₀ hr0 ht0).mpr (by simpa using hqt)
    obtain ⟨s, hqs, hst⟩ := exists_between hdiv
    have hs0 : 0 < s := lt_of_le_of_lt (div_nonneg hq0 hr0.le) hqs
    refine ⟨r, hn, s, ⟨t, ht0, hnext, hst⟩, hr0, hs0, ?_⟩
    have hqs' := (div_lt_iff₀ hr0).mp hqs
    exact (le_max_left p 0).trans (by simpa only [mul_comm] using hqs'.le)
abbrev PositiveCutInverseWitnessProduct := @helper_positive_mul_inverse

theorem appendix_positive_inverse_exists (a : appendix_positive_cut) :
    ∃ b : appendix_positive_cut, appendix_positive_mul a b = appendix_positive_one :=
  ⟨helper_positive_inverse a, helper_positive_mul_inverse a⟩
abbrev PositiveDedekindMultiplicativeInverseExists := @appendix_positive_inverse_exists

theorem helper_positive_add_positive (a b : appendix_positive_cut) :
    appendix_cut_zero < appendix_cut_add a.val b.val := by
  apply (helper_cut_positive_iff _).mpr
  obtain ⟨r, hr, hr0⟩ := (helper_cut_positive_iff a.val).mp a.property
  obtain ⟨s, hs, hs0⟩ := (helper_cut_positive_iff b.val).mp b.property
  exact ⟨r + s, ⟨r, hr, s, hs, rfl⟩, add_pos hr0 hs0⟩
abbrev PositiveCutSumPositive := @helper_positive_add_positive

def helper_positive_add (a b : appendix_positive_cut) : appendix_positive_cut :=
  ⟨appendix_cut_add a.val b.val, helper_positive_add_positive a b⟩
abbrev PositiveDedekindAddition := @helper_positive_add

theorem appendix_positive_distrib (a b c : appendix_positive_cut) :
    appendix_positive_mul a (helper_positive_add b c) =
      helper_positive_add (appendix_positive_mul a b) (appendix_positive_mul a c) := by
  apply Subtype.ext; apply Subtype.ext; apply Set.ext
  intro p
  constructor
  · rintro ⟨r, hr, v, ⟨s, hs, t, ht, rfl⟩, hr0, hv0, hp⟩
    obtain ⟨s', hs', hss', hs0⟩ := helper_positive_member_above b hs
    obtain ⟨t', ht', htt', ht0⟩ := helper_positive_member_above c ht
    have hbound : p ≤ r * s' + r * t' := by nlinarith
    refine ⟨r * s', ⟨r, hr, s', hs', hr0, hs0, le_rfl⟩,
      p - r * s', ⟨r, hr, t', ht', hr0, ht0, by linarith⟩, by ring⟩
  · rintro ⟨r, ⟨u, hu, v, hv, hu0, hv0, hr⟩,
      s, ⟨x, hx, y, hy, hx0, hy0, hs⟩, rfl⟩
    have hm : max u x ∈ a.val.val := by
      rcases le_total u x with h | h
      · simpa [max_eq_right h] using hx
      · simpa [max_eq_left h] using hu
    obtain ⟨z, hz, hmz, hz0⟩ := helper_positive_member_above a hm
    have huz : u ≤ z := (le_max_left _ _).trans hmz.le
    have hxz : x ≤ z := (le_max_right _ _).trans hmz.le
    refine ⟨z, hz, v + y, ⟨v, hv, y, hy, rfl⟩, hz0, add_pos hv0 hy0, ?_⟩
    have hrv := hr.trans (mul_le_mul_of_nonneg_right huz hv0.le)
    have hsy := hs.trans (mul_le_mul_of_nonneg_right hxz hy0.le)
    nlinarith
abbrev PositiveDedekindDistributiveLaw := @appendix_positive_distrib

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter01
