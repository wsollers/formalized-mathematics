import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.CutMultiplication
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Algebra.Order.Group.Abs

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

@[reducible] def helper_cut_add_group : AddCommGroup appendix_cut := by
  letI : Add appendix_cut := ⟨appendix_cut_add⟩
  letI : Zero appendix_cut := ⟨appendix_cut_zero⟩
  letI : Neg appendix_cut := ⟨appendix_cut_neg⟩
  letI : AddGroup appendix_cut := AddGroup.ofLeftAxioms appendix_cut_add_assoc
    helper_cut_zero_add helper_cut_neg_add
  exact { (inferInstance : AddGroup appendix_cut) with add_comm := appendix_cut_add_comm }

abbrev DedekindAdditiveGroup := @helper_cut_add_group
attribute [instance] helper_cut_add_group

@[reducible] noncomputable def helper_cut_linear_order : LinearOrder appendix_cut := by
  classical
  exact { (inferInstance : PartialOrder appendix_cut) with
    le_total := fun a b => by
      by_cases h : a ≤ b
      · exact Or.inl h
      · exact Or.inr (appendix_cut_reverse_subset h)
    toDecidableLE := Classical.decRel _ }
noncomputable abbrev DedekindLinearOrder := @helper_cut_linear_order
attribute [instance] helper_cut_linear_order

theorem helper_cut_ordered_add : IsOrderedAddMonoid appendix_cut where
  add_le_add_left := by
    intro a b h c
    change appendix_cut_add a c ≤ appendix_cut_add b c
    simpa only [appendix_cut_add_comm] using appendix_cut_add_mono c h
abbrev DedekindOrderedAddition := @helper_cut_ordered_add
attribute [instance] helper_cut_ordered_add

noncomputable def appendix_signed_mul (a b : appendix_cut) : appendix_cut := by
  classical
  exact if ha : a = 0 then 0 else if hb : b = 0 then 0 else
    let A : appendix_positive_cut := ⟨|a|, abs_pos.mpr ha⟩
    let B : appendix_positive_cut := ⟨|b|, abs_pos.mpr hb⟩
    if (0 < a ↔ 0 < b) then (appendix_positive_mul A B).val
    else -(appendix_positive_mul A B).val
noncomputable abbrev SignedDedekindMultiplication := @appendix_signed_mul

theorem helper_signed_mul_zero (a : appendix_cut) : appendix_signed_mul a 0 = 0 := by
  classical
  by_cases ha : a = 0 <;> simp [appendix_signed_mul, ha]
abbrev SignedDedekindMultiplyZero := @helper_signed_mul_zero

theorem helper_signed_zero_mul (a : appendix_cut) : appendix_signed_mul 0 a = 0 := by
  classical
  simp [appendix_signed_mul]
abbrev SignedDedekindZeroMultiply := @helper_signed_zero_mul

theorem helper_signed_mul_comm (a b : appendix_cut) :
    appendix_signed_mul a b = appendix_signed_mul b a := by
  classical
  by_cases ha : a = 0
  · subst a; simp [helper_signed_zero_mul, helper_signed_mul_zero]
  by_cases hb : b = 0
  · subst b; simp [helper_signed_zero_mul, helper_signed_mul_zero]
  simp [appendix_signed_mul, ha, hb, iff_comm (a := 0 < b) (b := 0 < a),
    appendix_positive_mul_comm]
abbrev SignedDedekindMultiplicationCommutative := @helper_signed_mul_comm

theorem helper_signed_neg_mul (a b : appendix_cut) :
    appendix_signed_mul (-a) b = -appendix_signed_mul a b := by
  classical
  by_cases ha : a = 0
  · subst a; simp [helper_signed_zero_mul]
  by_cases hb : b = 0
  · subst b; simp [helper_signed_mul_zero]
  have hna : -a ≠ 0 := neg_ne_zero.mpr ha
  have hn : (0 < -a) ↔ ¬ 0 < a := by
    rw [neg_pos, not_lt]; exact lt_iff_le_and_ne.trans (by simp [ha])
  simp only [appendix_signed_mul, ha, hb, hna, abs_neg, hn]
  by_cases hapos : 0 < a <;> by_cases hbpos : 0 < b <;>
    simp [hapos, hbpos]
abbrev SignedDedekindNegationLeft := @helper_signed_neg_mul

theorem helper_signed_mul_neg (a b : appendix_cut) :
    appendix_signed_mul a (-b) = -appendix_signed_mul a b := by
  rw [helper_signed_mul_comm, helper_signed_neg_mul, helper_signed_mul_comm]
abbrev SignedDedekindNegationRight := @helper_signed_mul_neg

theorem helper_signed_mul_positive (a b : appendix_positive_cut) :
    appendix_signed_mul a.val b.val = (appendix_positive_mul a b).val := by
  classical
  have ha : 0 < a.val := a.property
  have hb : 0 < b.val := b.property
  simp [appendix_signed_mul, ne_of_gt ha, ne_of_gt hb, ha, hb, abs_of_pos ha, abs_of_pos hb]
abbrev SignedDedekindPositiveProduct := @helper_signed_mul_positive

theorem helper_cut_sign_cases (a : appendix_cut) :
    a = 0 ∨ ∃ p : appendix_positive_cut, a = p.val ∨ a = -p.val := by
  rcases lt_trichotomy a 0 with h | h | h
  · exact Or.inr ⟨⟨-a, neg_pos.mpr h⟩, Or.inr (neg_neg a).symm⟩
  · exact Or.inl h
  · exact Or.inr ⟨⟨a, h⟩, Or.inl rfl⟩
abbrev DedekindCutSignDecomposition := @helper_cut_sign_cases

theorem appendix_signed_mul_assoc (a b c : appendix_cut) :
    appendix_signed_mul (appendix_signed_mul a b) c =
      appendix_signed_mul a (appendix_signed_mul b c) := by
  rcases helper_cut_sign_cases a with rfl | ⟨a, rfl | rfl⟩ <;>
    rcases helper_cut_sign_cases b with rfl | ⟨b, rfl | rfl⟩ <;>
    rcases helper_cut_sign_cases c with rfl | ⟨c, rfl | rfl⟩ <;>
    simp only [helper_signed_mul_zero, helper_signed_zero_mul, helper_signed_neg_mul,
      helper_signed_mul_neg, neg_zero, neg_neg, helper_signed_mul_positive,
      appendix_positive_mul_assoc]
abbrev SignedDedekindMultiplicationAssociative := @appendix_signed_mul_assoc

theorem appendix_signed_one_mul (a : appendix_cut) :
    appendix_signed_mul appendix_cut_one a = a := by
  rcases helper_cut_sign_cases a with rfl | ⟨a, rfl | rfl⟩
  · exact helper_signed_mul_zero _
  · change appendix_signed_mul appendix_positive_one.val a.val = a.val
    rw [helper_signed_mul_positive, (appendix_positive_unit_axiom a).2]
  · change appendix_signed_mul appendix_positive_one.val (-a.val) = -a.val
    rw [helper_signed_mul_neg, helper_signed_mul_positive, (appendix_positive_unit_axiom a).2]
abbrev SignedDedekindMultiplicationUnit := @appendix_signed_one_mul

theorem appendix_signed_inverse_exists (a : appendix_cut) (ha : a ≠ 0) :
    ∃ b : appendix_cut, appendix_signed_mul a b = appendix_cut_one := by
  rcases helper_cut_sign_cases a with h | ⟨a, rfl | rfl⟩
  · exact (ha h).elim
  · obtain ⟨b, hb⟩ := appendix_positive_inverse_exists a
    exact ⟨b.val, (helper_signed_mul_positive a b).trans (congrArg Subtype.val hb)⟩
  · obtain ⟨b, hb⟩ := appendix_positive_inverse_exists a
    refine ⟨-b.val, ?_⟩
    rw [helper_signed_neg_mul, helper_signed_mul_neg, neg_neg, helper_signed_mul_positive, hb]
    rfl
abbrev SignedDedekindMultiplicativeInverseExists := @appendix_signed_inverse_exists

/-- Extend additivity from positive inputs using oddness, without ring assumptions. -/
theorem helper_additive_of_positive {G H : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] [AddCommGroup H] (f : G → H)
    (hzero : f 0 = 0) (hneg : ∀ x, f (-x) = -f x)
    (hpos : ∀ x y, 0 < x → 0 < y → f (x + y) = f x + f y) :
    ∀ x y, f (x + y) = f x + f y := by
  have hnonneg : ∀ x y, 0 ≤ x → 0 ≤ y → f (x + y) = f x + f y := by
    intro x y hx hy
    rcases hx.eq_or_lt with h | h
    · subst x; simp [hzero]
    rcases hy.eq_or_lt with h' | h'
    · subst y; simp [hzero]
    exact hpos x y h h'
  have hmixed : ∀ x y, x ≤ 0 → 0 ≤ y → 0 ≤ x + y → f (x + y) = f x + f y := by
    intro x y hx hy hxy
    have hh := hnonneg (-x) (x + y) (neg_nonneg.mpr hx) hxy
    rw [neg_add_cancel_left, hneg] at hh
    rw [hh]; abel
  intro x y
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · exact hnonneg x y hx hy
    · have hy' := le_of_not_ge hy
      by_cases hs : 0 ≤ y + x
      · simpa only [add_comm] using hmixed y x hy' hx hs
      · have hh := hmixed (-x) (-y) (neg_nonpos.mpr hx) (neg_nonneg.mpr hy')
          (by rw [← neg_add]; exact neg_nonneg.mpr (by simpa [add_comm] using le_of_not_ge hs))
        rw [← neg_add, hneg, hneg, hneg] at hh
        exact neg_injective (by simpa only [neg_add] using hh)
  · have hx' := le_of_not_ge hx
    by_cases hy : 0 ≤ y
    · by_cases hs : 0 ≤ x + y
      · exact hmixed x y hx' hy hs
      · have hh := hmixed (-y) (-x) (neg_nonpos.mpr hy) (neg_nonneg.mpr hx')
          (by rw [← neg_add]; exact neg_nonneg.mpr (by simpa [add_comm] using le_of_not_ge hs))
        rw [← neg_add, hneg, hneg, hneg] at hh
        apply neg_injective
        simpa only [neg_add, add_comm] using hh
    · have hh := hnonneg (-x) (-y) (neg_nonneg.mpr hx') (neg_nonneg.mpr (le_of_not_ge hy))
      rw [← neg_add, hneg, hneg, hneg] at hh
      exact neg_injective (by simpa only [neg_add] using hh)
abbrev AdditivityFromPositiveInputsAndOddness := @helper_additive_of_positive

theorem appendix_signed_distrib (a b c : appendix_cut) :
    appendix_signed_mul a (b + c) = appendix_signed_mul a b + appendix_signed_mul a c := by
  apply helper_additive_of_positive (appendix_signed_mul a) (helper_signed_mul_zero a)
    (helper_signed_mul_neg a) ?_ b c
  intro x y hx hy
  let X : appendix_positive_cut := ⟨x, hx⟩
  let Y : appendix_positive_cut := ⟨y, hy⟩
  change appendix_signed_mul a (helper_positive_add X Y).val =
    appendix_signed_mul a X.val + appendix_signed_mul a Y.val
  rcases helper_cut_sign_cases a with rfl | ⟨a, rfl | rfl⟩
  · simp only [helper_signed_zero_mul, add_zero]
  · simp only [helper_signed_mul_positive]
    exact congrArg (fun z : appendix_positive_cut => z.val) (appendix_positive_distrib a X Y)
  · simp only [helper_signed_neg_mul, helper_signed_mul_positive, ← neg_add]
    exact congrArg (fun z : appendix_positive_cut => -z.val) (appendix_positive_distrib a X Y)
abbrev SignedDedekindDistributiveLaw := @appendix_signed_distrib

noncomputable def helper_signed_inverse (a : appendix_cut) : appendix_cut :=
  if h : a = 0 then 0 else Classical.choose (appendix_signed_inverse_exists a h)
noncomputable abbrev DedekindFieldInverse := @helper_signed_inverse

@[reducible] noncomputable def appendix_cut_field : Field appendix_cut := by
  classical
  letI : Mul appendix_cut := ⟨appendix_signed_mul⟩
  letI : One appendix_cut := ⟨appendix_cut_one⟩
  letI : Inv appendix_cut := ⟨helper_signed_inverse⟩
  apply Field.ofMinimalAxioms appendix_cut appendix_cut_add_assoc helper_cut_zero_add
    helper_cut_neg_add appendix_signed_mul_assoc helper_signed_mul_comm appendix_signed_one_mul
  · intro a ha
    change appendix_signed_mul a (helper_signed_inverse a) = appendix_cut_one
    simpa [helper_signed_inverse, ha] using Classical.choose_spec (appendix_signed_inverse_exists a ha)
  · change helper_signed_inverse 0 = 0
    simp [helper_signed_inverse]
  · exact appendix_signed_distrib
  · exact ⟨appendix_cut_one, 0, ne_of_gt appendix_cut_one_positive⟩
noncomputable abbrev DedekindCutsFormAField := @appendix_cut_field
attribute [instance] appendix_cut_field

theorem appendix_cut_ordered_field : IsStrictOrderedRing appendix_cut := by
  letI : ZeroLEOneClass appendix_cut := ⟨appendix_cut_one_positive.le⟩
  apply IsStrictOrderedRing.of_mul_pos
  intro a b ha hb
  change 0 < appendix_signed_mul a b
  rw [helper_signed_mul_positive (⟨a, ha⟩ : appendix_positive_cut) ⟨b, hb⟩]
  exact (appendix_positive_mul ⟨a, ha⟩ ⟨b, hb⟩).property
abbrev DedekindCutsFormAnOrderedField := @appendix_cut_ordered_field
attribute [instance] appendix_cut_ordered_field

theorem appendix_step_7 : IsStrictOrderedRing appendix_cut ∧ LeastUpperBoundProperty appendix_cut :=
  ⟨appendix_cut_ordered_field, appendix_step_3⟩
abbrev DedekindOrderedFieldWithLeastUpperBounds := @appendix_step_7


theorem appendix_signed_negative_negative (a b : appendix_cut) (ha : a < 0) (hb : b < 0) :
    appendix_signed_mul a b =
      (appendix_positive_mul ⟨-a, neg_pos.mpr ha⟩ ⟨-b, neg_pos.mpr hb⟩).val := by
  rw [← helper_signed_mul_positive, helper_signed_neg_mul, helper_signed_mul_neg, neg_neg]
abbrev DedekindNegativeTimesNegative := @appendix_signed_negative_negative

theorem appendix_signed_negative_positive (a b : appendix_cut) (ha : a < 0) (hb : 0 < b) :
    appendix_signed_mul a b = -(appendix_positive_mul ⟨-a, neg_pos.mpr ha⟩ ⟨b, hb⟩).val := by
  rw [← helper_signed_mul_positive, helper_signed_neg_mul, neg_neg]
abbrev DedekindNegativeTimesPositive := @appendix_signed_negative_positive

theorem appendix_signed_positive_negative (a b : appendix_cut) (ha : 0 < a) (hb : b < 0) :
    appendix_signed_mul a b = -(appendix_positive_mul ⟨a, ha⟩ ⟨-b, neg_pos.mpr hb⟩).val := by
  rw [← helper_signed_mul_positive, helper_signed_mul_neg, neg_neg]
abbrev DedekindPositiveTimesNegative := @appendix_signed_positive_negative

theorem appendix_distrib_sign_example (a b c : appendix_cut)
    (_ha : 0 < a) (_hb : b < 0) (_hbc : 0 < b + c) :
    c = (b + c) + (-b) ∧ a * c = a * (b + c) + a * (-b) ∧
    a * (-b) = -(a * b) ∧ a * b + a * c = a * (b + c) := by
  constructor
  · abel
  constructor
  · ring
  exact ⟨mul_neg a b, (mul_add a b c).symm⟩
abbrev DedekindDistributivityMixedSignExample := @appendix_distrib_sign_example

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter01
