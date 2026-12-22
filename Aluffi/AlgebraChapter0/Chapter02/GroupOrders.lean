import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic

noncomputable section
variable {G H : Type*} [Group G] [Group H]
namespace Aluffi.AlgebraChapter0.Chapter02

theorem proposition_2_1_6 (e : G) (h : ∀ g : G, g * e = g) : e = 1 := (one_mul e).symm.trans (h 1)
abbrev IdentityUniqueness := @proposition_2_1_6

theorem proposition_2_1_7 {a b g : G} (ha : a * g = 1) (hb : g * b = 1) : a = b :=
  (inv_eq_of_mul_eq_one_left ha).symm.trans (inv_eq_of_mul_eq_one_right hb)
abbrev InverseUniqueness := @proposition_2_1_7

theorem proposition_2_1_8 (a g h : G) : (g * a = h * a → g = h) ∧ (a * g = a * h → g = h) :=
  ⟨fun e => mul_right_cancel e, fun e => mul_left_cancel e⟩
abbrev GroupCancellation := @proposition_2_1_8

theorem lemma_2_1_10 {g : G} {n : ℕ} (_hn : 0 < n) (h : g ^ n = 1) : orderOf g ∣ n :=
  orderOf_dvd_of_pow_eq_one h
abbrev OrderDividesExponent := @lemma_2_1_10

theorem corollary_2_1_11 (g : G) (_hg : IsOfFinOrder g) (n : ℤ) : g ^ n = 1 ↔ (orderOf g : ℤ) ∣ n :=
  orderOf_dvd_iff_zpow_eq_one.symm
abbrev IntegralExponentCriterion := @corollary_2_1_11

theorem p070_l27 (g : G) (hg : IsOfFinOrder g) (m : ℕ) :
    IsOfFinOrder (g ^ m) ∧ orderOf (g ^ m) = orderOf g / Nat.gcd (orderOf g) m :=
  ⟨hg.pow, hg.orderOf_pow g m⟩
abbrev OrderOfNaturalPower := @p070_l27

theorem proposition_2_1_14 {g h : G} (e : g * h = h * g) :
    orderOf (g * h) ∣ Nat.lcm (orderOf g) (orderOf h) :=
  Commute.orderOf_mul_dvd_lcm e
abbrev OrderOfCommutingProduct := @proposition_2_1_14

theorem exercise_2_1_3 (g h : G) : (g * h)⁻¹ = h⁻¹ * g⁻¹ := mul_inv_rev g h
abbrev ReverseProductInversion := @exercise_2_1_3

theorem exercise_2_1_4 (h : ∀ g : G, g ^ 2 = 1) (a b : G) : a * b = b * a := by
  have self : ∀ x : G, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (by rw [← sq, h])
  exact (self (a * b)).symm.trans ((exercise_2_1_3 a b).trans (by rw [self b, self a]))
abbrev ExponentTwoCommutes := @exercise_2_1_4

theorem proposition_2_3_2 (f : G →* H) : f 1 = 1 ∧ ∀ g, f g⁻¹ = (f g)⁻¹ :=
  ⟨map_one f, fun g => map_inv f g⟩
abbrev HomomorphismLaws := @proposition_2_3_2

theorem proposition_2_4_1 (f : G →* H) (g : G) (_hg : IsOfFinOrder g) : orderOf (f g) ∣ orderOf g :=
  orderOf_map_dvd f g
abbrev OrderUnderHomomorphism := @proposition_2_4_1

theorem lemma_2_6_4 (f : G →* H) (K : Subgroup H) : ∃ L : Subgroup G, ∀ x, x ∈ L ↔ f x ∈ K :=
  ⟨K.comap f, fun _ => Iff.rfl⟩
abbrev SubgroupPreimage := @lemma_2_6_4

theorem lemma_2_7_2 (f : G →* H) : f.ker.Normal := inferInstance
abbrev KernelNormality := @lemma_2_7_2

theorem theorem_2_7_12 (N : Subgroup G) [N.Normal] (f : G →* H) (h : N ≤ f.ker) :
    ∃! u : G ⧸ N →* H, u.comp (QuotientGroup.mk' N) = f := by
  have e := QuotientGroup.lift_comp_mk' N f h
  exact ⟨QuotientGroup.lift N f h, e, fun _ hu => QuotientGroup.monoidHom_ext N (hu.trans e.symm)⟩
abbrev UniqueQuotientMap := @theorem_2_7_12

theorem corollary_2_8_2 (f : G →* H) (hf : Function.Surjective f) : Nonempty (H ≃* G ⧸ f.ker) :=
  ⟨(QuotientGroup.quotientKerEquivOfSurjective f hf).symm⟩
abbrev SurjectiveQuotient := @corollary_2_8_2

theorem corollary_2_8_14 [Finite G] (K : Subgroup G) :
    Nat.card G = K.index * Nat.card K ∧ Nat.card K ∣ Nat.card G :=
  ⟨K.index_mul_card.symm, K.card_subgroup_dvd_card⟩
abbrev Lagrange := @corollary_2_8_14

theorem theorem_2_9_5 (K : Type*) [Group K] : FaithfulSMul K K := inferInstance
abbrev FaithfulRegularAction := @theorem_2_9_5

end Aluffi.AlgebraChapter0.Chapter02
