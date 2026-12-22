import Mathlib.SetTheory.Ordinal.FixedPoint
import Mathlib.SetTheory.Cardinal.Aleph

noncomputable section
namespace Enderton.ElementsOfSetTheory.Chapter08

open Order Ordinal Cardinal
universe u

abbrev p223_l10 := Cardinal.aleph
abbrev AlephEnumeration := @p223_l10

theorem theorem_8A : StrictMono p223_l10.{u} ∧ ∀ c : Cardinal.{u}, ℵ₀ ≤ c → ∃ a, p223_l10 a = c :=
  ⟨fun _ _ h => aleph_lt_aleph.mpr h, fun _ h => mem_range_aleph_iff.mpr h⟩
abbrev AlephRangeAndOrder := @theorem_8A

theorem p226_l18 : IsNormal p223_l10.{u} := Cardinal.isNormal_aleph
abbrev NormalAleph := @p226_l18

theorem p228_l35 {f : Ordinal → Ordinal} (h : IsNormal f) (a : Ordinal) : ∃ b, a ≤ b ∧ f b = b :=
  ⟨nfp f a, le_nfp f a, nfp_fp h a⟩
abbrev VeblenFixedPoint := @p228_l35

theorem exercise_8_7 {f : Ordinal → Ordinal} (h : IsNormal f) (a : Ordinal) :
    IsLeast {b | a ≤ b ∧ f b = b} (nfp f a) :=
  ⟨⟨le_nfp f a, nfp_fp h a⟩, fun _ t => nfp_le_fp h.strictMono.monotone t.1 t.2.le⟩
abbrev FirstFixedPoint := @exercise_8_7

theorem exercise_8_8 {f : Ordinal → Ordinal} (h : IsNormal f) :
    IsNormal (deriv f) ∧ ∀ x, x ∈ Set.range (deriv f) ↔ f x = x :=
  ⟨isNormal_deriv f, fun _ => mem_range_deriv h⟩
abbrev NormalDerivative := @exercise_8_8

theorem theorem_8K (a b c : Ordinal) : (a+b)+c = a+(b+c) ∧ (a*b)*c = a*(b*c) ∧
    a*(b+c) = a*b+a*c ∧ a+0 = a ∧ 0+a = a ∧ a*1 = a ∧ 1*a = a ∧ a*0 = 0 ∧ 0*a = 0 :=
  ⟨add_assoc .., mul_assoc .., mul_add .., add_zero _, zero_add _, mul_one _, one_mul _, mul_zero _, zero_mul _⟩
abbrev OrdinalAlgebra := @theorem_8K

theorem theorem_8L_A12 (a b : Ordinal) : a+0 = a ∧ a+(b+1) = (a+b)+1 := ⟨add_zero _, (add_assoc ..).symm⟩
abbrev AdditionSteps := @theorem_8L_A12

theorem theorem_8L_M12 (a b : Ordinal) : a*0 = 0 ∧ a*(b+1) = a*b+a := ⟨mul_zero _, mul_add_one ..⟩
abbrev MultiplicationSteps := @theorem_8L_M12

theorem theorem_8N (a : Ordinal) : IsNormal (a + ·) ∧ (0 < a → IsNormal (a * ·)) ∧
    (1 < a → IsNormal (a ^ · : Ordinal → Ordinal)) :=
  ⟨isNormal_add_right a, isNormal_mul_right, isNormal_opow⟩
abbrev NormalOrdinalOperations := @theorem_8N

theorem corollary_8P_a (a b c : Ordinal) : (b < c ↔ a+b < a+c) ∧ (0 < a → (b < c ↔ a*b < a*c)) ∧
    (1 < a → (b < c ↔ a^b < a^c)) :=
  ⟨(theorem_8N a).1.strictMono.lt_iff_lt.symm,
    fun h => ((theorem_8N a).2.1 h).strictMono.lt_iff_lt.symm,
    fun h => ((theorem_8N a).2.2 h).strictMono.lt_iff_lt.symm⟩
abbrev StrictOrdinalComparisons := @corollary_8P_a

theorem theorem_8Q (a : Ordinal) {b c : Ordinal} (h : b ≤ c) : b+a ≤ c+a ∧ b*a ≤ c*a ∧ b^a ≤ c^a := by
  exact ⟨by gcongr, by gcongr, opow_le_opow_left a h⟩
abbrev WeakOrdinalComparisons := @theorem_8Q

theorem theorem_8R (a b c : Ordinal) : a^(b+c) = a^b*a^c := opow_add ..
abbrev OrdinalExponentSum := @theorem_8R

theorem theorem_8S (a b c : Ordinal) : (a^b)^c = a^(b*c) := (opow_mul ..).symm
abbrev OrdinalExponentProduct := @theorem_8S

theorem exercise_8_27 (a b c : Ordinal) (_h : a = 0 ∨ a = 1) :
    a^(b+c) = a^b*a^c ∧ (a^b)^c = a^(b*c) := ⟨opow_add .., (opow_mul ..).symm⟩
abbrev SmallBasePowers := @exercise_8_27

end Enderton.ElementsOfSetTheory.Chapter08
