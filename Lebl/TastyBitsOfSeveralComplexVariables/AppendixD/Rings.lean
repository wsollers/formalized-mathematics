import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.MinimalAxioms

namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixD

theorem definition_D_2 (R : Type*) [CommRing R] :
    Nontrivial R ↔ (1 : R) ≠ 0 := by
  constructor
  · intro h; letI := h; exact one_ne_zero
  · exact fun h => ⟨⟨1, 0, h⟩⟩
abbrev RingNondegeneracy := @definition_D_2

theorem p225_l23 {A : Type*} (add mul : A → A → A) (z u : A)
    (ac : ∀ x y, add x y = add y x)
    (aa : ∀ x y t, add (add x y) t = add x (add y t))
    (az : ∀ x, add z x = x) (an : ∀ x, ∃ y, add x y = z)
    (mc : ∀ x y, mul x y = mul y x)
    (ma : ∀ x y t, mul (mul x y) t = mul x (mul y t))
    (ne : u ≠ z) (mu : ∀ x, mul u x = x)
    (d : ∀ x y t, mul x (add y t) = add (mul x y) (mul x t)) :
    Nontrivial A ∧ ∃ s : CommRing A, letI := s;
      (0 : A) = z ∧ (1 : A) = u ∧ ∀ x y, x + y = add x y ∧ x * y = mul x y := by
  letI : Add A := ⟨add⟩
  letI : Mul A := ⟨mul⟩
  letI : Zero A := ⟨z⟩
  letI : One A := ⟨u⟩
  letI : Neg A := ⟨fun x => (an x).choose⟩
  exact ⟨⟨⟨u, z, ne⟩⟩, CommRing.ofMinimalAxioms (R := A) aa az
    (fun x => (ac _ x).trans (an x).choose_spec) ma mc mu d, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
abbrev RingFromBinaryOperations := @p225_l23

section
variable {R : Type*} [CommRing R] [nt : Nontrivial R]
include nt

theorem p225_l25 (x y z : R) :
    x + y = y + x ∧ (x + y) + z = x + (y + z) ∧ 0 + x = x ∧ x + -x = 0 :=
  ⟨add_comm x y, add_assoc x y z, zero_add x, add_neg_cancel x⟩
abbrev RingAdditionLaws := @p225_l25

theorem p226_l06 (x y z : R) :
    x * y = y * x ∧ (x * y) * z = x * (y * z) ∧ (1 : R) ≠ 0 ∧ 1 * x = x ∧
      x * (y + z) = x * y + x * z :=
  ⟨mul_comm x y, mul_assoc x y z, one_ne_zero, one_mul x, mul_add x y z⟩
abbrev RingProductLaws := @p226_l06

theorem p226_l11 :
    IsDomain R ↔ ∀ x y : R, x * y = 0 → x = 0 ∨ y = 0 := by
  rw [isDomain_iff_noZeroDivisors_and_nontrivial]
  constructor
  · rintro ⟨h, _⟩; letI := h
    exact fun _ _ => eq_zero_or_eq_zero_of_mul_eq_zero
  · exact fun h => ⟨⟨fun {x y} => h x y⟩, inferInstance⟩
abbrev IntegralDomainCriterion := @p226_l11

theorem p226_l13 :
    IsField R ↔ ∀ x : R, x ≠ 0 → ∃ y, x * y = 1 :=
  ⟨fun h _ => h.mul_inv_cancel,
    fun h => ⟨⟨1, 0, one_ne_zero⟩, mul_comm, fun {x} => h x⟩⟩
abbrev FieldCriterion := @p226_l13

theorem p226_l16 (x : R) : IsUnit x ↔ ∃ y, x * y = 1 :=
  isUnit_iff_exists_inv
abbrev UnitCriterion := @p226_l16

theorem p226_l23 [Group {x : R // x ≠ 0}]
    (h : ∀ x y : {x : R // x ≠ 0}, (x * y).val = x.val * y.val) :
    IsField R := by
  let T := {x : R // x ≠ 0}
  let u : T := ⟨1, one_ne_zero⟩
  have e : (1 : T).val = (1 : R) := by
    calc
      _ = (1 : T).val * u.val := (mul_one _).symm
      _ = ((1 : T) * u).val := (h 1 u).symm
      _ = 1 := congrArg Subtype.val (one_mul u)
  apply p226_l13.mpr
  intro x hx
  let a : T := ⟨x, hx⟩
  exact ⟨(a⁻¹).val, (h a a⁻¹).symm.trans (by rw [mul_inv_cancel, e])⟩
abbrev NonzeroGroupGivesField := @p226_l23

end

section
variable {R S : Type*} [Ring R] [Ring S] [rnt : Nontrivial R] [snt : Nontrivial S]
include rnt snt

theorem p226_l18 (f : R → S) :
    (∃ φ : R →+* S, ⇑φ = f) ↔
      (∀ x y, f (x + y) = f x + f y) ∧ (∀ x y, f (x * y) = f x * f y) ∧ f 1 = 1 := by
  constructor
  · rintro ⟨φ, rfl⟩; exact ⟨map_add φ, map_mul φ, map_one φ⟩
  · rintro ⟨a, m, u⟩
    exact ⟨{ toFun := f
             map_add' := a
             map_mul' := m
             map_one' := u
             map_zero' := add_eq_left.mp ((a 0 0).symm.trans (congrArg f (zero_add 0))) }, rfl⟩
abbrev RingHomomorphismCriterion := @p226_l18

theorem p226_l20 (φ : R →+* S) :
    (∃ e : R ≃+* S, ⇑e = ⇑φ) ↔ Function.Bijective φ := by
  constructor
  · rintro ⟨e, h⟩; rw [← h]; exact e.bijective
  · exact fun h => ⟨RingEquiv.ofBijective φ h, rfl⟩
abbrev RingIsomorphismCriterion := @p226_l20

end

def p226_l21 (R : Type*) [CommRing R] [Nontrivial R] : AddCommGroup R := inferInstance
abbrev AdditiveGroupOfRing := @p226_l21

theorem p226_l24 (R : Type*) [Ring R] [Nontrivial R] :
    ¬ IsMulCommutative R ↔ ∃ x y : R, x * y ≠ y * x := by
  simp only [isMulCommutative_iff, not_forall]
abbrev NoncommutativeWitness := @p226_l24

abbrev p226_l25 := NonUnitalRing
abbrev RingWithoutRequiredIdentity := p226_l25

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixD
