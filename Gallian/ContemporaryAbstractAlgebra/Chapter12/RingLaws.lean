import Mathlib.RingTheory.NonUnitalSubring.Defs
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Finite.Defs

noncomputable section
namespace Gallian.ContemporaryAbstractAlgebra.Chapter12
variable {R : Type*} [NonUnitalRing R]

abbrev p252_l20 (A : Type*) := NonUnitalRing A
abbrev RingStructure := @p252_l20

theorem example_12_7 {ι : Type*} [Finite ι] (F : ι → Type*) [∀ i, NonUnitalRing (F i)] :
    Nonempty (NonUnitalRing (∀ i, F i)) := ⟨inferInstance⟩
abbrev ComponentwiseRing := @example_12_7

theorem theorem_12_1 (a b c : R) (A : Type*) [Ring A] (x : A) :
    a * 0 = 0 ∧ 0 * a = 0 ∧ a * -b = -(a * b) ∧ -a * b = -(a * b) ∧
    -a * -b = a * b ∧ a * (b - c) = a * b - a * c ∧ (b - c) * a = b * a - c * a ∧
    (-1 : A) * x = -x ∧ (-1 : A) * -1 = 1 := by
  simp [mul_sub, sub_mul]
abbrev MultiplicationRules := @theorem_12_1

theorem theorem_12_2 (e f : R) (he : ∀ x, e * x = x) (hf : ∀ x, x * f = x)
    {A : Type*} [Ring A] (a b c : A) (hb : b * a = 1) (hc : a * c = 1) :
    e = f ∧ b = c := ⟨(hf e).symm.trans (he f), left_inv_eq_right_inv hb hc⟩
abbrev UniqueUnityAndInverse := @theorem_12_2

abbrev p255_l23 (A : Type*) [NonUnitalRing A] := NonUnitalSubring A
abbrev SubringWithoutUnity := @p255_l23

theorem theorem_12_3 (S : Set R) (hne : S.Nonempty) (h : ∀ a ∈ S, ∀ b ∈ S, a - b ∈ S ∧ a * b ∈ S) :
    ∃ T : NonUnitalSubring R, (T : Set R) = S := by
  obtain ⟨a, ha⟩ := hne
  have hz : (0 : R) ∈ S := by simpa using (h a ha a ha).1
  have hn : ∀ x ∈ S, -x ∈ S := fun x hx => by simpa using (h 0 hz x hx).1
  let T : NonUnitalSubring R := {
    carrier := S
    zero_mem' := hz
    neg_mem' := fun hx => hn _ hx
    add_mem' := fun {x y} hx hy => by simpa using (h x hx (-y) (hn y hy)).1
    mul_mem' := fun hx hy => (h _ hx _ hy).2 }
  exact ⟨T, rfl⟩
abbrev SubringTest := @theorem_12_3

theorem example_12_8 : (∃ T : NonUnitalSubring R, (T : Set R) = {0}) ∧
    ∃ T : NonUnitalSubring R, (T : Set R) = Set.univ := by
  constructor
  · apply theorem_12_3 ({0} : Set R) ⟨0, rfl⟩
    simp
  · apply theorem_12_3 (Set.univ : Set R) ⟨0, Set.mem_univ _⟩
    simp
abbrev TrivialAndWholeSubrings := @example_12_8

theorem exercise_12_5 (e f : R) (he : ∀ x, e * x = x) (hf : ∀ x, x * f = x)
    {A : Type*} [Ring A] (a b c : A) (hb : b * a = 1) (hc : a * c = 1) :
    e = f ∧ b = c := theorem_12_2 e f he hf a b c hb hc
abbrev UnityAndInverseExercise := @exercise_12_5

theorem exercise_12_8 (h : ∀ a b c : R, a ≠ 0 → a * b = c * a → b = c) (a b : R) :
    a * b = b * a := by
  by_cases ha : a = 0
  · simp [ha]
  exact (h a (b * a) (a * b) ha (mul_assoc a b a).symm).symm
abbrev CrossCancellationInRings := @exercise_12_8

theorem exercise_12_16 (n : ℤ) (a : R) : n • (-a) = -(n • a) := by simp
abbrev IntegerMultipleNegative := @exercise_12_16

end Gallian.ContemporaryAbstractAlgebra.Chapter12
