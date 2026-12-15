import Tao.Analysis1.AppendixA.Variables
import Tao.Analysis1.Chapter05.Reciprocals
import Mathlib.Data.Quot
import Mathlib.Data.ZMod.Basic

/-! §A.7. New identifications mean a change of carrier, not new equalities in ℤ. -/

namespace Tao.Analysis1.AppendixA

abbrev p346_l19 := @Eq

abbrev SameTypeEquality := @p346_l19

abbrev p346_l23 := Chapter05.p124_l23.2.2

abbrev DecimalNinesEquality := p346_l23

theorem p346_l24 (a b : ℤ) :
    ((a : ZMod 10) = (b : ZMod 10) ↔ a % 10 = b % 10) ∧
    ((a % 10 : ℤ) : ZMod 10) = (a : ZMod 10) :=
  ⟨ZMod.intCast_eq_intCast_iff' a b 10, ZMod.intCast_mod a 10⟩

abbrev DecimalResidueEquality := p346_l24

theorem p346_l26 : (12 : ZMod 10) = 2 ∧ (12 : ℤ) ≠ 2 := by
  have e := (p346_l24 12 2).1.mpr (by decide)
  exact ⟨by simpa using e, by decide⟩

abbrev TwelveAndTwoByCarrier := p346_l26

variable {α β : Sort*} {x y z : α}

theorem p346_l32 (x : α) : x = x := rfl

abbrev EqualityReflexive := @p346_l32

theorem p346_l33 (h : x = y) : y = x := h.symm

abbrev EqualitySymmetric := @p346_l33

theorem p346_l35 (h : x = y) (k : y = z) : x = z := h.trans k

abbrev EqualityTransitive := @p346_l35

theorem p346_l37 (h : x = y) (f : α → β) : f x = f y := congrArg f h

abbrev SubstituteFunction := @p346_l37

theorem p347_l03 (h : x = y) (P : α → Prop) : P x ↔ P y :=
  iff_of_eq (p346_l37 h P)

abbrev SubstituteProperty := @p347_l03

theorem p347_l05 (T : Sort*) : Equivalence (@Eq T) :=
  ⟨p346_l32, p346_l33, p346_l35⟩

abbrev EqualityEquivalence := p347_l05

theorem example_A_7_1 (x y : ℝ) (h : x = y) :
    2 * x = 2 * y ∧ Real.sin x = Real.sin y ∧ ∀ z : ℝ, x + z = y + z :=
  ⟨p346_l37 h (fun t => 2 * t), p346_l37 h Real.sin,
    fun z => p346_l37 h (fun t => t + z)⟩

abbrev RealOperationSubstitutions := example_A_7_1

theorem example_A_7_2 (n m : ℤ) (h : n = m) :
    (Odd n → Odd m) ∧ ∀ k : ℤ, k < n → k < m :=
  ⟨(p347_l03 h Odd).mp, fun k => (p347_l03 h (fun t => k < t)).mp⟩

abbrev IntegerPredicateSubstitutions := example_A_7_2

theorem example_A_7_3 (x y z : ℝ) (hx : x = Real.sin y) (hy : y = z ^ 2) :
    Real.sin y = Real.sin (z ^ 2) ∧ x = Real.sin (z ^ 2) := by
  have e := p346_l37 hy Real.sin
  exact ⟨e, p346_l35 hx e⟩

abbrev SubstituteThenCompose := example_A_7_3

theorem p347_l16 (s : Setoid α) (a b : α) :
    Quotient.mk s a = Quotient.mk s b ↔ s.r a b :=
  ⟨Quotient.exact, Quotient.sound⟩

abbrev EqualityOfRepresentedObjects := @p347_l16

theorem p347_l18 (s : Setoid α) (f : α → β) :
    (∃ g : Quotient s → β, ∀ a, g (Quotient.mk s a) = f a) ↔
      ∀ a b, s.r a b → f a = f b := by
  constructor
  · rintro ⟨g, hg⟩ a b h
    rw [← hg a, ← hg b, (p347_l16 s a b).mpr h]
  · intro respect
    exact ⟨Quotient.lift f respect, fun _ => rfl⟩

abbrev DescentExactlyWhenCompatible := @p347_l18

theorem p347_l19 (s : Setoid α) (P : α → Prop) :
    (∃ Q : Quotient s → Prop, ∀ a, Q (Quotient.mk s a) ↔ P a) ↔
      ∀ a b, s.r a b → (P a ↔ P b) := by
  constructor
  · rintro ⟨Q, h⟩ a b e
    exact (h a).symm.trans ((p347_l03 ((p347_l16 s a b).mpr e) Q).trans (h b))
  · intro respect
    obtain ⟨Q, h⟩ := (p347_l18 s P).mpr (fun a b e => propext (respect a b e))
    exact ⟨Q, fun a => iff_of_eq (h a)⟩

abbrev DescendingPredicates := @p347_l19

theorem p347_l20 {T : Type*} (label : ℤ → T) (e : label 12 = label 2) :
    label 2 = label 12 ∧ ∀ f : T → β, f (label 2) = f (label 12) :=
  ⟨p346_l33 e, p346_l37 (p346_l33 e)⟩

abbrev AllOperationsOnNewIntegers := @p347_l20

theorem p347_l23 :
    (2 : ZMod 10) = 12 ∧ (∀ f : ZMod 10 → ZMod 10, f 2 = f 12) ∧
    (2 : ZMod 10) + 5 = 12 + 5 := by
  have h := p346_l26.1.symm
  exact ⟨h, p346_l37 h, p346_l37 h (fun t => t + 5)⟩

abbrev AddFiveToResidueClasses := p347_l23

-- Minimality: translation and scaling force at least the identifications modulo ten.
theorem p347_l24 (a b : ℤ) :
    (a : ZMod 10) = (b : ZMod 10) ↔
      ∀ R : ℤ → ℤ → Prop, Equivalence R → R 12 2 →
        (∀ u v c : ℤ, R u v → R (u + c) (v + c)) →
        (∀ u v k : ℤ, R u v → R (u * k) (v * k)) → R a b := by
  constructor
  · intro e R eqv init shift scale
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a b 10).mp e
    have d : R 0 10 := by
      have step := shift 2 12 (-2) (eqv.symm init)
      norm_num at step
      exact step
    have h := shift _ _ a (scale _ _ k d)
    rw [zero_mul, zero_add] at h
    have hb : (10 : ℤ) * k + a = b := by
      norm_num at hk
      linarith
    rwa [hb] at h
  · intro allR
    apply allR (fun u v => (u : ZMod 10) = (v : ZMod 10))
    · exact ⟨fun _ => rfl, fun e => e.symm, fun e f => e.trans f⟩
    · simpa using p346_l26.1
    · intro u v c h
      simpa only [Int.cast_add] using congrArg (fun t : ZMod 10 => t + (c : ZMod 10)) h
    · intro u v k h
      simpa only [Int.cast_mul] using congrArg (fun t : ZMod 10 => t * (k : ZMod 10)) h

abbrev LeastCongruenceIdentifyingTwelveAndTwo := p347_l24

theorem exercise_A_7_1 (a b c d : ℝ) (hab : a = b) (hcd : c = d) : a + d = b + c :=
  p346_l35 (p346_l37 hab (fun t => t + d))
    (p346_l35 (p346_l32 (b + d)) (p346_l37 (p346_l33 hcd) (fun t => b + t)))

abbrev CrossedSumFromEqualityLaws := exercise_A_7_1

end Tao.Analysis1.AppendixA
