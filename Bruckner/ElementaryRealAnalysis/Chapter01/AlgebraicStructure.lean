import Mathlib.Algebra.Field.IsField
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Commute
import Mathlib.Analysis.Real.Cardinality
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Section 1.3: the nine algebraic laws, operations on pairs and examples of fields. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter01

noncomputable section

theorem p028_l14 (x y z : ℝ) : (x + y) + z = x + (y + z) := by
  exact add_assoc x y z

abbrev RealSumRegrouping := p028_l14

theorem p028_l16 (x y : ℝ) : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by
  rw [sq_sub_sq, mul_comm]

abbrev RealDifferenceOfSquares := p028_l16

/- The identities are designated by `0` and `1`. The biconditionals include uniqueness.
Keeping M4 separate lets us state exactly how far the last table goes. -/
def field_1_3_except_m4 (K : Type*) [Add K] [Mul K] [Zero K] [One K] : Prop :=
  (∀ a b : K, a + b = b + a) ∧
  (∀ a b c : K, (a + b) + c = a + (b + c)) ∧
  (∀ z : K, (∀ a : K, a + z = a ∧ z + a = a) ↔ z = 0) ∧
  (∀ a : K, ∃ b : K, a + b = 0) ∧
  (∀ a b : K, a * b = b * a) ∧
  (∀ a b c : K, (a * b) * c = a * (b * c)) ∧
  (∀ e : K, (∀ a : K, a * e = a ∧ e * a = a) ↔ e = 1) ∧
  (∀ a b c : K, (a + b) * c = a * c + b * c)

abbrev FieldLawsExceptReciprocals := field_1_3_except_m4

def p028_l20 (K : Type*) [Add K] [Mul K] [Zero K] [One K] : Prop :=
  field_1_3_except_m4 K ∧ ∀ a : K, a ≠ 0 → ∃ b : K, a * b = 1

abbrev NineAlgebraicLaws := p028_l20

theorem field_1_3_ring_laws (K : Type*) [CommRing K] : field_1_3_except_m4 K := by
  refine ⟨add_comm, add_assoc, ?_, fun a => ⟨-a, add_neg_cancel a⟩,
    mul_comm, mul_assoc, ?_, add_mul⟩
  · intro z
    constructor
    · intro h
      simpa only [zero_add] using (h 0).1
    · rintro rfl a
      exact ⟨add_zero a, zero_add a⟩
  · intro e
    constructor
    · intro h
      simpa only [one_mul] using (h 1).1
    · rintro rfl a
      exact ⟨mul_one a, one_mul a⟩

abbrev CommutativeRingSatisfiesEightLaws := field_1_3_ring_laws

theorem p030_l27 (K : Type*) [CommRing K] [Nontrivial K] :
    p028_l20 K ↔ IsField K := by
  constructor
  · intro h
    exact ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => h.2 a ha⟩
  · intro h
    exact ⟨field_1_3_ring_laws K, fun _ ha => h.mul_inv_cancel ha⟩

abbrev NineLawsIffNontrivialRingIsField := p030_l27

-- The printed list does not require the identities to be distinct.
theorem p030_l27_trivial : p028_l20 (ZMod 1) ∧ ¬ IsField (ZMod 1) := by
  refine ⟨⟨field_1_3_ring_laws _, ?_⟩, not_isField_of_subsingleton _⟩
  intro a ha
  exact (ha (Subsingleton.elim a 0)).elim

abbrev SingletonSatisfiesNineLawsButIsNotField := p030_l27_trivial

theorem p030_l11 : IsField ℝ := by
  exact Field.toIsField ℝ

abbrev RealNumbersFormAField := p030_l11

theorem p028_l26 : p028_l20 ℝ := by
  exact (p030_l27 ℝ).2 p030_l11

abbrev RealNumbersSatisfyNineLaws := p028_l26

theorem field_1_3_a1 (a b : ℝ) : a + b = b + a := by
  exact add_comm a b

abbrev FieldAOneAdditionCommutes := field_1_3_a1

theorem field_1_3_a2 (a b c : ℝ) : (a + b) + c = a + (b + c) := by
  exact p028_l14 a b c

abbrev FieldATwoAdditionAssociates := field_1_3_a2

theorem field_1_3_a3 : ∃! z : ℝ, ∀ a : ℝ, a + z = a ∧ z + a = a := by
  refine ⟨0, fun a => ⟨add_zero a, zero_add a⟩, ?_⟩
  intro z h
  simpa only [zero_add] using (h 0).1

abbrev FieldAThreeUniqueAdditiveIdentity := field_1_3_a3

theorem field_1_3_a4 (a : ℝ) : a + (-a) = 0 := by
  exact add_neg_cancel a

abbrev FieldAFourAdditiveInverse := field_1_3_a4

theorem field_1_3_m1 (a b : ℝ) : a * b = b * a := by
  exact mul_comm a b

abbrev FieldMOneMultiplicationCommutes := field_1_3_m1

theorem field_1_3_m2 (a b c : ℝ) : (a * b) * c = a * (b * c) := by
  exact mul_assoc a b c

abbrev FieldMTwoMultiplicationAssociates := field_1_3_m2

theorem field_1_3_m3 : ∃! e : ℝ, ∀ a : ℝ, a * e = a ∧ e * a = a := by
  refine ⟨1, fun a => ⟨mul_one a, one_mul a⟩, ?_⟩
  intro e h
  simpa only [one_mul] using (h 1).1

abbrev FieldMThreeUniqueMultiplicativeIdentity := field_1_3_m3

theorem field_1_3_m4 (a : ℝ) (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  exact mul_inv_cancel₀ ha

abbrev FieldMFourReciprocal := field_1_3_m4

theorem field_1_3_am1 (a b c : ℝ) : (a + b) * c = a * c + b * c := by
  exact add_mul a b c

abbrev FieldAMOneDistribution := field_1_3_am1

/- A1 and M1 swap operands; A2 and M2 change grouping; AM1 applies the same
right multiplier to both summands. -/
theorem exercise_1_3_1 :
    Std.Commutative (fun a b : ℝ => a + b) ∧ Std.Commutative (fun a b : ℝ => a * b) ∧
    Std.Associative (fun a b : ℝ => a + b) ∧ Std.Associative (fun a b : ℝ => a * b) ∧
    RightDistribClass ℝ := by
  exact ⟨⟨field_1_3_a1⟩, ⟨field_1_3_m1⟩, ⟨field_1_3_a2⟩, ⟨field_1_3_m2⟩, ⟨field_1_3_am1⟩⟩

abbrev ClassifyAlgebraicLaws := exercise_1_3_1

abbrev p030_l16 (S : Type*) := S × S → S

abbrev PairedBinaryOperation := p030_l16

abbrev p030_l18 : p030_l16 ℝ := Function.uncurry (fun a b : ℝ => a + b)

abbrev PairedRealAddition := p030_l18

theorem exercise_1_3_2_a :
    let A := p030_l18
    (∀ a b : ℝ, A (a, b) = A (b, a)) ∧
    (∀ a b c : ℝ, A (A (a, b), c) = A (a, A (b, c))) ∧
    (∃! z : ℝ, ∀ a : ℝ, A (a, z) = a ∧ A (z, a) = a) ∧
    (∀ a : ℝ, A (a, -a) = 0) := by
  exact ⟨field_1_3_a1, field_1_3_a2, field_1_3_a3, field_1_3_a4⟩

abbrev AdditiveLawsOnOrderedPairs := exercise_1_3_2_a

theorem exercise_1_3_2_b :
    ∃ B : p030_l16 ℝ,
      B ≠ p030_l18 ∧ B ≠ Function.uncurry (fun a b : ℝ => a - b) ∧
      B ≠ Function.uncurry (fun a b : ℝ => a * b) ∧
      B ≠ Function.uncurry (fun a b : ℝ => a / b) ∧
      (∀ a : ℝ, B (a, a) = a) ∧ (∀ a b c : ℝ, B (B (a, b), c) = B (a, B (b, c))) ∧
      B (1, 0) ≠ B (0, 1) := by
  refine ⟨Prod.fst, ?_, ?_, ?_, ?_, fun _ => rfl, fun _ _ _ => rfl, one_ne_zero⟩
  · intro h
    have e : (0 : ℝ) = 0 + 1 := congrFun h (0, 1)
    norm_num at e
  · intro h
    have e : (0 : ℝ) = 0 - 1 := congrFun h (0, 1)
    norm_num at e
  · intro h
    have e : (1 : ℝ) = 1 * 2 := congrFun h (1, 2)
    norm_num at e
  · intro h
    have e : (1 : ℝ) = 1 / 2 := congrFun h (1, 2)
    norm_num at e

abbrev FirstProjectionAsBinaryOperation := exercise_1_3_2_b

-- B distributes over C. Taking C = B gives the single-operation version.
theorem exercise_1_3_2_c {S : Type*} (B C : p030_l16 S) :
    (Std.Commutative (Function.curry B) ↔ ∀ a b : S, B (a, b) = B (b, a)) ∧
    (Std.Associative (Function.curry B) ↔
      ∀ a b c : S, B (B (a, b), c) = B (a, B (b, c))) ∧
    (@RightDistribClass S ⟨Function.curry B⟩ ⟨Function.curry C⟩ ↔
      ∀ a b c : S, B (C (a, b), c) = C (B (a, c), B (b, c))) ∧
    (@LeftDistribClass S ⟨Function.curry B⟩ ⟨Function.curry C⟩ ↔
      ∀ a b c : S, B (a, C (b, c)) = C (B (a, b), B (a, c))) := by
  letI : Mul S := ⟨Function.curry B⟩
  letI : Add S := ⟨Function.curry C⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    constructor
    · rintro ⟨h⟩
      exact h
    · exact fun h => ⟨h⟩

abbrev LawsForOperationsOnPairs := @exercise_1_3_2_c

theorem exercise_1_3_2_d :
    (¬ ∀ a b : ℝ, a - b = b - a) ∧
    (¬ ∀ a b c : ℝ, (a - b) - c = a - (b - c)) ∧
    (¬ ∀ a b c : ℝ, (a - b) - c = (a - c) - (b - c)) ∧
    (¬ ∀ a b c : ℝ, a - (b - c) = (a - b) - (a - c)) ∧
    (¬ ∀ a b c : ℝ, (a + b) - c = (a - c) + (b - c)) ∧
    (¬ ∀ a b c : ℝ, a - (b + c) = (a - b) + (a - c)) ∧
    (¬ ∀ a b c : ℝ, (a * b) - c = (a - c) * (b - c)) ∧
    (¬ ∀ a b c : ℝ, a - (b * c) = (a - b) * (a - c)) ∧
    (∀ a b c : ℝ, (a - b) * c = a * c - b * c) ∧
    (∀ a b c : ℝ, a * (b - c) = a * b - a * c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sub_mul, mul_sub⟩
  · intro h; have e := h 1 0; norm_num at e
  · intro h; have e := h 0 0 1; norm_num at e
  · intro h; have e := h 0 0 1; norm_num at e
  · intro h; have e := h 1 0 0; norm_num at e
  · intro h; have e := h 0 0 1; norm_num at e
  · intro h; have e := h 1 0 0; norm_num at e
  · intro h; have e := h 0 0 1; norm_num at e
  · intro h; have e := h 2 0 0; norm_num at e

abbrev SubtractionLawCounterexamples := exercise_1_3_2_d

theorem p030_l28 :
    IsField ℚ ∧ ((Rat.castHom ℝ).fieldRange : Set ℝ) = Set.range ((↑) : ℚ → ℝ) ∧
    Real.sqrt 2 ∉ (Rat.castHom ℝ).fieldRange ∧
    ∀ a b : ℚ, (a : ℝ) + b ∈ (Rat.castHom ℝ).fieldRange ∧
      (a : ℝ) * b ∈ (Rat.castHom ℝ).fieldRange := by
  refine ⟨Field.toIsField ℚ, rfl, irrational_sqrt_two, ?_⟩
  intro a b
  exact ⟨RingHom.mem_fieldRange.mpr ⟨a + b, Rat.cast_add a b⟩,
    RingHom.mem_fieldRange.mpr ⟨a * b, Rat.cast_mul a b⟩⟩

abbrev RationalSubfieldOfTheReals := p030_l28

-- Note 1. Checking the conjugate supplies the inverse closure as well.
theorem note_1_3_3 :
    ∃ F : Subfield ℝ, ∀ z : ℝ, z ∈ F ↔ ∃ x y : ℚ, (x : ℝ) + y * Real.sqrt 2 = z := by
  let S : Set ℝ := {z | ∃ x y : ℚ, (x : ℝ) + y * Real.sqrt 2 = z}
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hz : (0 : ℝ) ∈ S := ⟨0, 0, by simp⟩
  have ha : ∀ {a b : ℝ}, a ∈ S → b ∈ S → a + b ∈ S := by
    rintro _ _ ⟨x, y, rfl⟩ ⟨u, v, rfl⟩
    refine ⟨x + u, y + v, ?_⟩
    simp only [Rat.cast_add]
    ring
  have hm : ∀ {a b : ℝ}, a ∈ S → b ∈ S → a * b ∈ S := by
    rintro _ _ ⟨x, y, rfl⟩ ⟨u, v, rfl⟩
    refine ⟨x * u + 2 * y * v, x * v + y * u, ?_⟩
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
    calc
      _ = (x : ℝ) * u + Real.sqrt 2 ^ 2 * y * v +
          ((x : ℝ) * v + (y : ℝ) * u) * Real.sqrt 2 := by rw [hs]
      _ = _ := by ring
  have hn : ∀ {a : ℝ}, a ∈ S → -a ∈ S := by
    rintro _ ⟨x, y, rfl⟩
    exact ⟨-x, -y, by simp only [Rat.cast_neg]; ring⟩
  have hi : ∀ a ∈ S, a⁻¹ ∈ S := by
    rintro _ ⟨x, y, rfl⟩
    by_cases h : (x : ℝ) + y * Real.sqrt 2 = 0
    · rw [h, inv_zero]
      exact hz
    have hc : (x : ℝ) - y * Real.sqrt 2 ≠ 0 := by
      intro he
      have he' := sub_eq_zero.mp he
      by_cases hy : (y : ℝ) = 0
      · apply h
        rw [he', hy, zero_mul, add_zero]
      · apply irrational_sqrt_two.ne_rat (x / y)
        rw [Rat.cast_div, eq_div_iff hy, mul_comm, ← he']
    let d : ℚ := x ^ 2 - 2 * y ^ 2
    have hd : (d : ℝ) = ((x : ℝ) + y * Real.sqrt 2) * ((x : ℝ) - y * Real.sqrt 2) := by
      simp only [d, Rat.cast_sub, Rat.cast_pow, Rat.cast_mul, Rat.cast_ofNat]
      rw [← sq_sub_sq, mul_pow, hs, mul_comm ((y : ℝ) ^ 2)]
    refine ⟨x / d, -y / d, ?_⟩
    rw [Rat.cast_div, Rat.cast_div, Rat.cast_neg, div_mul_eq_mul_div₀, ← add_div,
      neg_mul, ← sub_eq_add_neg]
    apply eq_inv_of_mul_eq_one_right
    rw [← mul_div_assoc, hd, div_self (mul_ne_zero h hc)]
  let F : Subfield ℝ :=
    { carrier := S
      zero_mem' := hz
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := ha
      mul_mem' := hm
      neg_mem' := hn
      inv_mem' := hi }
  exact ⟨F, fun _ => Iff.rfl⟩

abbrev QuadraticSubfieldWithRootTwo := note_1_3_3

theorem exercise_1_3_3 :
    ∃ F : Subfield ℝ, (Rat.castHom ℝ).fieldRange < F ∧ (F : Set ℝ) ≠ Set.univ := by
  obtain ⟨F, hF⟩ := note_1_3_3
  refine ⟨F, ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨q, rfl⟩ := RingHom.mem_fieldRange.mp ha
    exact (hF _).2 ⟨q, 0, by simp⟩
  · intro h
    have hs : Real.sqrt 2 ∈ F := (hF _).2 ⟨0, 1, by simp⟩
    exact p030_l28.2.2.1 (h hs)
  · intro he
    have hc : (F : Set ℝ).Countable := by
      apply (Set.countable_range (fun p : ℚ × ℚ => (p.1 : ℝ) + p.2 * Real.sqrt 2)).mono
      intro z hz
      obtain ⟨x, y, h⟩ := (hF z).1 hz
      exact ⟨(x, y), h⟩
    rw [he] at hc
    exact Set.not_countable_univ hc

abbrev ProperRealSubfieldStrictlyAboveRationals := exercise_1_3_3

-- The two labels are represented by 0 and 1, respectively.
theorem exercise_1_3_4 :
    Fintype.card (ZMod 2) = 2 ∧
    ((0 : ZMod 2) + 0 = 0 ∧ (1 : ZMod 2) + 1 = 0 ∧
      (0 : ZMod 2) + 1 = 1 ∧ (1 : ZMod 2) + 0 = 1) ∧
    ((0 : ZMod 2) * 0 = 0 ∧ (0 : ZMod 2) * 1 = 0 ∧
      (1 : ZMod 2) * 0 = 0 ∧ (1 : ZMod 2) * 1 = 1) ∧
    p028_l20 (ZMod 2) := by
  exact ⟨ZMod.card 2, by decide, by decide, (p030_l27 (ZMod 2)).2 (Field.toIsField (ZMod 2))⟩

abbrev TwoElementFieldTable := exercise_1_3_4

theorem note_1_3_5 {K : Type*} [CommRing K] (x : K) :
    x ^ 2 = x * x ∧ (2 : K) = 1 + 1 ∧ 2 * x = x + x := by
  exact ⟨pow_two x, one_add_one_eq_two.symm, two_mul x⟩

abbrev SquareTwoAndDoubling := @note_1_3_5

theorem exercise_1_3_5 {K : Type*} [CommRing K] (x : K) :
    (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by
  calc
    (x + 1) ^ 2 = (x + 1) * (x + 1) := pow_two _
    _ = (x * x + x) + (x + 1) := by
      rw [add_mul, one_mul, mul_comm x (x + 1), add_mul, one_mul]
    _ = x ^ 2 + 2 * x + 1 := by
      rw [(note_1_3_5 x).1, (note_1_3_5 x).2.2]
      simp only [add_assoc]

abbrev SquareOfSuccessorInEveryCommutativeRing := @exercise_1_3_5

theorem exercise_1_3_5_real (x : ℝ) : (x + 1) ^ 2 = x ^ 2 + 2 * x + 1 := by
  exact exercise_1_3_5 x

abbrev RealSquareOfSuccessor := exercise_1_3_5_real

-- Each row and column is indexed by the canonical representative in [0,n).
theorem exercise_1_3_6 :
    Fintype.card (ZMod 5) = 5 ∧
    (∀ a b : ZMod 5, (a + b).val = (a.val + b.val) % 5 ∧
      (a * b).val = (a.val * b.val) % 5) ∧ p028_l20 (ZMod 5) := by
  letI : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact ⟨ZMod.card 5, fun a b => ⟨ZMod.val_add a b, ZMod.val_mul a b⟩,
    (p030_l27 (ZMod 5)).2 (Field.toIsField (ZMod 5))⟩

abbrev FiveElementFieldTables := exercise_1_3_6

theorem exercise_1_3_7 :
    Fintype.card (ZMod 6) = 6 ∧
    (∀ a b : ZMod 6, (a + b).val = (a.val + b.val) % 6 ∧
      (a * b).val = (a.val * b.val) % 6) ∧
    field_1_3_except_m4 (ZMod 6) ∧ (2 : ZMod 6) ≠ 0 ∧
    (∀ b : ZMod 6, 2 * b ≠ 1) ∧ ¬ p028_l20 (ZMod 6) := by
  have h2 : (2 : ZMod 6) ≠ 0 := by decide
  have h3 : (3 : ZMod 6) ≠ 0 := by decide
  have hz : (2 : ZMod 6) * 3 = 0 := by decide
  have hno : ∀ b : ZMod 6, 2 * b ≠ 1 := by
    intro b hb
    apply h3
    calc
      (3 : ZMod 6) = (2 * b) * 3 := by rw [hb, one_mul]
      _ = (2 * 3) * b := mul_right_comm _ _ _
      _ = 0 := by rw [hz, zero_mul]
  refine ⟨ZMod.card 6, fun a b => ⟨ZMod.val_add a b, ZMod.val_mul a b⟩,
    field_1_3_ring_laws _, h2, hno, ?_⟩
  intro h
  obtain ⟨b, hb⟩ := h.2 2 h2
  exact hno b hb

abbrev SixElementTablesFailOnlyReciprocals := exercise_1_3_7

end

end Bruckner.ElementaryRealAnalysis.Chapter01
