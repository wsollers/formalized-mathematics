import Tao.Analysis1.AppendixA.Variables
import Tao.Analysis1.Chapter05.Roots

/-! §A.5. The order of play specifies which earlier moves a response can use. -/

namespace Tao.Analysis1.AppendixA

open Chapter05

variable {α β : Type*}

theorem p341_l24 (x : ℝ) (hx : 0 < x) : ∃ y : ℝ, 0 < y ∧ y ^ 2 = x :=
  ⟨RootOf x hx.le 2 (by decide), PositiveRoot x hx 2 (by decide),
    RootPowerIdentity x hx.le 2 (by decide)⟩

abbrev PositiveSquareRootExists := p341_l24

theorem p341_l35 : ∃ reply : {x : ℝ // 0 < x} → {y : ℝ // 0 < y},
    ∀ x, (reply x).val ^ 2 = x.val :=
  ⟨fun x => ⟨RootOf x.val x.property.le 2 (by decide),
      PositiveRoot x.val x.property 2 (by decide)⟩,
    fun x => RootPowerIdentity x.val x.property.le 2 (by decide)⟩

abbrev SquareRootResponse := p341_l35

theorem p342_l06 (white : α → Prop) :
    ((¬∀ x, white x) ↔ ∃ x, ¬white x) ∧
    ∃ W : Bool → Prop, (¬∀ x, W x) ∧ ¬(∀ x, ¬W x) :=
  ⟨p339_l26 white, fun b => b = true, fun h => Bool.false_ne_true (h false),
    fun h => h true rfl⟩

abbrev NotEverySwan := @p342_l06

theorem p342_l10 :
    let D := Set.Ioo (0 : ℝ) (Real.pi / 2)
    ((¬∀ x ∈ D, 0 ≤ Real.cos x) ↔ ∃ x ∈ D, Real.cos x < 0) ∧
    (∀ x ∈ D, 0 ≤ Real.cos x) ∧ ¬(∀ x ∈ D, Real.cos x < 0) := by
  intro D
  have pos (x : ℝ) (hx : x ∈ D) : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have mem : Real.pi / 4 ∈ D := by
    constructor <;> linarith [Real.pi_pos]
  refine ⟨?_, fun x hx => (pos x hx).le, fun h => (pos _ mem).not_gt (h _ mem)⟩
  rw [not_forall]
  exact exists_congr fun x => Classical.not_imp.trans (and_congr_right' not_le)

abbrev NegatedCosineBound := p342_l10

theorem p342_l13 (black : α → Prop) :
    ((¬∃ x, black x) ↔ ∀ x, ¬black x) ∧
    ∃ B : Bool → Prop, (∃ x, ¬B x) ∧ (∃ x, B x) :=
  ⟨not_exists, fun b => b = true, ⟨false, Bool.false_ne_true⟩, true, rfl⟩

abbrev NoBlackSwan := @p342_l13

theorem p342_l16 :
    ((¬∃ x : ℝ, x ^ 2 + x + 1 = 0) ↔ ∀ x : ℝ, x ^ 2 + x + 1 ≠ 0) ∧
    (∀ x : ℝ, x ^ 2 + x + 1 ≠ 0) ∧ (∃ x : ℝ, x ^ 2 + x + 1 ≠ 0) :=
  ⟨not_exists, fun x => ne_of_gt (by nlinarith [sq_nonneg (2 * x + 1)]),
    0, by norm_num⟩

abbrev NegatedQuadraticRoot := p342_l16

theorem p342_l20 (P : α → Prop) (h : ∀ x, P x) (f : β → α) : ∀ y, P (f y) :=
  fun y => h (f y)

abbrev UniversalInstantiation := @p342_l20

theorem p342_l23 :
    (Real.pi + 1) ^ 2 = Real.pi ^ 2 + 2 * Real.pi + 1 ∧
    ∀ y : ℝ, (Real.cos y + 1) ^ 2 = Real.cos y ^ 2 + 2 * Real.cos y + 1 :=
  ⟨p338_l32 _, p342_l20 (fun x : ℝ => (x + 1) ^ 2 = x ^ 2 + 2 * x + 1)
    p338_l32 Real.cos⟩

abbrev PiAndCosineAssignments := p342_l23

theorem p342_l30 : (∃ x : ℝ, x ^ 2 + 2 * x - 8 = 0) ∧
    Real.pi ^ 2 + 2 * Real.pi - 8 ≠ 0 :=
  ⟨p340_l31.2.2.1, ne_of_gt (by nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)])⟩

abbrev PiIsNotTheWitness := p342_l30

theorem p342_l35 (P : α → Prop) (Q : Prop) :
    ((∃ x, P x) → Q) ↔ ∀ x, P x → Q :=
  ⟨fun f x h => f ⟨x, h⟩, fun g ⟨x, h⟩ => g x h⟩

abbrev UseAnUnspecifiedWitness := @p342_l35

theorem remark_A_5_1 (human mortal : α → Prop) (socrates : α)
    (major : ∀ x, human x → mortal x) (minor : human socrates) : mortal socrates :=
  major socrates minor

abbrev MortalitySyllogism := @remark_A_5_1

-- Unary observations alone cannot recover a comparison that separates indistinguishable inputs.
theorem remark_A_5_1_relations (obs : ℕ → α) (h : obs 0 = obs 1) :
    (¬∃ R : α → α → Prop, ∀ a b, R (obs a) (obs b) ↔ a = b) ∧
    (¬∃ R : α → α → Prop, ∀ a b, R (obs a) (obs b) ↔ a < b) := by
  constructor
  · rintro ⟨R, spec⟩
    have t := (spec 0 0).mpr rfl
    exact Nat.zero_ne_one ((spec 0 1).mp (by rw [← h]; exact t))
  · rintro ⟨R, spec⟩
    have t := (spec 0 1).mpr Nat.zero_lt_one
    rw [← h] at t
    exact lt_irrefl _ ((spec 0 0).mp t)

abbrev UnaryDataCanMissRelations := @remark_A_5_1_relations

theorem p343_l13 (R : α → β → Prop) : (∀ a b, R a b) ↔ ∀ b a, R a b :=
  forall_comm

abbrev CommuteUniversals := @p343_l13

theorem p343_l16 :
    let P := fun a b : ℝ => (a + b) ^ 2 = a ^ 2 + 2 * a * b + b ^ 2
    ((∀ a b, P a b) ↔ ∀ b a, P a b) ∧ (∀ a b, P a b) := by
  intro P
  exact ⟨p343_l13 P, fun a b => by unfold P; ring⟩

abbrev SwapExpansionVariables := p343_l16

theorem p343_l22 (R : α → β → Prop) : (∃ a b, R a b) ↔ ∃ b a, R a b :=
  exists_comm

abbrev CommuteExistentials := @p343_l22

theorem p343_l24 :
    let P := fun a b : ℝ => a ^ 2 + b ^ 2 = 0
    ((∃ a b, P a b) ↔ ∃ b a, P a b) ∧ (∃ a b, P a b) := by
  intro P
  exact ⟨p343_l22 P, 0, 0, by unfold P; norm_num⟩

abbrev SwapZeroSquareWitnesses := p343_l24

theorem p343_l31 (n : ℤ) : ∃ m : ℤ, n < m := ⟨n + 1, by omega⟩

abbrev LargerIntegerResponse := p343_l31

theorem p343_l33 : ¬∃ m : ℤ, ∀ n : ℤ, n < m := by
  rintro ⟨m, h⟩
  obtain ⟨n, hn⟩ := p343_l31 m
  exact hn.not_gt (h n)

abbrev NoUniformLargerInteger := p343_l33

theorem p344_l09 (R : α → β → Prop) :
    ((∀ a, ∃ b, R a b) ↔ ∃ f : α → β, ∀ a, R a (f a)) ∧
    ((∃ b, ∀ a, R a b) → ∀ a, ∃ b, R a b) :=
  ⟨⟨fun h => ⟨fun a => Classical.choose (h a), fun a => Classical.choose_spec (h a)⟩,
    fun ⟨f, hf⟩ a => ⟨f a, hf a⟩⟩, fun ⟨b, hb⟩ a => ⟨b, hb a⟩⟩

abbrev DependentVersusFixedStrategy := @p344_l09

-- The opponent chooses universal moves; the prover chooses existential moves.
theorem exercise_A_5_1_a :
    ¬(∀ x : ℝ, 0 < x → ∀ y : ℝ, 0 < y → y ^ 2 = x) ∧
    (0 < (1 : ℝ) ∧ 0 < (2 : ℝ) ∧ (2 : ℝ) ^ 2 ≠ 1) :=
  ⟨fun win => (by norm_num : (2 : ℝ) ^ 2 ≠ 1) (win 1 one_pos 2 (by norm_num)),
    by norm_num⟩

abbrev OpponentChoosesUnequalPair := exercise_A_5_1_a

theorem exercise_A_5_1_b :
    ¬(∃ x : ℝ, 0 < x ∧ ∀ y : ℝ, 0 < y → y ^ 2 = x) ∧
    ∀ x : ℝ, 0 < x → 0 < x + 1 ∧ (x + 1) ^ 2 ≠ x := by
  have lose (x : ℝ) (hx : 0 < x) : 0 < x + 1 ∧ (x + 1) ^ 2 ≠ x :=
    ⟨by linarith, ne_of_gt (by nlinarith [sq_nonneg x])⟩
  exact ⟨fun ⟨x, hx, win⟩ => (lose x hx).2 (win _ (lose x hx).1), lose⟩

abbrev OpponentAnswersWithSuccessor := exercise_A_5_1_b

theorem exercise_A_5_1_c : ∃ x : ℝ, 0 < x ∧ ∃ y : ℝ, 0 < y ∧ y ^ 2 = x :=
  ⟨1, one_pos, 1, one_pos, one_pow _⟩

abbrev PlayerChoosesBothOnes := exercise_A_5_1_c

theorem exercise_A_5_1_d (y : ℝ) (hy : 0 < y) : ∃ x : ℝ, 0 < x ∧ y ^ 2 = x :=
  ⟨y ^ 2, pow_pos hy _, rfl⟩

abbrev PlayerRespondsBySquaring := exercise_A_5_1_d

theorem exercise_A_5_1_e :
    ¬(∃ y : ℝ, 0 < y ∧ ∀ x : ℝ, 0 < x → y ^ 2 = x) ∧
    ∀ y : ℝ, 0 < y → 0 < y ^ 2 + 1 ∧ y ^ 2 ≠ y ^ 2 + 1 := by
  have lose (y : ℝ) : 0 < y ^ 2 + 1 ∧ y ^ 2 ≠ y ^ 2 + 1 :=
    ⟨by linarith [sq_nonneg y], by linarith⟩
  exact ⟨fun ⟨y, _, win⟩ => (lose y).2 (win _ (lose y).1), fun y _ => lose y⟩

abbrev OpponentAddsOneToSquare := exercise_A_5_1_e

end Tao.Analysis1.AppendixA
