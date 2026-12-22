import Vasudeva.MetricSpaces.Chapter00.RationalSequences
import Vasudeva.MetricSpaces.Chapter00.Numbers

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter00

abbrev definition_0_10_1 : RationalCauchy → ℝ := Real.mk
abbrev RealClass := definition_0_10_1

theorem p024_l04 (ξ : ℝ) :
    (∃ x, RealClass x = ξ) ∧ ∀ x y, RealClass x = RealClass y ↔ x ≈ y :=
  ⟨Real.ind_mk (C := fun η => ∃ x, RealClass x = η) ξ (fun x => ⟨x, rfl⟩), fun _ _ => Real.mk_eq⟩
abbrev QuotientPresentation := p024_l04

theorem definition_0_10_2 (x y : RationalCauchy) :
    Real.mk x + Real.mk y = Real.mk (x + y) ∧ Real.mk x * Real.mk y = Real.mk (x * y) :=
  ⟨Real.mk_add.symm, Real.mk_mul.symm⟩
abbrev ClassArithmetic := definition_0_10_2

theorem proposition_0_10_3 {x y x' y' : RationalCauchy} (first : x ≈ x') (second : y ≈ y') :
    Real.mk (x + y) = Real.mk (x' + y') ∧ Real.mk (x * y) = Real.mk (x' * y') ∧
    Real.mk 0 = 0 ∧ Real.mk 1 = 1 ∧ Real.mk (-x) = -Real.mk x ∧
    (Real.mk x ≠ 0 → ∃ z : RationalCauchy, Real.mk x * Real.mk z = 1) := by
  obtain ⟨sum, product⟩ := proposition_0_9_7 first second
  refine ⟨Real.mk_eq.mpr sum, Real.mk_eq.mpr product, Real.mk_zero, Real.mk_one, Real.mk_neg, ?_⟩
  intro nonzero
  have notNull : ¬ RationalLimit x 0 := by
    intro tends
    exact nonzero ((Real.mk_eq.mpr ((proposition_0_9_5 x 0).mp tends)).trans Real.mk_zero)
  obtain ⟨_, z, _, _, inverse⟩ := proposition_0_9_8 notNull
  refine ⟨z, ?_⟩
  rw [← Real.mk_mul, ← Real.mk_one, Real.mk_eq, definition_0_9_4]
  exact inverse
abbrev FieldOperationsDescend := @proposition_0_10_3

theorem p024_l15 : ∃ x : RationalCauchy, Real.mk x ≠ 0 ∧ x 0 = 0 := by
  let values : ℕ → ℚ := fun n => if n = 0 then 0 else 1
  have tends : RationalLimit values 1 := by
    intro ε positive
    exact ⟨1, fun n later => by simpa [values, Nat.ne_of_gt later] using positive⟩
  let x : RationalCauchy := ⟨values, p021_l08 tends⟩
  have value : Real.mk x = 1 := (Real.mk_eq.mpr ((proposition_0_9_5 x 1).mp tends)).trans Real.mk_one
  exact ⟨x, value.symm ▸ one_ne_zero, rfl⟩
abbrev NonzeroClassWithZeroTerm := p024_l15

def definition_0_10_4 (x : ℕ → ℚ) := ∃ α > 0, ∃ start, ∀ n ≥ start, α < x n
abbrev PositiveSequence := definition_0_10_4

theorem p024_l26 {x y : ℕ → ℚ} (first : PositiveSequence x) (second : PositiveSequence y) :
    PositiveSequence (fun n => x n + y n) ∧ PositiveSequence (fun n => x n * y n) := by
  obtain ⟨α, pos, i, lower⟩ := first
  obtain ⟨β, pos', j, lower'⟩ := second
  constructor
  · exact ⟨α + β, add_pos pos pos', max i j, fun n later =>
      add_lt_add (lower n (le_of_max_le_left later)) (lower' n (le_of_max_le_right later))⟩
  · refine ⟨α * β, mul_pos pos pos', max i j, fun n later => ?_⟩
    have left := lower n (le_of_max_le_left later)
    have right := lower' n (le_of_max_le_right later)
    exact (mul_lt_mul_of_pos_right left pos').trans (mul_lt_mul_of_pos_left right (pos.trans left))
abbrev PositiveSequenceArithmetic := @p024_l26

private theorem positiveRepresentative (x : RationalCauchy) :
    0 < Real.mk x ↔ PositiveSequence x := by
  rw [Real.mk_pos]
  constructor
  · rintro ⟨α, pos, start, bound⟩
    exact ⟨α/2, half_pos pos, start, fun n later => (half_lt_self pos).trans_le (bound n later)⟩
  · rintro ⟨α, pos, start, bound⟩
    exact ⟨α, pos, start, fun n later => (bound n later).le⟩

theorem p024_l28 {x y : RationalCauchy} (positive : PositiveSequence x) (same : x ≈ y) :
    PositiveSequence y := by
  rw [← positiveRepresentative, ← Real.mk_eq.mpr same]
  exact (positiveRepresentative x).mpr positive
abbrev PositiveEquivalentRepresentative := @p024_l28

theorem definition_0_10_5 (ξ : ℝ) :
    0 < ξ ↔ ∃ x : RationalCauchy, Real.mk x = ξ ∧ PositiveSequence x := by
  obtain ⟨x, rfl⟩ := (p024_l04 ξ).1
  constructor
  · exact fun positive => ⟨x, rfl, (positiveRepresentative x).mp positive⟩
  · rintro ⟨y, equal, positive⟩
    exact equal ▸ (positiveRepresentative y).mpr positive
abbrev PositiveClassWitness := definition_0_10_5

theorem p025_l24 (ξ : ℝ) :
    0 < ξ ↔ ∀ x : RationalCauchy, Real.mk x = ξ → PositiveSequence x := by
  constructor
  · rintro positive x rfl
    exact (positiveRepresentative x).mp positive
  · intro every
    obtain ⟨x, rfl⟩ := (p024_l04 ξ).1
    exact (positiveRepresentative x).mpr (every x rfl)
abbrev EveryRepresentativePositive := p025_l24

theorem p025_l28 {ξ η : ℝ} (first : 0 < ξ) (second : 0 < η) :
    0 < ξ + η ∧ 0 < ξ * η := ⟨add_pos first second, mul_pos first second⟩
abbrev PositiveRealArithmetic := @p025_l28

theorem proposition_0_10_6 (ξ : ℝ) :
    (ξ = 0 ∨ 0 < ξ ∨ 0 < -ξ) ∧ ¬ (ξ = 0 ∧ 0 < ξ) ∧ ¬ (ξ = 0 ∧ 0 < -ξ) ∧
      ¬ (0 < ξ ∧ 0 < -ξ) := by
  refine ⟨(p012_l10 ξ ξ).2.2, ?_, ?_, ?_⟩ <;> rintro ⟨first, second⟩ <;> linarith
abbrev ExclusiveRealTrichotomy := proposition_0_10_6

theorem definition_0_10_7 (ξ η : ℝ) :
    (η < ξ ↔ 0 < ξ - η) ∧ (ξ = 0 → |ξ| = 0) ∧ (0 < ξ → |ξ| = ξ) ∧
      (0 < -ξ → |ξ| = -ξ) :=
  ⟨sub_pos.symm, fun zero => by simp [zero], abs_of_pos, fun neg => abs_of_neg (neg_pos.mp neg)⟩
abbrev ClassOrderAndModulus := definition_0_10_7

theorem p025_l39 {ξ η : ℝ} (greater : η < ξ) (ζ : ℝ) :
    (ζ < η → ζ < ξ) ∧ η + ζ < ξ + ζ ∧ (0 < ζ → η * ζ < ξ * ζ) :=
  ⟨fun lower => lower.trans greater, by linarith, mul_lt_mul_of_pos_right greater⟩
abbrev OrderCompatibility := @p025_l39

def embedRational (x : ℚ) := Real.mk (CauSeq.const abs x)

theorem proposition_0_10_8 :
    Function.Injective embedRational ∧ embedRational 0 = 0 ∧ embedRational 1 = 1 ∧
    ∀ x y : ℚ, embedRational (x + y) = embedRational x + embedRational y ∧
      embedRational (x * y) = embedRational x * embedRational y ∧
      (embedRational x < embedRational y ↔ x < y) ∧ embedRational |x| = |embedRational x| := by
  have formula : embedRational = fun q : ℚ => (q : ℝ) := funext fun _ => Real.mk_const
  rw [formula]
  exact ⟨Rat.cast_injective, Rat.cast_zero, Rat.cast_one,
    fun x y => ⟨Rat.cast_add x y, Rat.cast_mul x y, Rat.cast_lt, Rat.cast_abs x⟩⟩
abbrev ConstantSequenceEmbedding := proposition_0_10_8

theorem proposition_0_10_9 (x : RationalCauchy) :
    ∃ y : RationalCauchy, (∀ n, y n = |x n|) ∧ |Real.mk x| = Real.mk y := by
  refine ⟨x ⊔ (-x), fun _ => rfl, ?_⟩
  rw [Real.mk_sup, Real.mk_neg]
  rfl
abbrev TermwiseModulus := proposition_0_10_9

end Vasudeva.MetricSpaces.Chapter00
