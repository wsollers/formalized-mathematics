import Bruckner.ElementaryRealAnalysis.Chapter05.LimitAlgebra
import Bruckner.ElementaryRealAnalysis.Chapter02.LimitAlgebra

/-! §5.2.3, Exercises 5.2.12–16. The direct arguments choose radii
before the test point. The sequential arguments use the laws of §2.7. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

variable {E F : Set ℝ} {x L M : ℝ} {f g : ℝ → ℝ}

/-- The limit of `g` alone does not allow a tolerance depending on `y`.
For `g y = y` and `f y = 1/y` on the positive ray even ε = 1 fails. -/
theorem exercise_5_2_12 :
    ∃ f g : ℝ → ℝ, (0 : ℝ) ∈ derivedSet (Ioi 0) ∧
      Tendsto g (𝓝[Ioi 0 \ {0}] 0) (𝓝 0) ∧
      ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Ioi (0 : ℝ), y ≠ 0 → |y - 0| < δ →
        |g y - 0| < 1 / (2 * |f y| + 1) := by
  refine ⟨fun y => 1 / y, fun y => y, ?_, tendsto_nhdsWithin_of_tendsto_nhds tendsto_id, ?_⟩
  · rw [p285_l11, sdiff_singleton_eq_self (s := Ioi (0 : ℝ)) (lt_irrefl (0 : ℝ))]
    infer_instance
  rintro ⟨δ, hδ, h⟩
  let y := δ / 2
  have hy : 0 < y := half_pos hδ
  have hb : |y - 0| < 1 / (2 * |1 / y| + 1) :=
    h y hy hy.ne' (by rw [sub_zero, abs_of_pos hy]; exact half_lt_self hδ)
  rw [sub_zero, abs_of_pos hy, abs_of_pos (one_div_pos.mpr hy),
    lt_div_iff₀ (show 0 < 2 * (1 / y) + 1 by positivity)] at hb
  linarith [mul_one_div_cancel hy.ne']

abbrev VariableToleranceDoesNotFollowFromSecondLimit := exercise_5_2_12

theorem exercise_5_2_12_repair (hx : x ∈ derivedSet (E ∩ F))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (hg : Tendsto g (𝓝[F \ {x}] x) (𝓝 M))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ E ∩ F, y ≠ x → |y - x| < δ →
      |g y - M| < ε / (2 * |f y| + 1) := by
  obtain ⟨_, _, hf', hg'⟩ := p305_l37 hx hf hg
  obtain ⟨a, ha, hfa⟩ := (definition_5_1 hx f L).mp hf' 1 zero_lt_one
  obtain ⟨b, hb, hgb⟩ := (definition_5_1 hx g M).mp hg'
    (ε / (2 * (|L| + 1) + 1)) (by positivity)
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro y hy hn hd
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hd
  have he := (abs_abs_sub_abs_le_abs_sub (f y) L).trans_lt (hfa y hy hn h₁)
  apply (hgb y hy hn h₂).trans_le
  exact div_le_div_of_nonneg_left hε.le (by positivity) (by linarith [(abs_lt.mp he).2])

abbrev UniformBoundJustifiesTheMovingTolerance := @exercise_5_2_12_repair

theorem exercise_5_2_13 (hx : x ∈ derivedSet E)
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (C : ℝ) :
    Tendsto (fun y => C * f y) (𝓝[E \ {x}] x) (𝓝 (C * L)) := by
  apply (definition_5_1 hx _ _).mpr
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := (definition_5_1 hx f L).mp hf (ε / (|C| + 1)) (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro y hy hn h
  have hb := (lt_div_iff₀ (show 0 < |C| + 1 by positivity)).mp (hd y hy hn h)
  rw [← mul_sub, abs_mul]
  linarith [abs_nonneg (f y - L)]

abbrev ScalarMultipleLimitByEpsilonDelta := @exercise_5_2_13

theorem exercise_5_2_13_sequential (hx : x ∈ derivedSet E)
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (C : ℝ) :
    Tendsto (fun y => C * f y) (𝓝[E \ {x}] x) (𝓝 (C * L)) := by
  apply (definition_5_4 hx _ _).mpr
  intro u hu hn ht
  exact Chapter02.theorem_2_14 _ L C ((definition_5_4 hx f L).mp hf u hu hn ht)

abbrev ScalarMultipleLimitBySequences := @exercise_5_2_13_sequential

theorem exercise_5_2_14 (hx : x ∈ derivedSet (E ∩ F))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (hg : Tendsto g (𝓝[F \ {x}] x) (𝓝 M)) :
    Tendsto (fun y => f y + g y) (𝓝[(E ∩ F) \ {x}] x) (𝓝 (L + M)) ∧
      Tendsto (fun y => f y - g y) (𝓝[(E ∩ F) \ {x}] x) (𝓝 (L - M)) := by
  obtain ⟨_, _, hf', hg'⟩ := p305_l37 hx hf hg
  have both (ε : ℝ) (hε : 0 < ε) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ E ∩ F, y ≠ x → |y - x| < δ →
        |f y + g y - (L + M)| < ε ∧ |f y - g y - (L - M)| < ε := by
    obtain ⟨a, ha, hfa⟩ := (definition_5_1 hx f L).mp hf' (ε / 2) (half_pos hε)
    obtain ⟨b, hb, hgb⟩ := (definition_5_1 hx g M).mp hg' (ε / 2) (half_pos hε)
    refine ⟨min a b, lt_min ha hb, ?_⟩
    intro y hy hn hd
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hd
    obtain ⟨hl, hu⟩ := abs_lt.mp (hfa y hy hn h₁)
    obtain ⟨hl', hu'⟩ := abs_lt.mp (hgb y hy hn h₂)
    constructor <;> apply abs_lt.mpr <;> constructor <;> linarith
  constructor <;> apply (definition_5_1 hx _ _).mpr <;> intro ε hε
  · obtain ⟨δ, hδ, h⟩ := both ε hε
    exact ⟨δ, hδ, fun y hy hn hd => (h y hy hn hd).1⟩
  · obtain ⟨δ, hδ, h⟩ := both ε hε
    exact ⟨δ, hδ, fun y hy hn hd => (h y hy hn hd).2⟩

abbrev SumAndDifferenceLimitsByEpsilonDelta := @exercise_5_2_14

theorem exercise_5_2_14_sequential (hx : x ∈ derivedSet (E ∩ F))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (hg : Tendsto g (𝓝[F \ {x}] x) (𝓝 M)) :
    Tendsto (fun y => f y + g y) (𝓝[(E ∩ F) \ {x}] x) (𝓝 (L + M)) ∧
      Tendsto (fun y => f y - g y) (𝓝[(E ∩ F) \ {x}] x) (𝓝 (L - M)) := by
  obtain ⟨_, _, hf', hg'⟩ := p305_l37 hx hf hg
  have both (u : ℕ → ℝ) (hu : ∀ n, u n ∈ E ∩ F) (hn : ∀ n, u n ≠ x)
      (ht : Tendsto u atTop (𝓝 x)) :=
    Chapter02.theorem_2_15 _ _ L M ((definition_5_4 hx f L).mp hf' u hu hn ht)
      ((definition_5_4 hx g M).mp hg' u hu hn ht)
  constructor <;> apply (definition_5_4 hx _ _).mpr <;> intro u hu hn ht
  · exact (both u hu hn ht).1
  · exact (both u hu hn ht).2

abbrev SumAndDifferenceLimitsBySequences := @exercise_5_2_14_sequential

theorem exercise_5_2_15 (hx : x ∈ derivedSet (E ∩ F))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (hg : Tendsto g (𝓝[F \ {x}] x) (𝓝 M))
    (hM : M ≠ 0) :
    x ∈ derivedSet ((E ∩ F) ∩ {y | g y ≠ 0}) ∧
      Tendsto (fun y => f y / g y) (𝓝[((E ∩ F) ∩ {y | g y ≠ 0}) \ {x}] x) (𝓝 (L / M)) := by
  have ha := (note_105 hx hg hM).1
  obtain ⟨_, _, hf', hg'⟩ := p305_l37 hx hf hg
  refine ⟨ha, (definition_5_4 ha _ _).mpr ?_⟩
  intro u hu hn ht
  have hdom (n : ℕ) : u n ∈ E ∩ F := (hu n).1
  exact Chapter02.theorem_2_17 _ _ L M ((definition_5_4 hx f L).mp hf' u hdom hn ht)
    ((definition_5_4 hx g M).mp hg' u hdom hn ht) (fun n => (hu n).2) hM

abbrev QuotientLimitByAdmissibleSequences := @exercise_5_2_15

theorem exercise_5_2_16 (hx : x ∈ derivedSet (E ∩ F))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (hg : Tendsto g (𝓝[F \ {x}] x) (𝓝 M)) :
    Tendsto (fun y => f y * g y) (𝓝[(E ∩ F) \ {x}] x) (𝓝 (L * M)) := by
  apply (definition_5_1 hx _ _).mpr
  intro ε hε
  have hf' := (p305_l37 hx hf hg).2.2.1
  obtain ⟨a, ha, hfa⟩ := (definition_5_1 hx f L).mp hf' (ε / (2 * |M| + 1)) (by positivity)
  obtain ⟨b, hb, hgb⟩ := exercise_5_2_12_repair hx hf hg ε hε
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro y hy hn hd
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hd
  have hu := (lt_div_iff₀ (show 0 < 2 * |M| + 1 by positivity)).mp (hfa y hy hn h₁)
  have hv := (lt_div_iff₀ (show 0 < 2 * |f y| + 1 by positivity)).mp (hgb y hy hn h₂)
  apply lt_of_le_of_lt (Chapter02.p078_l06 (f y) (g y) L M)
  linarith [abs_nonneg (f y - L), abs_nonneg (g y - M)]

abbrev ProductLimitWithTheCorrectedTolerance := @exercise_5_2_16

/-- This proof avoids choosing a uniform local bound or splitting the error. -/
theorem exercise_5_2_16_sequential (hx : x ∈ derivedSet (E ∩ F))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 L)) (hg : Tendsto g (𝓝[F \ {x}] x) (𝓝 M)) :
    Tendsto (fun y => f y * g y) (𝓝[(E ∩ F) \ {x}] x) (𝓝 (L * M)) := by
  obtain ⟨_, _, hf', hg'⟩ := p305_l37 hx hf hg
  apply (definition_5_4 hx _ _).mpr
  intro u hu hn ht
  exact Chapter02.theorem_2_16 _ _ L M ((definition_5_4 hx f L).mp hf' u hu hn ht)
    ((definition_5_4 hx g M).mp hg' u hu hn ht)

abbrev ProductLimitBySequences := @exercise_5_2_16_sequential

end Bruckner.ElementaryRealAnalysis.Chapter05
