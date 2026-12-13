import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Irrational

/-! ## §1.9 — Rational density and related sets

All positive numerator, denominator and exponent indices start at `n + 1`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter01

open scoped Real

theorem definition_1_14 (E : Set ℝ) :
    Dense E ↔ ∀ a b : ℝ, a < b → ∃ x ∈ E, a < x ∧ x < b := by
  exact dense_iff_exists_between

abbrev DensityByOpenIntervals := definition_1_14

theorem theorem_1_15 : Dense (Set.range ((↑) : ℚ → ℝ)) := by
  exact Rat.denseRange_cast

abbrev RationalNumbersAreDense := theorem_1_15

theorem p042_l09 (a b : ℝ) (hab : a < b) : ∃ q : ℚ, (q : ℝ) ∈ Set.Ioo a b := by
  exact exists_rat_btwn hab

abbrev RationalInEveryOpenInterval := p042_l09

theorem p042_l12 : Irrational π := by
  exact irrational_pi

abbrev PiIsIrrational := p042_l12

/-- Explicit absolute errors for the three sample approximations. -/
theorem p042_l13 :
    |π - 3| < 0.15 ∧ |π - 22 / 7| < 0.002 ∧ |π - 3.14159| < 0.000003 := by
  refine ⟨abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩, abs_lt.mpr ⟨?_, ?_⟩⟩ <;>
    linarith only [Real.pi_gt_d6, Real.pi_lt_d6]

abbrev ErrorsOfThreePiApproximations := p042_l13

theorem p042_l17 (x ε : ℝ) (hε : 0 < ε) : ∃ q : ℚ, |x - (q : ℝ)| < ε := by
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show x - ε < x + ε by linarith)
  exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

abbrev ArbitraryRationalApproximation := p042_l17

/-- The denominator and floor construction in the proof of 1.15, including its error bound. -/
theorem p042_l25 (x y : ℝ) (hxy : x < y) :
    ∃ (n : ℕ) (m : ℤ), let d := (n : ℝ) + 1;
      1 / (y - x) < d ∧ d * x + 1 < d * y ∧
      (m : ℝ) ≤ d * x + 1 ∧ d * x + 1 < (m : ℝ) + 1 ∧
      x < (m : ℝ) / d ∧ (m : ℝ) / d ≤ x + 1 / d ∧ x + 1 / d < y := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxy)
  let d := (n : ℝ) + 1
  have hd : 0 < d := n.cast_add_one_pos
  have hgap : 1 < (y - x) * d := (div_lt_iff₀ hd).mp hn
  let m := ⌊d * x + 1⌋
  have hm : (m : ℝ) ≤ d * x + 1 ∧ d * x + 1 < (m : ℝ) + 1 :=
    Int.floor_eq_iff.mp rfl
  refine ⟨n, m, (div_lt_iff₀ (sub_pos.mpr hxy)).mpr ?_, ?_, hm.1, hm.2, ?_, ?_, ?_⟩
  · rw [mul_comm]
    exact hgap
  · change d * x + 1 < d * y
    linarith
  · apply (lt_div_iff₀ hd).mpr
    linarith [hm.2]
  · apply (div_le_iff₀ hd).mpr
    rw [add_mul, div_mul_cancel₀ _ hd.ne']
    linarith [hm.1]
  · change x + 1 / d < y
    change 1 / d < y - x at hn
    linarith

abbrev RationalGridConstruction := p042_l25

theorem exercise_1_9_1 (E : Set ℝ) :
    Dense E ↔ ∀ a b : ℝ, a < b → (E ∩ Set.Ioo a b).Infinite := by
  constructor
  · intro h a b hab hf
    obtain ⟨x, hx, hax, hxb⟩ := h.exists_between hab
    obtain ⟨m, hm, hmax⟩ := Set.exists_max_image (E ∩ Set.Ioo a b) id hf
      ⟨x, hx, hax, hxb⟩
    obtain ⟨y, hy, hmy, hyb⟩ := h.exists_between hm.2.2
    exact hmy.not_ge (hmax y ⟨hy, hm.2.1.trans hmy, hyb⟩)
  · intro h
    apply dense_of_exists_between
    intro a b hab
    obtain ⟨x, hx, hx'⟩ := (h a b hab).nonempty
    exact ⟨x, hx, hx'⟩

abbrev DensityIffInfinitelyManyInEachInterval := exercise_1_9_1

theorem exercise_1_9_2 :
    ∃ q : ℚ, q = 22 / 7 ∧ π < (q : ℝ) ∧ (q : ℝ) < √10 := by
  refine ⟨22 / 7, rfl, ?_, ?_⟩
  · push_cast
    linarith only [Real.pi_lt_d4]
  · push_cast
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)

abbrev RationalBetweenPiAndRootTen := exercise_1_9_2

theorem exercise_1_9_3 (E A : Set ℝ) (h : Dense E) (hEA : E ⊆ A) : Dense A := by
  exact h.mono hEA

abbrev SupersetOfDenseSetIsDense := exercise_1_9_3

/-- The complement has empty interior. It may be dense itself or even empty. -/
theorem exercise_1_9_4 :
    (∀ E : Set ℝ, Dense E → interior Eᶜ = ∅) ∧
    (∃ E : Set ℝ, Dense E ∧ Dense Eᶜ) ∧
    (∃ E : Set ℝ, Dense E ∧ Eᶜ = ∅ ∧ ¬ Dense Eᶜ) := by
  refine ⟨fun _ h => h.interior_compl, ⟨_, theorem_1_15, dense_irrational⟩,
    ⟨Set.univ, dense_univ, Set.compl_univ, ?_⟩⟩
  intro h
  obtain ⟨x, hx⟩ := h.nonempty
  exact hx (Set.mem_univ x)

abbrev ComplementsOfDenseSets := exercise_1_9_4

/-- Even the empty set occurs: adjoining the rationals and irrationals separately
realizes an arbitrary prescribed intersection. -/
theorem exercise_1_9_5 (S : Set ℝ) :
    ∃ E F : Set ℝ, Dense E ∧ Dense F ∧ E ∩ F = S := by
  let Q := Set.range ((↑) : ℚ → ℝ)
  have hQ : Dense Qᶜ := dense_irrational
  refine ⟨S ∪ Q, S ∪ Qᶜ, theorem_1_15.mono (fun _ hx => Or.inr hx),
    hQ.mono (fun _ hx => Or.inr hx), ?_⟩
  ext x
  constructor
  · rintro ⟨hs | hq, hs' | hq'⟩
    · exact hs
    · exact hs
    · exact hs'
    · exact (hq' hq).elim
  · intro hx
    exact ⟨Or.inl hx, Or.inl hx⟩

abbrev AnySetIsIntersectionOfTwoDenseSets := exercise_1_9_5

theorem exercise_1_9_6 :
    Dense {x : ℝ | ∃ (m : ℤ) (n : ℕ), x = (m : ℝ) / 2 ^ (n + 1)} := by
  apply dense_of_exists_between
  intro a b hab
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (b - a)⁻¹ (show (1 : ℝ) < 2 by norm_num)
  have hpow : (b - a)⁻¹ < (2 : ℝ) ^ (n + 1) := by
    rw [pow_succ]
    linarith [pow_pos (show (0 : ℝ) < 2 by norm_num) n]
  have hden : (b - a)⁻¹ < ((↑((2 : ℕ) ^ (n + 1))) : ℝ) := by
    push_cast
    exact hpow
  obtain ⟨m, hm, hm'⟩ := exists_div_btwn hab hden
  push_cast at hm hm'
  exact ⟨_, ⟨m, n, rfl⟩, hm, hm'⟩

abbrev PositiveExponentDyadicsAreDense := exercise_1_9_6

private theorem signedMagnitude (z : ℤ) (hz : z ≠ 0) :
    ∃ n : ℕ, (z : ℝ) = (n : ℝ) + 1 ∨ (z : ℝ) = -((n : ℝ) + 1) := by
  rcases lt_or_gt_of_ne hz with h | h
  · have heq : z = -((↑(-z - 1).toNat : ℤ) + 1) := by omega
    exact ⟨(-z - 1).toNat, Or.inr (by exact_mod_cast heq)⟩
  · have heq : z = (↑(z - 1).toNat : ℤ) + 1 := by omega
    exact ⟨(z - 1).toNat, Or.inl (by exact_mod_cast heq)⟩

/-- The missing zero leaves two consecutive mesh widths free around the origin. -/
private theorem signedGridGap (d : ℝ) (hd : 0 < d) :
    let G := {x : ℝ | ∃ m : ℕ, x = ((m : ℝ) + 1) / d ∨ x = -((m : ℝ) + 1) / d}
    IsGreatest {l : ℝ | ∃ a b : ℝ, a < b ∧ Disjoint (Set.Ioo a b) G ∧ l = b - a}
      (2 / d) := by
  intro G
  constructor
  · refine ⟨-1 / d, 1 / d, (div_lt_div_iff_of_pos_right hd).mpr (by norm_num),
      Set.disjoint_left.mpr ?_, by ring⟩
    rintro x hx ⟨m, rfl | rfl⟩
    · have h := (div_lt_div_iff_of_pos_right hd).mp hx.2
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · have h := (div_lt_div_iff_of_pos_right hd).mp hx.1
      linarith [Nat.cast_nonneg (α := ℝ) m]
  · rintro _ ⟨a, b, _, hdisj, rfl⟩
    apply (le_div_iff₀ hd).mpr
    by_contra! h
    have hgrid : ∃ z : ℤ, z ≠ 0 ∧ a * d < z ∧ (z : ℝ) < b * d := by
      let k := ⌊a * d⌋ + 1
      have hk : a * d < (k : ℝ) ∧ (k : ℝ) ≤ a * d + 1 := by
        dsimp [k]
        push_cast
        exact ⟨Int.lt_floor_add_one _, add_le_add_left (Int.floor_le _) _⟩
      by_cases hk0 : k = 0
      · rw [hk0, Int.cast_zero] at hk
        refine ⟨1, one_ne_zero, ?_, ?_⟩ <;> rw [Int.cast_one] <;> linarith [hk.1, hk.2]
      · exact ⟨k, hk0, hk.1, by linarith [hk.2]⟩
    obtain ⟨z, hz, haz, hzb⟩ := hgrid
    have hzab : (z : ℝ) / d ∈ Set.Ioo a b :=
      ⟨(lt_div_iff₀ hd).mpr haz, (div_lt_iff₀ hd).mpr hzb⟩
    apply Set.disjoint_left.mp hdisj hzab
    obtain ⟨m, hm | hm⟩ := signedMagnitude z hz
    · exact ⟨m, Or.inl (by rw [hm])⟩
    · exact ⟨m, Or.inr (by rw [hm])⟩

theorem exercise_1_9_7_b :
    let G := {x : ℝ | ∃ m : ℕ,
      x = ((m : ℝ) + 1) / 2 ^ 100 ∨ x = -((m : ℝ) + 1) / 2 ^ 100}
    IsGreatest {l : ℝ | ∃ a b : ℝ, a < b ∧ Disjoint (Set.Ioo a b) G ∧ l = b - a}
      (2 / 2 ^ 100) := by
  exact signedGridGap (2 ^ 100) (by positivity)

abbrev LargestGapInSignedBinaryGrid := exercise_1_9_7_b

theorem exercise_1_9_7_a :
    ¬ Dense {x : ℝ | ∃ m : ℕ,
      x = ((m : ℝ) + 1) / 2 ^ 100 ∨ x = -((m : ℝ) + 1) / 2 ^ 100} := by
  intro h
  obtain ⟨a, b, hab, hdisj, _⟩ := exercise_1_9_7_b.1
  obtain ⟨x, hx, hxab⟩ := h.exists_between hab
  exact Set.disjoint_left.mp hdisj hxab hx

abbrev SignedBinaryGridIsNotDense := exercise_1_9_7_a

/-- Note 7: avoid zero even when the rescaled interval straddles it. -/
theorem note_1_9_8 (x y : ℝ) (hxy : x < y) :
    ∃ q : ℚ, q ≠ 0 ∧ x / √2 < (q : ℝ) ∧ (q : ℝ) < y / √2 := by
  have h := (div_lt_div_iff_of_pos_right (show 0 < √2 by positivity)).mpr hxy
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
  by_cases h0 : q = 0
  · rw [h0, Rat.cast_zero] at hq hq'
    obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hq'
    exact ⟨r, (show 0 < r by exact_mod_cast hr).ne', hq.trans hr, hr'⟩
  · exact ⟨q, h0, hq, hq'⟩

abbrev NonzeroRationalInRescaledInterval := note_1_9_8

theorem exercise_1_9_8 :
    Dense {x : ℝ | ∃ m n : ℕ,
      x = ((m : ℝ) + 1) * √2 / ((n : ℝ) + 1) ∨
      x = -((m : ℝ) + 1) * √2 / ((n : ℝ) + 1)} := by
  apply dense_of_exists_between
  intro x y hxy
  obtain ⟨q, hq, hx, hy⟩ := note_1_9_8 x y hxy
  have hpos : 0 < √2 := by positivity
  refine ⟨(q : ℝ) * √2, ?_, (div_lt_iff₀ hpos).mp hx, (lt_div_iff₀ hpos).mp hy⟩
  have hden : (↑(q.den - 1) : ℝ) + 1 = (q.den : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel q.den_pos
  obtain ⟨m, hm | hm⟩ := signedMagnitude q.num (Rat.num_ne_zero.mpr hq)
  · refine ⟨m, q.den - 1, Or.inl ?_⟩
    rw [hden, Rat.cast_def, hm, div_mul_eq_mul_div]
  · refine ⟨m, q.den - 1, Or.inr ?_⟩
    rw [hden, Rat.cast_def, hm, div_mul_eq_mul_div]

abbrev SignedRootTwoFractionsAreDense := exercise_1_9_8

theorem p050_l18 (x : ℝ) (hx : ∃ m n : ℕ,
    x = ((m : ℝ) + 1) * √2 / ((n : ℝ) + 1) ∨
    x = -((m : ℝ) + 1) * √2 / ((n : ℝ) + 1)) : Irrational x := by
  obtain ⟨m, n, hx⟩ := hx
  have h := (irrational_sqrt_two.natCast_mul (Nat.succ_ne_zero m)).div_natCast
    (Nat.succ_ne_zero n)
  rw [Nat.cast_succ, Nat.cast_succ] at h
  rcases hx with rfl | rfl
  · exact h
  · rw [neg_mul, neg_div]
    exact h.neg

abbrev SignedRootTwoFractionsAreIrrational := p050_l18

end Bruckner.ElementaryRealAnalysis.Chapter01
