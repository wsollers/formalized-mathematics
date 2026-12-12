import Abbott.UnderstandingAnalysis.Chapter01.Consequences

namespace Abbott.UnderstandingAnalysis.Chapter01

theorem exercise_1_4_1_a (a b : ℚ) :
    (a : ℝ) + b ∈ Set.range (fun q : ℚ => (q : ℝ)) ∧
    (a : ℝ) * b ∈ Set.range (fun q : ℚ => (q : ℝ)) := by
  exact ⟨⟨a + b, Rat.cast_add _ _⟩, ⟨a * b, Rat.cast_mul _ _⟩⟩
abbrev RationalArithmeticClosed := exercise_1_4_1_a

theorem exercise_1_4_1_b (a : ℚ) (t : ℝ) (ht : Irrational t) (ha : a ≠ 0) :
    Irrational ((a : ℝ) + t) ∧ Irrational ((a : ℝ) * t) := ⟨ht.ratCast_add a, ht.ratCast_mul ha⟩
abbrev RationalPlusAndTimesIrrational := exercise_1_4_1_b

theorem exercise_1_4_1_c :
    Irrational (Real.sqrt 2) ∧ Irrational (-Real.sqrt 2) ∧
    ¬ Irrational (Real.sqrt 2 + -Real.sqrt 2) ∧
    ¬ Irrational (Real.sqrt 2 * Real.sqrt 2) ∧
    Irrational (Real.sqrt 2 + Real.sqrt 2) ∧
    Irrational (Real.sqrt 2 * Real.sqrt 3) := by
  have h2 : Irrational (Real.sqrt 2) := by norm_num
  refine ⟨h2, h2.neg, ?_, ?_, ?_, ?_⟩
  · simp
  · rw [← sq, Real.sq_sqrt (by norm_num)]; norm_num
  · simpa [two_mul] using h2.ratCast_mul (by norm_num : (2 : ℚ) ≠ 0)
  · rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
abbrev IrrationalSumsAndProductsMayBeRationalOrIrrational := exercise_1_4_1_c

theorem exercise_1_4_2 (A : Set ℝ) (hne : A.Nonempty) (s : ℝ)
    (hu : ∀ n : ℕ+, s + 1 / (n : ℝ) ∈ upperBounds A)
    (hl : ∀ n : ℕ+, s - 1 / (n : ℝ) ∉ upperBounds A) : s = sSup A := by
  have hs : s ∈ upperBounds A := by
    intro a ha
    by_contra! hsa
    obtain ⟨n, hn⟩ := PositiveReciprocalSmall (a - s) (by linarith)
    have := hu n ha
    linarith
  have h : IsLUB A s := by
    refine ⟨hs, ?_⟩
    intro b hb
    by_contra! hbs
    obtain ⟨n, hn⟩ := PositiveReciprocalSmall (s - b) (by linarith)
    apply hl n
    intro a ha
    have := hb ha
    linarith
  exact (h.csSup_eq hne).symm
abbrev SupremumFromReciprocalBounds := exercise_1_4_2

theorem exercise_1_4_3 : (⋂ n : ℕ+, Set.Ioo (0 : ℝ) (1 / (n : ℝ))) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have hh := Set.mem_iInter.mp hx
  obtain ⟨n, hn⟩ := PositiveReciprocalSmall x (hh 1).1
  exact (not_lt_of_ge (hh n).2.le) hn
abbrev ShrinkingOpenIntervalsHaveEmptyIntersection := exercise_1_4_3

theorem exercise_1_4_4 (a b : ℝ) (hab : a < b) :
    IsLUB (Set.range (fun q : ℚ => (q : ℝ)) ∩ Set.Icc a b) b ∧
    sSup (Set.range (fun q : ℚ => (q : ℝ)) ∩ Set.Icc a b) = b := by
  have h : IsLUB (Set.range (fun q : ℚ => (q : ℝ)) ∩ Set.Icc a b) b := by
    constructor
    · intro x hx; exact hx.2.2
    · intro c hc
      by_contra! hcb
      obtain ⟨q, hq, hqb⟩ := exists_rat_btwn (max_lt hab hcb)
      have hqa := (le_max_left a c).trans_lt hq
      have hqc := (le_max_right a c).trans_lt hq
      have := hc (show (q : ℝ) ∈ Set.range (fun q : ℚ => (q : ℝ)) ∩ Set.Icc a b from
        ⟨⟨q, rfl⟩, hqa.le, hqb.le⟩)
      linarith
  obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
  exact ⟨h, h.csSup_eq ⟨q, ⟨q, rfl⟩, hqa.le, hqb.le⟩⟩
abbrev RationalClosedIntervalSupremum := exercise_1_4_4

theorem exercise_1_4_5 (a b : ℝ) (hab : a < b) :
    ∃ t : ℝ, Irrational t ∧ a < t ∧ t < b := by
  obtain ⟨q, haq, hqb⟩ := exists_rat_btwn (show a - Real.sqrt 2 < b - Real.sqrt 2 by linarith)
  have h2 : Irrational (Real.sqrt 2) := by norm_num
  exact ⟨q + Real.sqrt 2, h2.ratCast_add q, by linarith, by linarith⟩
abbrev IrrationalDensityBySquareRootTranslation := exercise_1_4_5

theorem definition_P037L025 (D : Set ℝ) :
    Dense D ↔ ∀ a b : ℝ, a < b → ∃ x ∈ D, a < x ∧ x < b := dense_iff_exists_between
abbrev DensityBetweenAnyTwoReals := definition_P037L025

theorem exercise_1_4_6_a :
    ¬ ∃ p : ℤ, ∃ q : ℕ+, (q : ℕ) ≤ 10 ∧
      (0 : ℝ) < (p : ℝ) / (q : ℝ) ∧ (p : ℝ) / (q : ℝ) < 1 / 10 := by
  rintro ⟨p, q, hq, hlo, hhi⟩
  have hq0 : (0 : ℝ) < q := by positivity
  have hp : (0 : ℝ) < p := by simpa using (lt_div_iff₀ hq0).mp hlo
  have hpZ : (1 : ℤ) ≤ p := by exact_mod_cast hp
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hpZ
  have hqR : (q : ℝ) ≤ 10 := by exact_mod_cast hq
  have hh := (div_lt_iff₀ hq0).mp hhi
  nlinarith
abbrev BoundedDenominatorRationalsNotDense := exercise_1_4_6_a

theorem exercise_1_4_6_b (a b : ℝ) (hab : a < b) :
    ∃ p : ℤ, ∃ k : ℕ, a < (p : ℝ) / 2 ^ k ∧ (p : ℝ) / 2 ^ k < b := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (b - a)) (by norm_num : (1 : ℝ) < 2)
  have hd : (0 : ℝ) < 2 ^ k := by positivity
  have hgap : 1 < (b - a) * 2 ^ k := (div_lt_iff₀ (by linarith : 0 < b - a)).mp hk |>.trans_eq (mul_comm _ _)
  obtain ⟨p, hp1, hp2⟩ := theorem_P035L054 (a * 2 ^ k)
  refine ⟨p, k, (lt_div_iff₀ hd).2 hp2, (div_lt_iff₀ hd).2 ?_⟩
  nlinarith
abbrev DyadicRationalsDense := exercise_1_4_6_b

theorem exercise_1_4_6_c :
    ¬ ∃ p : ℤ, ∃ q : ℕ+, (q : ℤ) ≤ 10 * |p| ∧
      (0 : ℝ) < (p : ℝ) / (q : ℝ) ∧ (p : ℝ) / (q : ℝ) < 1 / 10 := by
  rintro ⟨p, q, h, hlo, hhi⟩
  have hq0 : (0 : ℝ) < q := by positivity
  have hp : (0 : ℝ) < p := by simpa using (lt_div_iff₀ hq0).mp hlo
  have hpZ : 0 ≤ p := by exact_mod_cast hp.le
  rw [abs_of_nonneg hpZ] at h
  have hR : (q : ℝ) ≤ 10 * (p : ℝ) := by exact_mod_cast h
  have hh := (div_lt_iff₀ hq0).mp hhi
  linarith
abbrev RationalsAwayFromZeroNotDense := exercise_1_4_6_c

theorem exercise_1_4_7 : ¬ 2 < (sSup RealSquareCut) ^ 2 := by
  rw [theorem_P036L011.2, Real.sq_sqrt (by norm_num)]
  exact lt_irrefl _
abbrev SquareCutSupremumSquareNotAboveTwo := exercise_1_4_7

end Abbott.UnderstandingAnalysis.Chapter01
