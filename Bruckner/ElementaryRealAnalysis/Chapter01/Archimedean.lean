import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! ## §1.7 — The Archimedean property

Index `n : ℕ` represents the positive integer `n + 1`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter01

/-- The ordered-field laws alone allow an upper bound: take the hyperreal ω. -/
theorem p038_l25 : BddAbove (Set.range fun n : ℕ => (n : Hyperreal) + 1) := by
  refine ⟨Hyperreal.omega, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h : Hyperreal.coeRingHom ((n : ℝ) + 1) < Hyperreal.omega :=
    Hyperreal.coe_lt_omega _
  rw [map_add, map_natCast, map_one] at h
  exact h.le

abbrev OrderedFieldWithBoundedNaturals := p038_l25

/-- A putative real supremum would still be an upper bound after subtracting one. -/
theorem theorem_1_11 : ¬ BddAbove (Set.range fun n : ℕ => (n : ℝ) + 1) := by
  intro h
  let S := Set.range fun n : ℕ => (n : ℝ) + 1
  have hS : S.Nonempty := ⟨_, 0, rfl⟩
  have hs : IsLUB S (sSup S) := isLUB_csSup hS h
  have hsmaller : sSup S - 1 ∈ upperBounds S := by
    rintro _ ⟨n, rfl⟩
    have hn : ((↑(n + 1) : ℝ) + 1) ≤ sSup S := hs.1 ⟨n + 1, rfl⟩
    rw [Nat.cast_add, Nat.cast_one] at hn
    exact le_sub_iff_add_le.mpr hn
  exact (not_le_of_gt (sub_lt_self _ one_pos)) (hs.2 hsmaller)

abbrev ArchimedeanProperty := theorem_1_11

theorem p038_l23 : ¬ ∃ x : ℝ, ∀ n : ℕ, (n : ℝ) + 1 ≤ x := by
  rintro ⟨x, hx⟩
  apply theorem_1_11
  refine ⟨x, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact hx n

abbrev NoRealBoundsAllPositiveIntegers := p038_l23

theorem p039_l14 (h : ¬ BddAbove (Set.range fun n : ℕ => (n : ℝ) + 1))
    (x : ℝ) : ∃ n : ℕ, x < (n : ℝ) + 1 := by
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := not_bddAbove_iff.mp h x
  exact ⟨n, hn⟩

abbrev LargerPositiveIntegerOfUnboundedness := p039_l14

theorem p039_l15 (h : ¬ BddAbove (Set.range fun n : ℕ => (n : ℝ) + 1))
    (x y : ℝ) (hx : 0 < x) (_hy : 0 < y) : ∃ n : ℕ, y < ((n : ℝ) + 1) * x := by
  obtain ⟨n, hn⟩ := p039_l14 h (y / x)
  exact ⟨n, (div_lt_iff₀ hx).mp hn⟩

abbrev LargerMultipleOfUnboundedness := p039_l15

theorem p039_l18 (h : ¬ BddAbove (Set.range fun n : ℕ => (n : ℝ) + 1))
    (x : ℝ) (hx : 0 < x) : ∃ n : ℕ, 1 / ((n : ℝ) + 1) < x := by
  obtain ⟨n, hn⟩ := p039_l15 h x 1 hx one_pos
  exact ⟨n, (div_lt_iff₀' n.cast_add_one_pos).mpr hn⟩

abbrev SmallerReciprocalOfUnboundedness := p039_l18

theorem exercise_1_7_1_a (x : ℝ) : ∃ n : ℕ, x < (n : ℝ) + 1 := by
  exact p039_l14 theorem_1_11 x

abbrev ExistsLargerPositiveInteger := exercise_1_7_1_a

theorem exercise_1_7_1_b (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    ∃ n : ℕ, y < ((n : ℝ) + 1) * x := by
  exact p039_l15 theorem_1_11 x y hx hy

abbrev ExistsLargerPositiveMultiple := exercise_1_7_1_b

theorem exercise_1_7_1_c (x : ℝ) (hx : 0 < x) : ∃ n : ℕ, 1 / ((n : ℝ) + 1) < x := by
  exact p039_l18 theorem_1_11 x hx

abbrev ExistsSmallerUnitFraction := exercise_1_7_1_c

/-- Inverting the proposed bound gives the contradiction without appealing to 1.11. -/
theorem exercise_1_7_2 (h : ∀ x : ℝ, 0 < x → ∃ n : ℕ, 1 / ((n : ℝ) + 1) < x) :
    ¬ BddAbove (Set.range fun n : ℕ => (n : ℝ) + 1) := by
  rintro ⟨b, hb⟩
  have h1 : (↑(0 : ℕ) : ℝ) + 1 ≤ b := hb ⟨0, rfl⟩
  have hpos : 0 < b := lt_of_lt_of_le (by norm_num) h1
  obtain ⟨n, hn⟩ := h (1 / b) (one_div_pos.mpr hpos)
  exact ((one_div_lt_one_div n.cast_add_one_pos hpos).mp hn).not_ge (hb ⟨n, rfl⟩)

abbrev UnboundedOfSmallUnitFractions := exercise_1_7_2

/-- Each of the three consequences separately implies unboundedness. -/
theorem p039_l20 :
    ((∀ x : ℝ, ∃ n : ℕ, x < (n : ℝ) + 1) →
      ¬ BddAbove (Set.range fun n : ℕ => (n : ℝ) + 1)) ∧
    ((∀ x y : ℝ, 0 < x → 0 < y → ∃ n : ℕ, y < ((n : ℝ) + 1) * x) →
      ¬ BddAbove (Set.range fun n : ℕ => (n : ℝ) + 1)) ∧
    ((∀ x : ℝ, 0 < x → ∃ n : ℕ, 1 / ((n : ℝ) + 1) < x) →
      ¬ BddAbove (Set.range fun n : ℕ => (n : ℝ) + 1)) := by
  refine ⟨?_, ?_, exercise_1_7_2⟩
  · rintro h ⟨b, hb⟩
    obtain ⟨n, hn⟩ := h b
    exact hn.not_ge (hb ⟨n, rfl⟩)
  · intro h
    apply exercise_1_7_2
    intro x hx
    obtain ⟨n, hn⟩ := h x 1 hx one_pos
    exact ⟨n, (div_lt_iff₀' n.cast_add_one_pos).mpr hn⟩

abbrev ThreeConverseArchimedeanImplications := p039_l20

/-- Note 5: halving a unit fraction produces another one, forcing the infimum to zero. -/
theorem note_1_7_3 : IsGLB (Set.range fun n : ℕ => 1 / ((n : ℝ) + 1)) 0 := by
  let S := Set.range fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hne : S.Nonempty := ⟨_, 0, rfl⟩
  have h0 : 0 ∈ lowerBounds S := by
    rintro _ ⟨n, rfl⟩
    exact (one_div_pos.mpr n.cast_add_one_pos).le
  have h : IsGLB S (sInf S) := isGLB_csInf hne ⟨0, h0⟩
  have heq : sInf S = 0 := by
    refine le_antisymm ?_ (h.2 h0)
    by_contra! hp
    obtain ⟨_, ⟨n, rfl⟩, _, hn⟩ := h.exists_between (lt_add_of_pos_right (sInf S) hp)
    have hm : 1 / ((n : ℝ) + 1) / 2 ∈ S := by
      refine ⟨n + n + 1, ?_⟩
      simp only [Nat.cast_add, Nat.cast_one, div_div]
      congr 1
      ring
    linarith [h.1 hm]
  exact heq ▸ h

abbrev UnitFractionsHaveInfimumZero := note_1_7_3

theorem exercise_1_7_3 (x : ℝ) (hx : 0 < x) : ∃ n : ℕ, 1 / ((n : ℝ) + 1) < x := by
  obtain ⟨_, ⟨n, rfl⟩, _, hn⟩ := note_1_7_3.exists_between hx
  exact ⟨n, hn⟩

abbrev UnitFractionViaCompletenessAlone := exercise_1_7_3

theorem exercise_1_7_4 (x : ℝ) : ∃! m : ℤ, (m : ℝ) ≤ x ∧ x < (m : ℝ) + 1 := by
  refine ⟨⌊x⌋, Int.floor_eq_iff.mp rfl, ?_⟩
  intro m hm
  exact (Int.floor_eq_iff.mpr hm).symm

abbrev UniqueIntegerPart := exercise_1_7_4

theorem exercise_1_7_5 :
    ¬ ∃ x : ℝ, 0 < x ∧ ∀ q : ℚ, 0 < q → x < (q : ℝ) := by
  rintro ⟨x, hx, h⟩
  obtain ⟨n, hn⟩ := exercise_1_7_1_c x hx
  have hq := h (1 / ((n : ℚ) + 1)) (by positivity)
  push_cast at hq
  exact hn.not_ge hq.le

abbrev NoPositiveRealInfinitesimal := exercise_1_7_5

/-- Mathlib's Archimedean instance for ℚ uses rational arithmetic, not real completeness. -/
theorem exercise_1_7_6_a (x : ℚ) (hx : 0 < x) : ∃ n : ℕ, 1 / ((n : ℚ) + 1) < x := by
  exact exists_nat_one_div_lt hx

abbrev SmallUnitFractionOverRationals := exercise_1_7_6_a

/-- Take the positive root as given; no construction by completeness is needed. -/
theorem exercise_1_7_6_b (x : ℝ) (y : ℚ) (hx : 0 < x) (hsq : x ^ 2 = (y : ℝ)) :
    ∃ n : ℕ, 1 / ((n : ℝ) + 1) < x := by
  have hy : 0 < (y : ℝ) := hsq ▸ pow_pos hx 2
  obtain ⟨n, hn⟩ := exercise_1_7_6_a y (by exact_mod_cast hy)
  have hlt : 1 / ((n : ℝ) + 1) < (y : ℝ) := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr hn
  have hpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hle : 1 / ((n : ℝ) + 1) ≤ 1 :=
    div_le_self zero_le_one (le_add_of_nonneg_left (Nat.cast_nonneg n))
  refine ⟨n, ?_⟩
  by_contra! h
  nlinarith only [hsq, hlt, mul_le_mul h h hx.le hpos.le,
    mul_le_mul_of_nonneg_left hle hpos.le]

abbrev SmallUnitFractionForRationalSquare := exercise_1_7_6_b

/-- Note 6: perturb a candidate supremum by a sufficiently small unit fraction. -/
theorem note_1_7_7 (a : ℝ) (ha : IsLUB {x : ℝ | x ^ 2 < 2} a) : a ^ 2 = 2 := by
  have ha2 : a ≤ 2 := by
    apply ha.2
    intro x hx
    change x ^ 2 < 2 at hx
    nlinarith [sq_nonneg (x - 1)]
  rcases lt_trichotomy (a ^ 2) 2 with h | h | h
  · obtain ⟨n, hn⟩ := exercise_1_7_1_c (min 1 ((2 - a ^ 2) / 5))
      (lt_min one_pos (div_pos (sub_pos.mpr h) (by norm_num)))
    let d : ℝ := 1 / ((n : ℝ) + 1)
    have hd : 0 < d := by unfold d; positivity
    have hd1 : d < 1 := (lt_min_iff.mp hn).1
    have hd2 : d < (2 - a ^ 2) / 5 := (lt_min_iff.mp hn).2
    have hmem : (a + d) ^ 2 < 2 := by
      nlinarith only [hd2, mul_le_mul_of_nonneg_right ha2 hd.le,
        mul_le_mul_of_nonneg_right hd1.le hd.le]
    exact ((lt_add_of_pos_right a hd).not_ge (ha.1 hmem)).elim
  · exact h
  · obtain ⟨n, hn⟩ := exercise_1_7_1_c ((a ^ 2 - 2) / 4)
      (div_pos (sub_pos.mpr h) (by norm_num))
    obtain ⟨x, hx, hax, hxa⟩ := ha.exists_between
      (sub_lt_self a (one_div_pos.mpr (show (0 : ℝ) < n + 1 from n.cast_add_one_pos)))
    change x ^ 2 < 2 at hx
    nlinarith only [hx, hax, hn, sq_nonneg (a - x),
      mul_le_mul_of_nonneg_right ha2 (sub_nonneg.mpr hxa)]

abbrev SquareOfEveryRootCutSupremum := note_1_7_7

theorem exercise_1_7_7 :
    IsLUB {x : ℝ | x ^ 2 < 2} (sSup {x : ℝ | x ^ 2 < 2}) ∧
      (sSup {x : ℝ | x ^ 2 < 2}) ^ 2 = 2 := by
  have hne : {x : ℝ | x ^ 2 < 2}.Nonempty := ⟨0, show (0 : ℝ) ^ 2 < 2 by norm_num⟩
  have hb : BddAbove {x : ℝ | x ^ 2 < 2} := by
    refine ⟨2, ?_⟩
    intro x hx
    change x ^ 2 < 2 at hx
    nlinarith [sq_nonneg (x - 1)]
  have ha := isLUB_csSup hne hb
  exact ⟨ha, note_1_7_7 _ ha⟩

abbrev SupremumConstructsSquareRootTwo := exercise_1_7_7

end Bruckner.ElementaryRealAnalysis.Chapter01
