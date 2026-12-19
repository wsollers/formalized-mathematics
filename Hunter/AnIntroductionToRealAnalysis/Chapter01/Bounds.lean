import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.ByContra

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter01

open Set
open scoped Pointwise

abbrev definition_1_1 (s : Set ℝ) := BddBelow s ∧ BddAbove s
abbrev TwoSidedBounds := definition_1_1

lemma bound_predicates (s : Set ℝ) (a b : ℝ) :
    (a ∈ lowerBounds s ↔ ∀ x ∈ s, a ≤ x) ∧ (b ∈ upperBounds s ↔ ∀ x ∈ s, x ≤ b) ∧
    (BddBelow s ↔ (lowerBounds s).Nonempty) ∧ (BddAbove s ↔ (upperBounds s).Nonempty) :=
  ⟨⟨fun h _ hx => h hx, fun h _ hx => h _ hx⟩,
    ⟨fun h _ hx => h hx, fun h _ hx => h _ hx⟩, Iff.rfl, Iff.rfl⟩

theorem p005_l16 (s : Set ℝ) :
    TwoSidedBounds s ↔ ∃ R : ℝ, ∀ x ∈ s, |x| ≤ R := by
  constructor
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    refine ⟨max (-a) b, fun x hx => abs_le.mpr ⟨?_, (hb hx).trans (le_max_right _ _)⟩⟩
    exact le_trans (by simpa using neg_le_neg (le_max_left (-a) b)) (ha hx)
  · rintro ⟨R, hR⟩
    exact ⟨⟨-R, fun _ hx => (abs_le.mp (hR _ hx)).1⟩,
      ⟨R, fun _ hx => (abs_le.mp (hR _ hx)).2⟩⟩

abbrev SymmetricBound := p005_l16

def counting (i : ℕ) : ℝ := (i : ℝ) + 1
abbrev positiveIntegers := range counting

lemma one_le_counting (i : ℕ) : 1 ≤ counting i := le_add_of_nonneg_left (Nat.cast_nonneg i)

theorem example_1_2 :
    (∀ m : ℝ, m ∈ lowerBounds positiveIntegers ↔ m ≤ 1) ∧
    ¬ BddAbove positiveIntegers ∧ ¬ TwoSidedBounds positiveIntegers := by
  have hu : ¬ BddAbove positiveIntegers := by
    rintro ⟨b, hb⟩
    obtain ⟨n, hn⟩ := exists_nat_gt b
    exact (hn.trans (lt_add_one (n : ℝ))).not_ge (hb (mem_range_self n))
  refine ⟨fun m => ⟨fun h => ?_, ?_⟩, hu, fun h => hu h.2⟩
  · simpa [counting] using h (mem_range_self 0)
  · rintro hm _ ⟨i, rfl⟩
    exact hm.trans (one_le_counting i)

abbrev CountingBounds := example_1_2

theorem definition_1_3 (s : Set ℝ) (a : ℝ) :
    (IsLUB s a ↔ a ∈ upperBounds s ∧ ∀ b ∈ upperBounds s, a ≤ b) ∧
    (IsGLB s a ↔ a ∈ lowerBounds s ∧ ∀ b ∈ lowerBounds s, b ≤ a) := by
  exact ⟨⟨fun h => ⟨h.1, fun _ hb => h.2 hb⟩, fun h => ⟨h.1, fun _ => h.2 _⟩⟩,
    ⟨fun h => ⟨h.1, fun _ hb => h.2 hb⟩, fun h => ⟨h.1, fun _ => h.2 _⟩⟩⟩

abbrev OptimalBounds := definition_1_3

theorem p006_l06 (s : Set ℝ) (a : ℝ) :
    (IsGreatest s a ↔ IsLUB s a ∧ a ∈ s) ∧
    (IsLeast s a ↔ IsGLB s a ∧ a ∈ s) :=
  ⟨⟨fun h => ⟨h.isLUB, h.1⟩, fun h => ⟨h.2, h.1.1⟩⟩,
    ⟨fun h => ⟨h.isGLB, h.1⟩, fun h => ⟨h.2, h.1.1⟩⟩⟩

abbrev AttainedBounds := p006_l06

theorem example_1_4_counterexample :
    (∅ : Set ℝ).Finite ∧ ¬ (∃ x, IsGreatest (∅ : Set ℝ) x) ∧
      ¬ (∃ x, IsLeast (∅ : Set ℝ) x) :=
  ⟨finite_empty, fun ⟨_, h⟩ => h.1, fun ⟨_, h⟩ => h.1⟩

abbrev FiniteEmptyExtremaFailure := example_1_4_counterexample

theorem example_1_4_corrected {s : Set ℝ} (h : s.Finite) :
    TwoSidedBounds s ∧ (s.Nonempty → IsGreatest s (sSup s) ∧ IsLeast s (sInf s)) :=
  ⟨⟨h.bddBelow, h.bddAbove⟩, fun hs =>
    ⟨h.isClosed.isGreatest_csSup hs h.bddAbove, h.isClosed.isLeast_csInf hs h.bddBelow⟩⟩

abbrev FiniteSetBounds := @example_1_4_corrected

def reciprocal (i : ℕ) : ℝ := 1 / counting i
abbrev reciprocalSet := range reciprocal

lemma reciprocal_pos (i : ℕ) : 0 < reciprocal i :=
  one_div_pos.mpr (zero_lt_one.trans_le (one_le_counting i))

lemma reciprocal_le_one (i : ℕ) : reciprocal i ≤ 1 := by
  have h := one_le_counting i
  exact (div_le_iff₀ (zero_lt_one.trans_le h)).mpr (by simpa using h)

theorem example_1_5 :
    IsGreatest reciprocalSet 1 ∧ IsGLB reciprocalSet 0 ∧ (0 : ℝ) ∉ reciprocalSet := by
  refine ⟨⟨⟨0, by simp [reciprocal, counting]⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact reciprocal_le_one i
  · rintro _ ⟨i, rfl⟩
    exact (reciprocal_pos i).le
  · intro b hb
    by_contra! h
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt h
    exact hi.not_ge (hb (mem_range_self i))
  · rintro ⟨i, hi⟩
    exact (reciprocal_pos i).ne' hi

abbrev ReciprocalExtremes := example_1_5

theorem example_1_6 :
    IsLUB (Ioo (0 : ℝ) 1) 1 ∧ IsGLB (Ioo (0 : ℝ) 1) 0 ∧
    (0 : ℝ) ∉ Ioo 0 1 ∧ (1 : ℝ) ∉ Ioo 0 1 ∧
    IsGreatest (Icc (0 : ℝ) 1) 1 ∧ IsLeast (Icc (0 : ℝ) 1) 0 ∧
    IsGreatest (Ioc (0 : ℝ) 1) 1 ∧ IsGLB (Ioc (0 : ℝ) 1) 0 ∧ (0 : ℝ) ∉ Ioc 0 1 :=
  ⟨isLUB_Ioo zero_lt_one, isGLB_Ioo zero_lt_one, by simp, by simp,
    isGreatest_Icc zero_le_one, isLeast_Icc zero_le_one, isGreatest_Ioc zero_lt_one,
    isGLB_Ioc zero_lt_one, by simp⟩

abbrev UnitIntervalExtremes := example_1_6

theorem theorem_1_7 {s : Set ℝ} (hn : s.Nonempty) (hu : BddAbove s) :
    IsLUB s (sSup s) := isLUB_csSup hn hu

abbrev RealSupremum := @theorem_1_7

theorem p006_l34 {s : Set ℝ} (hn : s.Nonempty) (hl : BddBelow s) :
    sInf s = -sSup (-s) ∧ IsGLB s (sInf s) :=
  ⟨by rw [Real.sSup_neg, neg_neg], isGLB_csInf hn hl⟩

abbrev ReflectedInfimum := @p006_l34

def sqrtCut : Set ℚ := {q | (q : ℝ) < Real.sqrt 2}

theorem example_1_8 :
    IsLUB (Iio (Real.sqrt 2)) (Real.sqrt 2) ∧ Irrational (Real.sqrt 2) ∧
    sqrtCut.Nonempty ∧ BddAbove sqrtCut ∧
    (∀ b ∈ upperBounds sqrtCut, ∃ c : ℚ, Real.sqrt 2 < c ∧ c < b) ∧
    ¬ ∃ b, IsLUB sqrtCut b := by
  have upper : ∀ {b : ℚ}, Real.sqrt 2 < b → b ∈ upperBounds sqrtCut :=
    fun {_} hb _ hx => (Rat.cast_le (K := ℝ)).mp (le_of_lt (lt_trans hx hb))
  have smaller : ∀ b ∈ upperBounds sqrtCut, ∃ c : ℚ, Real.sqrt 2 < c ∧ c < b := by
    intro b hb
    have h : Real.sqrt 2 ≤ b := by
      by_contra! h
      obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
      exact ((Rat.cast_lt.mp hq) : b < q).not_ge (hb (show q ∈ sqrtCut from hq'))
    obtain ⟨c, hc, hc'⟩ := exists_rat_btwn (h.lt_of_ne (irrational_sqrt_two.ne_rat b))
    exact ⟨c, hc, Rat.cast_lt.mp hc'⟩
  obtain ⟨q, _, hq⟩ := exists_rat_btwn (sub_lt_self (Real.sqrt 2) zero_lt_one)
  obtain ⟨b, hb, _⟩ := exists_rat_btwn (lt_add_one (Real.sqrt 2))
  refine ⟨isLUB_Iio, irrational_sqrt_two, ⟨q, hq⟩, ⟨b, upper hb⟩, smaller, ?_⟩
  rintro ⟨u, hu⟩
  obtain ⟨v, hv, hvu⟩ := smaller u hu.1
  exact hvu.not_ge (hu.2 (upper hv))

abbrev IrrationalCut := example_1_8

end Hunter.AnIntroductionToRealAnalysis.Chapter01
