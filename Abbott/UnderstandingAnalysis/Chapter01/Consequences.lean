import Abbott.UnderstandingAnalysis.Chapter01.Exercises13D
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Real.Hyperreal

namespace Abbott.UnderstandingAnalysis.Chapter01

theorem PositiveAntitoneOfSucc {α : Type*} [Preorder α] (f : ℕ+ → α)
    (h : ∀ n, f (n + 1) ≤ f n) : Antitone f := by
  have hg : Antitone (fun k : ℕ => f k.succPNat) := antitone_nat_of_succ_le (by
    intro k
    have he : (k + 1).succPNat = k.succPNat + 1 := by
      apply Subtype.ext; rfl
    simpa only [he] using h k.succPNat)
  intro i j hij
  have hh := hg (PNat.natPred_monotone hij)
  simpa using hh

theorem theorem_1_4_1 (a b : ℕ+ → ℝ) (hne : ∀ n, a n ≤ b n)
    (hnest : Antitone (fun n => Set.Icc (a n) (b n))) :
    (⋂ n, Set.Icc (a n) (b n)).Nonempty := by
  apply IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun n => Set.Icc (a n) (b n))
  · intro i j
    exact ⟨max i j, hnest (le_max_left _ _), hnest (le_max_right _ _)⟩
  · intro n; exact ⟨a n, le_rfl, hne n⟩
  · intro n; exact isCompact_Icc
  · intro n; exact isClosed_Icc
abbrev NestedIntervalProperty := theorem_1_4_1

theorem theorem_P033L032 (a b : ℕ+ → ℝ) (hne : ∀ n, a n ≤ b n)
    (hnest : ∀ n, Set.Icc (a (n + 1)) (b (n + 1)) ⊆ Set.Icc (a n) (b n)) :
    (⋂ n, Set.Icc (a n) (b n)).Nonempty :=
  theorem_1_4_1 a b hne (PositiveAntitoneOfSucc _ hnest)
abbrev NestedIntervalPropertyFromSuccessiveInclusions := theorem_P033L032

theorem theorem_P034L005 (a b : ℕ+ → ℝ) (hne : ∀ n, a n ≤ b n)
    (hnest : Antitone (fun n => Set.Icc (a n) (b n))) :
    ∀ n, b n ∈ upperBounds (Set.range a) := by
  intro n x hx
  obtain ⟨m, rfl⟩ := hx
  rcases le_total m n with h | h
  · have hh := hnest h (show a n ∈ Set.Icc (a n) (b n) from ⟨le_rfl, hne n⟩)
    exact hh.1.trans (hne n)
  · exact (hnest h (show a m ∈ Set.Icc (a m) (b m) from ⟨le_rfl, hne m⟩)).2
abbrev RightEndpointsBoundAllLeftEndpoints := theorem_P034L005

theorem theorem_P034L007 (a b : ℕ+ → ℝ) (hne : ∀ n, a n ≤ b n)
    (hnest : Antitone (fun n => Set.Icc (a n) (b n))) :
    sSup (Set.range a) ∈ ⋂ n, Set.Icc (a n) (b n) := by
  have hb := theorem_P034L005 a b hne hnest
  have hs := isLUB_csSup (Set.range_nonempty a) (show BddAbove (Set.range a) from ⟨b 1, hb 1⟩)
  exact Set.mem_iInter.mpr (fun n => ⟨hs.1 (Set.mem_range_self n), hs.2 (hb n)⟩)
abbrev SupremumOfLeftEndpointsInEveryInterval := theorem_P034L007

theorem theorem_1_4_2_i (x : ℝ) : ∃ n : ℕ+, x < (n : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt x
  refine ⟨⟨n + 1, by omega⟩, ?_⟩
  change x < ((n + 1 : ℕ) : ℝ)
  push_cast
  linarith
abbrev PositiveNaturalArchimedeanProperty := theorem_1_4_2_i

theorem theorem_1_4_2_ii (y : ℝ) (hy : 0 < y) : ∃ n : ℕ+, 1 / (n : ℝ) < y :=
  PositiveReciprocalSmall y hy
abbrev PositiveReciprocalArchimedeanProperty := theorem_1_4_2_ii

theorem theorem_P034L022 : ¬ BddAbove (Set.range (fun n : ℕ+ => (n : ℝ))) := by
  rintro ⟨b, hb⟩
  obtain ⟨n, hn⟩ := theorem_1_4_2_i b
  exact (not_lt_of_ge (hb (Set.mem_range_self n))) hn
abbrev PositiveNaturalsUnboundedInReals := theorem_P034L022

theorem theorem_P034L033 : ∃ x : Hyperreal, ∀ n : ℕ, (n : Hyperreal) < x := by
  refine ⟨Hyperreal.omega, ?_⟩
  intro n
  have hcast : ∀ k : ℕ, ((k : ℝ) : Hyperreal) = (k : Hyperreal) := by
    intro k; induction k with
    | zero => simp
    | succ k ih => simp [Nat.cast_add, Hyperreal.coe_add, ih]
  simpa only [hcast] using Hyperreal.coe_lt_omega (n : ℝ)
abbrev OrderedFieldWithInfiniteElement := theorem_P034L033

theorem theorem_1_4_3 (a b : ℝ) (hab : a < b) : ∃ q : ℚ, a < q ∧ (q : ℝ) < b :=
  exists_rat_btwn hab
abbrev RationalDensity := theorem_1_4_3

theorem theorem_P035L054 (x : ℝ) : ∃ m : ℤ, (m : ℝ) - 1 ≤ x ∧ x < m := by
  refine ⟨Int.floor x + 1, ?_, ?_⟩
  · push_cast; linarith [Int.floor_le x]
  · exact_mod_cast Int.lt_floor_add_one x
abbrev IntegerImmediatelyAboveReal := theorem_P035L054

theorem corollary_1_4_4 (a b : ℝ) (hab : a < b) :
    ∃ t : ℝ, Irrational t ∧ a < t ∧ t < b := exists_irrational_btwn hab
abbrev IrrationalDensity := corollary_1_4_4

theorem theorem_1_4_5 : ∃ α : ℝ, α ^ 2 = 2 := ⟨Real.sqrt 2, Real.sq_sqrt (by norm_num)⟩
abbrev SquareRootTwoExists := theorem_1_4_5

def definition_P036L010 : Set ℝ := {t | t ^ 2 < 2}
abbrev RealSquareCut := definition_P036L010

theorem theorem_P036L011 : IsLUB RealSquareCut (Real.sqrt 2) ∧ sSup RealSquareCut = Real.sqrt 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  have h : IsLUB RealSquareCut (Real.sqrt 2) := by
    constructor
    · intro t ht
      change t ^ 2 < 2 at ht
      nlinarith
    · intro b hb
      apply example_P030L015.2
      rintro x ⟨q, hq, rfl⟩
      apply hb
      change (q : ℝ) ^ 2 < 2
      exact_mod_cast hq
  exact ⟨h, h.csSup_eq ⟨0, by norm_num [RealSquareCut, definition_P036L010]⟩⟩
abbrev RealSquareCutSupremum := theorem_P036L011

theorem theorem_P036L058 : ¬ (sSup RealSquareCut) ^ 2 < 2 := by
  rw [theorem_P036L011.2, Real.sq_sqrt (by norm_num)]
  exact lt_irrefl _
abbrev SquareCutSupremumSquareNotBelowTwo := theorem_P036L058

theorem theorem_P036L019 (α : ℝ) (n : ℕ+) (hn : 1 < n) :
    (α + 1 / (n : ℝ)) ^ 2 = α ^ 2 + 2 * α / (n : ℝ) + 1 / (n : ℝ) ^ 2 ∧
    (α + 1 / (n : ℝ)) ^ 2 < α ^ 2 + (2 * α + 1) / (n : ℝ) := by
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < 1 / (n : ℝ) := by positivity
  have hlt : 1 / (n : ℝ) < 1 := (div_lt_one (by positivity)).2 hnR
  constructor
  · ring
  · have he : (2 * α + 1) / (n : ℝ) = 2 * α * (1 / (n : ℝ)) + 1 / (n : ℝ) := by ring
    rw [he]; nlinarith
abbrev SquareRootProofUpperPerturbation := theorem_P036L019

theorem theorem_P036L061 (α : ℝ) (n : ℕ+) :
    (α - 1 / (n : ℝ)) ^ 2 = α ^ 2 - 2 * α / (n : ℝ) + 1 / (n : ℝ) ^ 2 ∧
    α ^ 2 - 2 * α / (n : ℝ) < (α - 1 / (n : ℝ)) ^ 2 := by
  have hp : 0 < 1 / (n : ℝ) := by positivity
  constructor
  · ring
  · have he : 2 * α / (n : ℝ) = 2 * α * (1 / (n : ℝ)) := by ring
    rw [he]; nlinarith [sq_pos_of_pos hp]
abbrev SquareRootProofLowerPerturbation := theorem_P036L061

theorem theorem_P036L077 (x : ℝ) (hx : 0 ≤ x) : ∃ y : ℝ, 0 ≤ y ∧ y ^ 2 = x :=
  ⟨Real.sqrt x, Real.sqrt_nonneg x, Real.sq_sqrt hx⟩
abbrev NonnegativeRealSquareRootExists := theorem_P036L077

theorem theorem_P036L082 (x : ℝ) (hx : 0 ≤ x) (m : ℕ+) :
    ∃ y : ℝ, 0 ≤ y ∧ y ^ (m : ℕ) = x := by
  refine ⟨x ^ ((m : ℕ)⁻¹ : ℝ), Real.rpow_nonneg hx _, ?_⟩
  exact Real.rpow_inv_natCast_pow hx (by have := m.pos; omega)
abbrev NonnegativeRealPositiveDegreeRootExists := theorem_P036L082

end Abbott.UnderstandingAnalysis.Chapter01
