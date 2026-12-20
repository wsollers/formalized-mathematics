import Lebl.BasicAnalysis1.Chapter01.Bounds
import Mathlib.Algebra.Order.Ring.Pow

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter01
open Set

variable {x y t : ℝ} {A B : Set ℝ}

theorem exercise_1_2_1 (h : 0 < t) : ∃ n : ℕ, 0 < n ∧ 1 / (n : ℝ) ^ 2 < t := by
  obtain ⟨n, hn, ht⟩ := theorem_1_2_4_i h 1
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨n, hn, ?_⟩
  exact (one_div_le_one_div_of_le (by positivity) (show (n : ℝ) ≤ n ^ 2 by nlinarith)).trans_lt
    ((div_lt_iff₀ (by positivity : (0 : ℝ) < n)).mpr (by linarith))
abbrev SmallReciprocalSquare := @exercise_1_2_1

theorem exercise_1_2_2 (h : 0 ≤ t) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) - 1 ≤ t ∧ t < n :=
  ⟨⌊t⌋₊ + 1, Nat.succ_pos _, by simpa using Nat.floor_le h, by simpa using Nat.lt_floor_add_one t⟩
abbrev PositiveIntegerBracket := @exercise_1_2_2

theorem exercise_1_2_3 (hn : A.Nonempty) (x : ℝ) :
    (BddBelow A → sInf (TranslateSet x A) = x + sInf A) ∧
    (0 < x → BddAbove A → sSup (ScaleSet x A) = x * sSup A) ∧
    (0 < x → BddBelow A → sInf (ScaleSet x A) = x * sInf A) ∧
    (x < 0 → BddBelow A → sSup (ScaleSet x A) = x * sInf A) ∧
    (x < 0 → BddAbove A → sInf (ScaleSet x A) = x * sSup A) :=
  ⟨fun h => (proposition_1_2_6_ii hn h x).csInf_eq (hn.image _),
    fun hx h => (proposition_1_2_6_iii hn h hx.le).csSup_eq (hn.image _),
    fun hx h => (proposition_1_2_6_iv hn h hx.le).csInf_eq (hn.image _),
    fun hx h => (proposition_1_2_6_v hn h hx).csSup_eq (hn.image _),
    fun hx h => (proposition_1_2_6_vi hn h hx).csInf_eq (hn.image _)⟩
abbrev RemainingAffineBounds := @exercise_1_2_3

theorem exercise_1_2_4 (h : x ^ 2 + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
abbrev SumOfSquaresZero := @exercise_1_2_4

theorem exercise_1_2_5 : Irrational (Real.sqrt 3) := by
  simpa using Nat.prime_three.irrational_sqrt
abbrev IrrationalSquareRootThree := exercise_1_2_5

theorem exercise_1_2_6 (n : ℕ) :
    (∃ k : ℤ, Real.sqrt n = k) ∨ Irrational (Real.sqrt n) := by
  by_cases h : IsSquare n
  · obtain ⟨k, rfl⟩ := h
    exact .inl ⟨k, by rw [Nat.cast_mul, Real.sqrt_mul_self (by positivity)]; simp⟩
  · exact .inr (irrational_sqrt_natCast_iff.mpr h)
abbrev IntegralOrIrrationalSquareRoot := exercise_1_2_6

theorem exercise_1_2_7 (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (x * y) ≤ (x + y) / 2 ∧ (Real.sqrt (x * y) = (x + y) / 2 ↔ x = y) := by
  have hs := Real.sq_sqrt (mul_pos hx hy).le
  have hp := Real.sqrt_nonneg (x * y)
  refine ⟨by nlinarith [sq_nonneg (x - y)], ?_⟩
  constructor
  · intro h
    rw [h] at hs
    nlinarith [sq_nonneg (x - y)]
  · rintro rfl
    rw [Real.sqrt_mul_self hx.le]; ring
abbrev ArithmeticGeometricMeans := @exercise_1_2_7

theorem exercise_1_2_8 (h : x < y) : ∃ s : ℝ, Irrational s ∧ x < s ∧ s < y := by
  have hp : 0 < Real.sqrt 2 := by positivity
  have hi := p031_l05 (div_lt_div_of_pos_right h hp)
  obtain ⟨q, hq, hn⟩ := hi.exists_notMem_finite (finite_singleton (0 : ℚ))
  exact ⟨q * Real.sqrt 2, irrational_sqrt_two.ratCast_mul (by simpa using hn),
    (div_lt_iff₀ hp).mp hq.1, (lt_div_iff₀ hp).mp hq.2⟩
abbrev IrrationalBetweenByScaling := @exercise_1_2_8

theorem exercise_1_2_9 (ha : A.Nonempty) (hb : B.Nonempty) (hA : p024_l10 A) (hB : p024_l10 B) :
    let C := image2 (· + ·) A B
    p024_l10 C ∧ IsLUB C (sSup A + sSup B) ∧ IsGLB C (sInf A + sInf B) := by
  intro C
  have hu : IsLUB C (sSup A + sSup B) := by
    constructor
    · rintro _ ⟨a, ha', b, hb', rfl⟩
      exact add_le_add (le_csSup hA.1 ha') (le_csSup hB.1 hb')
    · intro u hu
      apply (proposition_1_2_6_i hb hB.1 (sSup A)).2
      rintro _ ⟨b, hb', rfl⟩
      dsimp only
      rw [add_comm]
      apply (proposition_1_2_6_i ha hA.1 b).2
      rintro _ ⟨a, ha', rfl⟩
      exact hu ⟨a, ha', b, hb', add_comm _ _⟩
  have hl : IsGLB C (sInf A + sInf B) := by
    constructor
    · rintro _ ⟨a, ha', b, hb', rfl⟩
      exact add_le_add (csInf_le hA.2 ha') (csInf_le hB.2 hb')
    · intro u hu
      apply (proposition_1_2_6_ii hb hB.2 (sInf A)).2
      rintro _ ⟨b, hb', rfl⟩
      dsimp only
      rw [add_comm]
      apply (proposition_1_2_6_ii ha hA.2 b).2
      rintro _ ⟨a, ha', rfl⟩
      exact hu ⟨a, ha', b, hb', add_comm _ _⟩
  exact ⟨⟨⟨_, hu.1⟩, ⟨_, hl.1⟩⟩, hu, hl⟩
abbrev SumSetBounds := @exercise_1_2_9

theorem exercise_1_2_10 (ha : A.Nonempty) (hb : B.Nonempty) (hA : p024_l10 A) (hB : p024_l10 B)
    (pa : ∀ a ∈ A, 0 ≤ a) (pb : ∀ b ∈ B, 0 ≤ b) :
    let C := image2 (· * ·) A B
    p024_l10 C ∧ IsLUB C (sSup A * sSup B) ∧ IsGLB C (sInf A * sInf B) := by
  intro C
  have sa : 0 ≤ sSup A := (pa _ ha.choose_spec).trans (le_csSup hA.1 ha.choose_spec)
  have ia : 0 ≤ sInf A := le_csInf ha pa
  have hu : IsLUB C (sSup A * sSup B) := by
    constructor
    · rintro _ ⟨a, ha', b, hb', rfl⟩
      exact mul_le_mul (le_csSup hA.1 ha') (le_csSup hB.1 hb') (pb b hb') sa
    · intro u hu
      apply (proposition_1_2_6_iii hb hB.1 sa).2
      rintro _ ⟨b, hb', rfl⟩
      dsimp only
      rw [mul_comm]
      apply (proposition_1_2_6_iii ha hA.1 (pb b hb')).2
      rintro _ ⟨a, ha', rfl⟩
      exact hu ⟨a, ha', b, hb', mul_comm _ _⟩
  have hl : IsGLB C (sInf A * sInf B) := by
    constructor
    · rintro _ ⟨a, ha', b, hb', rfl⟩
      exact mul_le_mul (csInf_le hA.2 ha') (csInf_le hB.2 hb') (le_csInf hb pb) (pa a ha')
    · intro u hu
      apply (proposition_1_2_6_iv hb hB.2 ia).2
      rintro _ ⟨b, hb', rfl⟩
      dsimp only
      rw [mul_comm]
      apply (proposition_1_2_6_iv ha hA.2 (pb b hb')).2
      rintro _ ⟨a, ha', rfl⟩
      exact hu ⟨a, ha', b, hb', mul_comm _ _⟩
  exact ⟨⟨⟨_, hu.1⟩, ⟨_, hl.1⟩⟩, hu, hl⟩
abbrev ProductSetBounds := @exercise_1_2_10

theorem exercise_1_2_11 (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    ∃! r : ℝ, 0 < r ∧ x = r ^ n := by
  obtain ⟨r, ⟨hr, he⟩, hu⟩ := p030_l59 hx hn
  exact ⟨r, ⟨hr, he.symm⟩, fun s h => hu s ⟨h.1, h.2.symm⟩⟩
abbrev PositiveRootExistenceUniqueness := @exercise_1_2_11

theorem exercise_1_2_12 (hn : A.Nonempty) (hb : BddAbove A) (h : 0 < t) :
    ∃ x ∈ A, sSup A - t < x ∧ x ≤ sSup A := proposition_1_2_8 hn hb h
abbrev SupremumWitness := @exercise_1_2_12

theorem exercise_1_2_13 (h : 0 < 1 + x) (n : ℕ) : 1 + n * x ≤ (1 + x) ^ n :=
  one_add_mul_le_pow (by linarith) n
abbrev BernoulliInequality := @exercise_1_2_13

theorem exercise_1_2_14 :
    sSup ((Rat.cast : ℚ → ℝ) '' {q : ℚ | q ^ 2 < 2}) = sSup {x : ℝ | x ^ 2 < 2} := by
  have h := example_1_1_4
  exact (h.2.2.1.csSup_eq (h.1.image _)).trans
    (example_1_2_3.2.1.csSup_eq ⟨0, by norm_num⟩).symm
abbrev SameSquareCutSuprema := exercise_1_2_14

def lowerCut (y : ℝ) : Set ℚ := {q | (q : ℝ) < y}
def cutReal (D : Set ℚ) := sSup ((Rat.cast : ℚ → ℝ) '' D)

theorem exercise_1_2_15_a (y : ℝ) :
    IsLUB ((Rat.cast : ℚ → ℝ) '' lowerCut y) y := by
  constructor
  · rintro _ ⟨q, hq, rfl⟩
    exact le_of_lt hq
  · intro b hb
    by_contra! h
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn h
    exact hq.not_ge (hb ⟨q, hq', rfl⟩)
abbrev RationalLowerSectionSupremum := exercise_1_2_15_a

def p035_l24 (D : Set ℚ) : Prop :=
  D.Nonempty ∧ BddAbove D ∧ (∀ q ∈ D, ∀ t : ℚ, t < q → t ∈ D) ∧
    cutReal D ∉ (Rat.cast : ℚ → ℝ) '' D
abbrev DedekindCut := p035_l24

theorem exercise_1_2_15_b {D : Set ℚ} (hd : DedekindCut D) : D = lowerCut (cutReal D) := by
  obtain ⟨hn, ⟨b, hb⟩, down, out⟩ := hd
  have hu : BddAbove ((Rat.cast : ℚ → ℝ) '' D) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact_mod_cast hb hq
  have hs : IsLUB ((Rat.cast : ℚ → ℝ) '' D) (cutReal D) := isLUB_csSup (hn.image _) hu
  ext t
  constructor
  · intro ht
    exact lt_of_le_of_ne (hs.1 ⟨t, ht, rfl⟩) (fun e => out ⟨t, ht, e⟩)
  · intro ht
    obtain ⟨_, ⟨q, hq, rfl⟩, he⟩ := (lt_isLUB_iff hs).mp ht
    exact down q hq t (by exact_mod_cast he)
abbrev ReconstructCut := @exercise_1_2_15_b

private theorem lowerCut_nonempty (y : ℝ) : (lowerCut y).Nonempty := exists_rat_lt y

private theorem lowerCut_val (y : ℝ) : cutReal (lowerCut y) = y :=
  (exercise_1_2_15_a y).csSup_eq ((lowerCut_nonempty y).image _)

def exercise_1_2_15_c : ℝ ≃ {D : Set ℚ // DedekindCut D} where
  toFun y := ⟨lowerCut y, by
    obtain ⟨r, hr⟩ := exists_rat_gt y
    refine ⟨lowerCut_nonempty y, ⟨r, ?_⟩, ?_, ?_⟩
    · intro q hq
      have h : (q : ℝ) < r := lt_trans hq hr
      exact_mod_cast h.le
    · intro q hq t ht
      exact lt_trans (show (t : ℝ) < q by exact_mod_cast ht) hq
    · rw [lowerCut_val]
      rintro ⟨q, hq, he⟩
      exact (show (q : ℝ) < y from hq).ne he⟩
  invFun D := cutReal D.val
  left_inv := lowerCut_val
  right_inv D := Subtype.ext (exercise_1_2_15_b D.property).symm
abbrev RealCutEquivalence := exercise_1_2_15_c

theorem exercise_1_2_16 :
    (∀ D : Set ℤ, D.Nonempty → BddBelow D → ∃ m, IsLeast D m) ∧
    ∀ x y : ℝ, x < y → ∃ (n : ℕ) (m : ℤ), 0 < n ∧
      IsLeast {k : ℤ | x < (k : ℝ) / n} m ∧ x < (m : ℝ) / n ∧ (m : ℝ) / n < y := by
  constructor
  · rintro D hn ⟨b, hb⟩
    obtain ⟨m, hm, h⟩ := Int.exists_least_of_bdd (P := (· ∈ D)) ⟨b, fun _ hz => hb hz⟩ hn
    exact ⟨m, hm, fun _ hz => h _ hz⟩
  · intro a b h
    obtain ⟨n, m, hn, _, hm, _, h'⟩ := p031_l34 h
    exact ⟨n, m, hn, hm, hm.1, h'⟩
abbrev LeastIntegerAndSignFreeGrid := exercise_1_2_16

end Lebl.BasicAnalysis1.Chapter01
