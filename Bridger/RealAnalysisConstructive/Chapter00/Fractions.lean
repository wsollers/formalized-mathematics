import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! §0.2. Signed, not necessarily reduced, presentations of rationals. -/

namespace Bridger.RealAnalysisConstructive.Chapter00

theorem p020_l30 :
    (2 : ℚ) * 12 + 10 + 3 / 10 = 343 / 10 ∧
    ((2 : ℚ) * 12 + 10 + 3 / 10) / (3 * 12) = 343 / 360 := by norm_num

abbrev SubdividingYards := p020_l30

def p020_l37 (K : Type) [Field K] [LinearOrder K] (x y : K) : Prop :=
  ∃ (u : K) (a b : ℕ), 0 < u ∧ 0 < a ∧ 0 < b ∧ x = a * u ∧ y = b * u

abbrev CommensurableMagnitudes := p020_l37

theorem p020_l38 (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y : K) (h : p020_l37 K x y) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ x / y = (a : K) / b := by
  obtain ⟨u, a, b, hu, ha, hb, rfl, rfl⟩ := h
  exact ⟨a, b, ha, hb, mul_div_mul_right _ _ hu.ne'⟩

abbrev CommonUnitRatio := p020_l38

theorem p020_l43 (a b d : ℕ) (hb : 0 < b) (hd : 0 < d) :
    (b : ℚ) * d ≠ 0 ∧ ((a : ℚ) * d) / ((b : ℚ) * d) = (a : ℚ) / b := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  exact ⟨mul_ne_zero (by exact_mod_cast hb.ne') hd', mul_div_mul_right _ _ hd'⟩

abbrev ScalingWholeRatios := p020_l43

structure Fraction where
  num : ℤ
  den : ℤ
  nz : den ≠ 0

def Fraction.val (r : Fraction) : ℚ := (r.num : ℚ) / r.den

theorem Fraction.den_ne (r : Fraction) : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.nz

def Fraction.present (q : ℚ) : Fraction :=
  ⟨q.num, q.den, by exact_mod_cast q.den_ne_zero⟩

theorem definition_0_2_1 (q : ℚ) : (Fraction.present q).val = q := by
  change (q.num : ℚ) / ((q.den : ℤ) : ℚ) = q
  rw [Rat.intCast_div_eq_divInt, Rat.num_divInt_den]

abbrev RationalPresentation := definition_0_2_1

def Fraction.same (r s : Fraction) : Prop := r.num * s.den = s.num * r.den

theorem definition_0_2_1_1 (r s : Fraction) : r.val = s.val ↔ r.same s := by
  unfold Fraction.val Fraction.same
  rw [div_eq_div_iff r.den_ne s.den_ne]
  norm_cast

abbrev FractionEquality := definition_0_2_1_1

def Fraction.less (r s : Fraction) : Prop :=
  (0 < r.den * s.den ∧ r.num * s.den < s.num * r.den) ∨
  (r.den * s.den < 0 ∧ s.num * r.den < r.num * s.den)

theorem Fraction.scale (r s : Fraction) :
    r.val * ((r.den : ℚ) * s.den) = (r.num : ℚ) * s.den ∧
    s.val * ((r.den : ℚ) * s.den) = (s.num : ℚ) * r.den := by
  unfold Fraction.val
  constructor
  · rw [← mul_assoc, div_mul_cancel₀ _ r.den_ne]
  · rw [mul_comm (r.den : ℚ), ← mul_assoc, div_mul_cancel₀ _ s.den_ne]

theorem definition_0_2_1_2 (r s : Fraction) : r.val < s.val ↔ r.less s := by
  obtain ⟨hr, hs⟩ := r.scale s
  rcases lt_or_gt_of_ne (mul_ne_zero r.nz s.nz) with h | h
  · have hp : 0 < -((r.den : ℚ) * s.den) := neg_pos.mpr (by exact_mod_cast h)
    rw [← mul_lt_mul_iff_left₀ hp, mul_neg, mul_neg, hr, hs, neg_lt_neg_iff]
    simp only [Fraction.less, h, not_lt_of_ge h.le, false_and, true_and, false_or]
    norm_cast
  · have hp : 0 < (r.den : ℚ) * s.den := by exact_mod_cast h
    rw [← mul_lt_mul_iff_left₀ hp, hr, hs]
    simp only [Fraction.less, h, not_lt_of_ge h.le, false_and, true_and, or_false]
    norm_cast

abbrev FractionStrictOrder := definition_0_2_1_2

theorem p021_l12 : (1 : ℚ) / 2 ≠ 2 / 1 := by norm_num

abbrev SwappedFraction := p021_l12

theorem p021_l19 (r r' s s' : Fraction) (hr : r.same r') (hs : s.same s') :
    r.val + s.val = r'.val + s'.val ∧ r.val - s.val = r'.val - s'.val ∧
    r.val * s.val = r'.val * s'.val ∧
    (s.val ≠ 0 → r.val / s.val = r'.val / s'.val) := by
  rw [(definition_0_2_1_1 _ _).mpr hr, (definition_0_2_1_1 _ _).mpr hs]
  simp

abbrev FractionOperationsRespectEquality := p021_l19

theorem p021_l22 :
    (2 : ℚ) / 4 = 1 / 2 ∧ (2 : ℚ) / 4 + 3 / 7 = 1 / 2 + 3 / 7 := by norm_num

abbrev EquivalentHalves := p021_l22

def Fraction.add (r s : Fraction) : Fraction :=
  ⟨r.num * s.den + r.den * s.num, r.den * s.den, mul_ne_zero r.nz s.nz⟩

theorem p021_l25 (r s : Fraction) : (r.add s).val = r.val + s.val := by
  unfold Fraction.val Fraction.add
  simp only [Int.cast_add, Int.cast_mul]
  exact (div_add_div _ _ r.den_ne s.den_ne).symm

abbrev FractionAddition := p021_l25

theorem p021_l27 (r r' s s' : Fraction) (hr : r.same r') (hs : s.same s') :
    (r.add s).same (r'.add s') := by
  unfold Fraction.same at hr hs
  simp only [Fraction.same, Fraction.add]
  calc
    _ = (r.num * r'.den) * (s.den * s'.den) +
          (s.num * s'.den) * (r.den * r'.den) := by ring
    _ = _ := by rw [hr, hs]; ring

abbrev AddingEquivalentFractions := p021_l27

abbrev notation_0_2_2 := ℚ

abbrev Rationals := notation_0_2_2

theorem p021_l34 :
    (∀ z : ℤ, (Fraction.mk z 1 one_ne_zero).val = z) ∧
    Function.Injective (fun z : ℤ => (z : ℚ)) := by
  refine ⟨fun z => by simp [Fraction.val], ?_⟩
  intro a b h
  exact_mod_cast h

abbrev IntegerEmbedding := p021_l34

theorem p021_l37 (n : ℤ) : n < n + 1 ∧ ¬ ∃ m : ℤ, n < m ∧ m < n + 1 := by omega

abbrev ImmediateIntegerSuccessor := p021_l37

theorem p021_l40_counterexample :
    ¬ ((0 : ℚ) < (0 + 0) / 2 ∧ ((0 : ℚ) + 0) / 2 < 0) ∧ (Set.Ioo (0 : ℚ) 0) = ∅ := by
  simp

abbrev CoincidentRationalEndpoints := p021_l40_counterexample

theorem p021_l40_corrected (r s : Fraction) (h : r.val < s.val) :
    (r.val + s.val) / 2 =
      (1 / 2 : ℚ) * ((r.num : ℚ) * s.den + (s.num : ℚ) * r.den) / ((r.den : ℚ) * s.den) ∧
    (r.val + s.val) / 2 ∈ Set.Ioo r.val s.val ∧ (Set.Ioo r.val s.val).Infinite := by
  refine ⟨?_, ⟨by linarith, by linarith⟩, Set.Ioo_infinite h⟩
  unfold Fraction.val
  rw [div_add_div _ _ r.den_ne s.den_ne]
  ring

abbrev StrictRationalMidpoint := p021_l40_corrected

def interiorPoint (r s : ℚ) : ℕ → ℚ
  | 0 => (r + s) / 2
  | n + 1 => (interiorPoint r s n + s) / 2

theorem p021_l44 (r s : ℚ) (h : r < s) :
    StrictMono (interiorPoint r s) ∧
    ∀ n, interiorPoint r s n ∈ Set.Ioo r s ∧
      (s - interiorPoint r s n) * 2 ^ (n + 1) = s - r := by
  have spec (n : ℕ) : interiorPoint r s n ∈ Set.Ioo r s ∧
      (s - interiorPoint r s n) * 2 ^ (n + 1) = s - r := by
    induction n with
    | zero =>
      rw [interiorPoint]
      exact ⟨⟨by linarith, by linarith⟩, by ring⟩
    | succ n ih =>
      obtain ⟨⟨lower, upper⟩, gap⟩ := ih
      rw [interiorPoint, pow_succ (2 : ℚ) (n + 1)]
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      calc
        _ = (s - interiorPoint r s n) * 2 ^ (n + 1) := by ring
        _ = _ := gap
  refine ⟨strictMono_nat_of_lt_succ ?_, spec⟩
  intro n
  change interiorPoint r s n < (interiorPoint r s n + s) / 2
  linarith [(spec n).1.2]

abbrev DyadicInteriorPoints := p021_l44

end Bridger.RealAnalysisConstructive.Chapter00
