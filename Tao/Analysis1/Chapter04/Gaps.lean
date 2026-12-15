import Tao.Analysis1.Chapter04.Descent
import Mathlib.Order.Bounds.Defs

/-! §4.4. Bracket the missing positive square root using rational arithmetic.
Translations of the lower set exhibit infinitely many distinct gaps. -/

namespace Tao.Analysis1.Chapter04

theorem p109_l24 (ε : ℚ)
    (h : ¬ ∃ x : ℚ, 0 ≤ x ∧ x^2 < 2 ∧ 2 < (x+ε)^2)
    (x : ℚ) (hx : 0 ≤ x) (hs : x^2 < 2) : (x+ε)^2 < 2 := by
  have le : (x+ε)^2 ≤ 2 := le_of_not_gt (fun k => h ⟨x,hx,hs,k⟩)
  exact lt_of_le_of_ne le (fun e => NoRationalSquareRootTwo ⟨x+ε,e⟩)

abbrev NoBracketStep := p109_l24

theorem p109_l28 (ε : ℚ) (hε : 0 < ε) (n : ℕ) : 0 ≤ (n : ℚ)*ε :=
  mul_nonneg (Nat.cast_nonneg n) hε.le

abbrev NonnegativeGridPoint := p109_l28

theorem p109_l26 (ε : ℚ) (hε : 0 < ε)
    (h : ¬ ∃ x : ℚ, 0 ≤ x ∧ x^2 < 2 ∧ 2 < (x+ε)^2) :
    ε^2 < 2 ∧ (2*ε)^2 < 2 ∧ ∀ n : ℕ, ((n : ℚ)*ε)^2 < 2 := by
  have grid (n : ℕ) : ((n : ℚ)*ε)^2 < 2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact NoBracketStep ε h _ (NonnegativeGridPoint ε hε n) ih
  exact ⟨by simpa using grid 1, by simpa using grid 2, grid⟩

abbrev NoBracketGrid := p109_l26

theorem p109_l29 (ε : ℚ) (hε : 0 < ε) :
    ∃ n : ℕ, 2/ε < n ∧ 2 < (n : ℚ)*ε ∧ 4 < ((n : ℚ)*ε)^2 := by
  obtain ⟨n,h⟩ := NaturalAboveRational (2/ε)
  have ht := (div_lt_iff₀ hε).mp h
  refine ⟨n, h, ht, ?_⟩
  have hs := (NaturalPowerStrictOrder _ _ 2 ht (by norm_num) (by decide)).1
  exact (show (4 : ℚ) = 2^2 by norm_num).trans_lt hs

abbrev GridPointAboveTwo := p109_l29

theorem proposition_4_4_5 (ε : ℚ) (hε : 0 < ε) :
    ∃ x : ℚ, 0 ≤ x ∧ x^2 < 2 ∧ 2 < (x+ε)^2 := by
  by_contra h
  obtain ⟨n, _, _, hs⟩ := GridPointAboveTwo ε hε
  exact hs.not_ge (((NoBracketGrid ε hε h).2.2 n).le.trans (by norm_num))

abbrev RationalSquareBracket := proposition_4_4_5

theorem p109_l39 : (1.414 : ℚ) = 1414/1000 ∧ (0.001 : ℚ) = 1/1000 := by norm_num

abbrev DecimalFractionValues := p109_l39

theorem example_4_4_6 :
    (0 : ℚ) < 0.001 ∧ (0 : ℚ) ≤ 1.414 ∧
    (1.414 : ℚ)^2 = 1.999396 ∧ (1.414 + 0.001 : ℚ)^2 = 2.002225 ∧
    (1.414 : ℚ)^2 < 2 ∧ 2 < (1.414 + 0.001 : ℚ)^2 := by norm_num

abbrev ThousandthBracket := example_4_4_6

def p108_l23_lower (x : ℚ) : Prop := x < 0 ∨ x^2 < 2

abbrev BelowSquareGap := p108_l23_lower

theorem p108_l25 (ε : ℚ) (hε : 0 < ε) :
    ∃ x y : ℚ, BelowSquareGap x ∧ ¬ BelowSquareGap y ∧ x < y ∧ RationalDistance x y = ε := by
  obtain ⟨x, hx, hl, hu⟩ := RationalSquareBracket ε hε
  refine ⟨x, x+ε, Or.inr hl, ?_, by linarith, ?_⟩
  · rintro (h | h)
    · linarith
    · exact hu.not_gt h
  · change |x-(x+ε)| = ε
    rw [show x-(x+ε) = -ε by ring, abs_neg, abs_of_pos hε]

abbrev ArbitrarilyNarrowGap := p108_l25

private theorem aboveGap {y : ℚ} (hy : 0 ≤ y) (hs : 2 < y^2) :
    ∀ {x : ℚ}, BelowSquareGap x → x < y := by
  intro x hx
  rcases lt_or_ge x 0 with h | h
  · exact h.trans_le hy
  · exact (sq_lt_sq₀ h hy).mp ((Or.resolve_left hx h.not_gt).trans hs)

-- This rational transformation stays on the original side of the gap
-- and moves strictly toward it; no real square root is used.
private theorem improve (x : ℚ) (hx : 0 ≤ x) :
    ∃ y : ℚ, 0 < y ∧ (x^2 < 2 → x < y ∧ y^2 < 2) ∧
      (2 < x^2 → y < x ∧ 2 < y^2) := by
  have hd : 0 < x+2 := by linarith
  refine ⟨(2*x+2)/(x+2), div_pos (by linarith) hd, ?_, ?_⟩
  · intro h
    rw [lt_div_iff₀ hd, div_pow, div_lt_iff₀ (pow_pos hd 2)]
    exact ⟨by linear_combination h, by linear_combination 2 * h⟩
  · intro h
    rw [div_lt_iff₀ hd, div_pow, lt_div_iff₀ (pow_pos hd 2)]
    exact ⟨by linear_combination h, by linear_combination 2 * h⟩

theorem p108_l23 : ∃ s : Set ℚ, s.Nonempty ∧ BddAbove s ∧
    (∀ x y : ℚ, x ≤ y → y ∈ s → x ∈ s) ∧ ¬ ∃ u, IsLUB s u := by
  let s : Set ℚ := {x | BelowSquareGap x}
  have h1 : (1 : ℚ) ∈ s := Or.inr (by norm_num : (1 : ℚ)^2 < 2)
  refine ⟨s, ⟨1, h1⟩, ⟨2, fun {_} h => (aboveGap (by norm_num : (0 : ℚ) ≤ 2)
    (by norm_num) h).le⟩, ?_, ?_⟩
  · intro x y hxy hy
    change BelowSquareGap y at hy
    rcases lt_or_ge x 0 with h | h
    · exact Or.inl h
    · have h0 := h.trans hxy
      exact Or.inr (((sq_le_sq₀ h h0).mpr hxy).trans_lt (Or.resolve_left hy h0.not_gt))
  · rintro ⟨u, hu⟩
    have h0 : 0 ≤ u := (by norm_num : (0 : ℚ) ≤ 1).trans (hu.1 h1)
    obtain ⟨v, hv, lo, hi⟩ := improve u h0
    rcases lt_trichotomy (u^2) 2 with h | h | h
    · exact (lo h).1.not_ge (hu.1 (show v ∈ s from Or.inr (lo h).2))
    · exact NoRationalSquareRootTwo ⟨u, h⟩
    · have upper : v ∈ upperBounds s := fun {_} k => (aboveGap hv.le (hi h).2 k).le
      exact (hi h).1.not_ge (hu.2 upper)

abbrev RationalOrderIncomplete := p108_l23

theorem p108_l24 :
    ∃ gaps : ℕ → Set ℚ, Function.Injective gaps ∧
      ∀ n, (gaps n).Nonempty ∧ BddAbove (gaps n) ∧
        (∀ x y : ℚ, x ≤ y → y ∈ gaps n → x ∈ gaps n) ∧ ¬ ∃ u, IsLUB (gaps n) u := by
  obtain ⟨s, ⟨a,ha⟩, ⟨b,hb⟩, down, gap⟩ := RationalOrderIncomplete
  let step := b-a+1
  have hs : 0 < step := by unfold step; linarith [show a ≤ b from hb ha]
  let shift (n : ℕ) := (n : ℚ)*step
  let gaps (n : ℕ) : Set ℚ := {x | x-shift n ∈ s}
  have separates (m n : ℕ) (h : m < n) : gaps m ≠ gaps n := by
    intro eq
    have mem : a+shift n ∈ gaps n := by
      change a+shift n-shift n ∈ s
      rwa [add_sub_cancel_right]
    rw [← eq] at mem
    have ub : a+shift n-shift m ≤ b := hb mem
    have hmn : (m : ℚ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt h
    have d := mul_le_mul_of_nonneg_right hmn hs.le
    rw [add_mul, one_mul] at d
    change shift m + step ≤ shift n at d
    have e : step = b-a+1 := rfl
    linarith
  refine ⟨gaps, ?_, ?_⟩
  · intro m n eq
    rcases lt_trichotomy m n with h | h | h
    · exact (separates m n h eq).elim
    · exact h
    · exact (separates n m h eq.symm).elim
  · intro n
    refine ⟨⟨a+shift n, ?_⟩, ⟨b+shift n, ?_⟩, ?_, ?_⟩
    · change a+shift n-shift n ∈ s
      rwa [add_sub_cancel_right]
    · intro x h
      have : x-shift n ≤ b := hb h
      linarith
    · intro x y h k
      exact down (x-shift n) (y-shift n) (by linarith) k
    · rintro ⟨u, hu⟩
      refine gap ⟨u-shift n, ?_, ?_⟩
      · intro x h
        have mem : x+shift n ∈ gaps n := by
          change x+shift n-shift n ∈ s
          rwa [add_sub_cancel_right]
        have : x+shift n ≤ u := hu.1 mem
        linarith
      · intro v hv
        have upper : v+shift n ∈ upperBounds (gaps n) := by
          intro x h
          have : x-shift n ≤ v := hv h
          linarith
        have : u ≤ v+shift n := hu.2 upper
        linarith

abbrev InfinitelyManyRationalGaps := p108_l24

end Tao.Analysis1.Chapter04
