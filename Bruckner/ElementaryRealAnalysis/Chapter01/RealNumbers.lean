import Mathlib.Analysis.Real.Pi.Irrational
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # §1.2 · From rationals to reals (PDF 27) -/

namespace Bruckner.ElementaryRealAnalysis.Chapter01

abbrev p027_l04 := ℝ
abbrev RealLine := p027_l04

theorem p027_l08 :
    Function.Injective (fun n : ℕ => (n : ℝ)) ∧
    Function.Injective (fun z : ℤ => (z : ℝ)) ∧
    Function.Injective (fun q : ℚ => (q : ℝ)) := by
  exact ⟨Nat.cast_injective, Int.cast_injective, Rat.cast_injective⟩

abbrev NumberSystemEmbeddings := p027_l08

/- Multiplying the Taylor polynomial of degree n at 1 by n! clears every
denominator. One more term gives a strict lower bound for the exponential. -/
private noncomputable def atOne (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (1 : ℝ) ^ i / i.factorial

private theorem atOne_step (n : ℕ) :
    atOne (n + 1) = atOne n + 1 / ((n + 1).factorial : ℝ) := by
  unfold atOne
  rw [Finset.sum_range_succ, one_pow]

private theorem scaled_atOne (n : ℕ) :
    ∃ z : ℤ, (n.factorial : ℝ) * atOne n = z := by
  induction n with
  | zero => exact ⟨1, by simp [atOne]⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨((n : ℤ) + 1) * z + 1, ?_⟩
    have hf : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
    rw [atOne_step, mul_add, mul_one_div, div_self hf.ne',
      Nat.factorial_succ, Nat.cast_mul, mul_assoc, hz]
    push_cast
    rfl

private theorem scaled_remainder (n : ℕ) (hn : 1 ≤ n) :
    (n.factorial : ℝ) * (Real.exp 1 - atOne n) ∈ Set.Ioo (0 : ℝ) 1 := by
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hp : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  constructor
  · have lower : atOne (n + 1) ≤ Real.exp 1 :=
      Real.sum_le_exp_of_nonneg zero_le_one _
    rw [atOne_step] at lower
    exact mul_pos hf (sub_pos.mpr ((lt_add_of_pos_right _ (one_div_pos.mpr hp)).trans_le lower))
  · have bound := Real.exp_bound' (x := 1) zero_le_one le_rfl (Nat.succ_pos n)
    have ht : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 2 ≤ n + 1 by omega)
    rw [← lt_div_iff₀' hf]
    apply lt_of_le_of_lt (sub_le_iff_le_add'.mpr bound)
    have hd : (0 : ℝ) < ((n + 1).factorial : ℝ) * ((n + 1 : ℕ) : ℝ) :=
      mul_pos hp (by exact_mod_cast Nat.succ_pos n)
    rw [one_pow, one_mul, div_lt_div_iff₀ hd hf, one_mul,
      Nat.factorial_succ, Nat.cast_mul, mul_right_comm _ (n.factorial : ℝ)]
    exact mul_lt_mul_of_pos_right (by nlinarith) hf

private theorem exp_one_irrational : Irrational (Real.exp 1) := by
  rintro ⟨q, hq⟩
  let n := q.den
  have hn : 0 < n := q.den_pos
  obtain ⟨k, hk⟩ := Nat.dvd_factorial hn le_rfl
  have hq' : (n.factorial : ℝ) * Real.exp 1 = ((q.num * (k : ℤ) : ℤ) : ℝ) := by
    rw [← hq, Rat.cast_def, hk, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    have hd : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    change (n : ℝ) * k * ((q.num : ℝ) / n) = _
    rw [mul_comm (n : ℝ), mul_assoc, mul_div_cancel₀ _ hd, mul_comm]
  obtain ⟨z, hz⟩ := scaled_atOne n
  have h := scaled_remainder n hn
  rw [mul_sub, hq', hz, ← Int.cast_sub] at h
  have hpos : (0 : ℤ) < q.num * (k : ℤ) - z := by exact_mod_cast h.1
  have hlt : q.num * (k : ℤ) - z < 1 := by exact_mod_cast h.2
  omega

theorem p027_l10 :
    Irrational (Real.sqrt 2) ∧ Irrational (Real.exp 1) ∧ Irrational Real.pi := by
  exact ⟨irrational_sqrt_two, exp_one_irrational, irrational_pi⟩

abbrev ThreeIrrationalReals := p027_l10

theorem p027_l16 : Real.sqrt 2 ^ 2 = 2 := by
  exact Real.sq_sqrt (by norm_num)

abbrev SquareOfRootTwo := p027_l16

theorem p027_l18 : (1.4142136 : ℝ) ^ 2 ≠ 2 := by
  norm_num

abbrev RoundedRootIsNotExact := p027_l18

theorem p027_l37 (S : Set ℝ) (hne : S.Nonempty) (hb : BddAbove S) :
    ∃ x : ℝ, IsLUB S x := by
  exact Real.exists_isLUB hne hb

abbrev RealOrderCompleteness := p027_l37

end Bruckner.ElementaryRealAnalysis.Chapter01
