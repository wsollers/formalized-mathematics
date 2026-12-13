import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# §1.2 · Decimal representations (PDF 27)

The digit with index zero occupies the tenths place. For negative reals use
the floor and a nonnegative fractional part. A terminating expansion has
an eventually constant zero tail, which also counts as periodic.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter01

theorem p027_l23 (x : ℝ) :
    (⌊x⌋ : ℝ) + Real.ofDigits (Real.digits (Int.fract x) 10) = x := by
  rw [Real.ofDigits_digits (by decide : 1 < (10 : ℕ))
    (show Int.fract x ∈ Set.Ico 0 1 from ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩)]
  exact Int.floor_add_fract x

abbrev RealDecimalExpansion := p027_l23

-- To recover one quotient digit it suffices to know the dividend modulo 10n.
private theorem digit_of_ratio (m n i : ℕ) :
    (Real.digits ((m : ℝ) / n) 10 i).val = m * 10 ^ (i + 1) % (n * 10) / n := by
  have hcast : (m : ℝ) * ((10 : ℕ) : ℝ) ^ (i + 1) =
      ((m * 10 ^ (i + 1) : ℕ) : ℝ) := by simp
  rw [Real.digits, Fin.val_ofNat, Nat.mod_mul_right_div_self, div_mul_eq_mul_div,
    hcast, Nat.floor_div_eq_div]

theorem p027_l24 (q : ℚ) :
    ∃ a p : ℕ, 0 < p ∧ ∀ i : ℕ,
      Real.digits (Int.fract (q : ℝ)) 10 (a + i) =
      Real.digits (Int.fract (q : ℝ)) 10 (a + i + p) := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le
    (Rat.num_nonneg.mpr (Int.fract_nonneg q))
  let n := (Int.fract q).den
  have hn : 0 < n := (Int.fract q).den_pos
  have hq : Int.fract (q : ℝ) = (m : ℝ) / n := by
    rw [← Rat.cast_fract, Rat.cast_def, hm, Int.cast_natCast]
  let state (i : ℕ) : Fin (n * 10) :=
    ⟨m * 10 ^ (i + 1) % (n * 10), Nat.mod_lt _ (by omega)⟩
  obtain ⟨a, b, hab, he⟩ : ∃ a b : ℕ, a < b ∧ state a = state b := by
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite state
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact ⟨i, j, hlt, h⟩
    · exact ⟨j, i, hgt, h.symm⟩
  have heq : Nat.ModEq (n * 10) (m * 10 ^ (a + 1)) (m * 10 ^ (b + 1)) :=
    congrArg Fin.val he
  refine ⟨a, b - a, by omega, fun i => ?_⟩
  apply Fin.ext
  rw [hq, digit_of_ratio, digit_of_ratio]
  have ha : a + i + 1 = a + 1 + i := by omega
  have hb : a + i + (b - a) + 1 = b + 1 + i := by omega
  rw [ha, hb, pow_add, pow_add (10 : ℕ) (b + 1) i,
    ← mul_assoc, ← mul_assoc m (10 ^ (b + 1))]
  exact congrArg (fun r : ℕ => r / n) (heq.mul_right (10 ^ i))

abbrev RationalDecimalEventuallyRepeats := p027_l24

theorem p027_l24_quarter : (1 : ℝ) / 4 = 0.25 := by
  norm_num

abbrev TerminatingQuarter := p027_l24_quarter

theorem p027_l25 : Real.ofDigits (fun _ => (3 : Fin 10)) = 1 / 3 := by
  have h := Real.ofDigits_eq_sum_add_ofDigits (fun _ => (3 : Fin 10)) 1
  have hd : (3 : Fin 10).val = 3 := rfl
  norm_num [Real.ofDigitsTerm, hd] at h
  linarith

abbrev RepeatingThird := p027_l25

theorem p027_l26 (d : ℕ → Fin 10) :
    HasSum (Real.ofDigitsTerm d) (Real.ofDigits d) ∧ Real.ofDigits d ∈ Set.Icc 0 1 := by
  exact ⟨Real.summable_ofDigitsTerm.hasSum, Real.ofDigits_nonneg d, Real.ofDigits_le_one d⟩

abbrev EveryDecimalHasAValue := p027_l26

theorem p027_l27 :
    ∃ d : ℕ → Fin 10, 1 + Real.ofDigits d ∈ Set.Ioo 1.414213 1.414214 ∧
      (1 + Real.ofDigits d) ^ 2 = 2 := by
  have hlo : 1.414213 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 2 < 1.414214 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hx : Real.sqrt 2 - 1 ∈ Set.Ico 0 1 := ⟨by linarith, by linarith⟩
  refine ⟨Real.digits (Real.sqrt 2 - 1) 10, ?_⟩
  rw [Real.ofDigits_digits (by decide : 1 < (10 : ℕ)) hx,
    show 1 + (Real.sqrt 2 - 1) = Real.sqrt 2 by linarith]
  exact ⟨⟨hlo, hhi⟩, Real.sq_sqrt (by norm_num)⟩

abbrev RootTwoDecimalPrefix := p027_l27

end Bruckner.ElementaryRealAnalysis.Chapter01
