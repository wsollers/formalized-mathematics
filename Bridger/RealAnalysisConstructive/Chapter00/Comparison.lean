import Bridger.RealAnalysisConstructive.Chapter00.Fractions
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

/-! §0.2. Left-to-right comparison, counting one three-way comparison per digit. -/

namespace Bridger.RealAnalysisConstructive.Chapter00

def Reports {α : Type} [LT α] (a b : α) : Ordering → Prop
  | .lt => a < b
  | .eq => a = b
  | .gt => b < a

def scanDigits : ℕ → ℕ → ℕ → Ordering × ℕ
  | 0, _, _ => (.eq, 0)
  | k + 1, a, b =>
    let p := 10 ^ k
    if a / p < b / p then (.lt, 1)
    else if b / p < a / p then (.gt, 1)
    else
      let rest := scanDigits k (a % p) (b % p)
      (rest.1, rest.2 + 1)

private theorem leadingDigit (a k : ℕ) (h : a < 10 ^ (k + 1)) : a / 10 ^ k < 10 := by
  rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 10 ^ k), mul_comm, ← pow_succ]
  exact h

private theorem scan_spec (k a b : ℕ) (ha : a < 10 ^ k) (hb : b < 10 ^ k) :
    Reports a b (scanDigits k a b).1 ∧ (scanDigits k a b).2 ≤ k := by
  induction k generalizing a b with
  | zero =>
    simp only [pow_zero] at ha hb
    exact ⟨show a = b by omega, le_rfl⟩
  | succ k ih =>
    have ha' := leadingDigit a k ha
    have hb' := leadingDigit b k hb
    have hp : 0 < 10 ^ k := by positivity
    simp only [scanDigits]
    split
    · rename_i h
      exact ⟨show a < b from lt_of_not_ge fun e => h.not_ge (Nat.div_le_div_right e),
        Nat.succ_le_succ (Nat.zero_le k)⟩
    · split
      · rename_i h
        exact ⟨show b < a from lt_of_not_ge fun e => h.not_ge (Nat.div_le_div_right e),
          Nat.succ_le_succ (Nat.zero_le k)⟩
      · rename_i h₁ h₂
        have he : a / 10 ^ k = b / 10 ^ k := le_antisymm (le_of_not_gt h₂) (le_of_not_gt h₁)
        obtain ⟨hc, hn⟩ := ih _ _ (Nat.mod_lt a hp) (Nat.mod_lt b hp)
        refine ⟨?_, Nat.succ_le_succ hn⟩
        have hma := Nat.mod_add_div a (10 ^ k)
        have hmb := Nat.mod_add_div b (10 ^ k)
        rw [he] at hma
        change Reports a b (scanDigits k (a % 10 ^ k) (b % 10 ^ k)).1
        cases h : (scanDigits k (a % 10 ^ k) (b % 10 ^ k)).1 <;>
          rw [h] at hc <;> simp only [Reports] at hc ⊢ <;> omega

def decimalCompare (a b : ℕ) : Ordering × ℕ :=
  scanDigits (Nat.log 10 (max a b) + 1) a b

theorem p021_l50 (a b : ℕ) :
    Reports a b (decimalCompare a b).1 ∧
    (decimalCompare a b).2 ≤ Nat.log 10 (max a b) + 1 := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 10) (max a b)
  exact scan_spec _ _ _ (lt_of_le_of_lt (le_max_left _ _) h)
    (lt_of_le_of_lt (le_max_right _ _) h)

abbrev DecimalComparisonCost := p021_l50

def signedCompare (a b : ℤ) : Ordering × ℕ :=
  if a < 0 then
    if b < 0 then decimalCompare b.natAbs a.natAbs else (.lt, 0)
  else if b < 0 then (.gt, 0) else decimalCompare a.natAbs b.natAbs

theorem p021_l48 (a b : ℤ) :
    Reports a b (signedCompare a b).1 ∧
    (signedCompare a b).2 ≤ Nat.log 10 (max a.natAbs b.natAbs) + 1 := by
  unfold signedCompare
  split
  · rename_i ha
    split
    · rename_i hb
      have ha' : (a.natAbs : ℤ) = -a := by rw [Int.natCast_natAbs, abs_of_neg ha]
      have hb' : (b.natAbs : ℤ) = -b := by rw [Int.natCast_natAbs, abs_of_neg hb]
      obtain ⟨h, n⟩ := p021_l50 b.natAbs a.natAbs
      refine ⟨?_, by simpa only [max_comm b.natAbs a.natAbs] using n⟩
      cases e : (decimalCompare b.natAbs a.natAbs).1 <;>
        rw [e] at h <;> simp only [Reports] at h ⊢ <;> omega
    · exact ⟨show a < b by omega, Nat.zero_le _⟩
  · rename_i ha
    split
    · exact ⟨show b < a by omega, Nat.zero_le _⟩
    · rename_i hb
      have ha' := Int.natAbs_of_nonneg (le_of_not_gt ha)
      have hb' := Int.natAbs_of_nonneg (le_of_not_gt hb)
      obtain ⟨h, n⟩ := p021_l50 a.natAbs b.natAbs
      refine ⟨?_, n⟩
      cases e : (decimalCompare a.natAbs b.natAbs).1 <;>
        rw [e] at h <;> simp only [Reports] at h ⊢ <;> omega

abbrev IntegerComparisonCost := p021_l48

def Fraction.order (r s : Fraction) : Ordering :=
  if 0 < r.den * s.den then (signedCompare (r.num * s.den) (s.num * r.den)).1
  else (signedCompare (s.num * r.den) (r.num * s.den)).1

theorem p021_l45 (r s : Fraction) : Reports r.val s.val (r.order s) := by
  unfold Fraction.order
  split
  · rename_i h
    have hc := (p021_l48 (r.num * s.den) (s.num * r.den)).1
    cases e : (signedCompare (r.num * s.den) (s.num * r.den)).1 <;> rw [e] at hc
    · exact (definition_0_2_1_2 r s).mpr (Or.inl ⟨h, hc⟩)
    · exact (definition_0_2_1_1 r s).mpr hc
    · exact (definition_0_2_1_2 s r).mpr (Or.inl ⟨by rw [mul_comm]; exact h, hc⟩)
  · rename_i h
    have hn := lt_of_le_of_ne (le_of_not_gt h) (mul_ne_zero r.nz s.nz)
    have hc := (p021_l48 (s.num * r.den) (r.num * s.den)).1
    cases e : (signedCompare (s.num * r.den) (r.num * s.den)).1 <;> rw [e] at hc
    · exact (definition_0_2_1_2 r s).mpr (Or.inr ⟨hn, hc⟩)
    · exact (definition_0_2_1_1 r s).mpr (Eq.symm hc)
    · exact (definition_0_2_1_2 s r).mpr (Or.inr ⟨by rw [mul_comm]; exact hn, hc⟩)

abbrev CompareCrossProducts := p021_l45

def rationalCompare (r s : ℚ) := (Fraction.present r).order (Fraction.present s)

theorem theorem_0_2_3 (r s : ℚ) :
    Reports r s (rationalCompare r s) ∧ ∀ o, Reports r s o → o = rationalCompare r s := by
  have hr : Reports r s (rationalCompare r s) := by
    simpa only [definition_0_2_1, rationalCompare] using
      p021_l45 (Fraction.present r) (Fraction.present s)
  refine ⟨hr, ?_⟩
  intro o ho
  cases o <;> cases e : rationalCompare r s <;> rw [e] at hr <;>
    simp only [Reports] at hr ho <;> first | rfl | (exfalso; linarith)

abbrev RationalTrichotomy := theorem_0_2_3

theorem definition_0_2_4 (r s : ℚ) :
    (r ≤ s ↔ ¬ s < r) ∧ (r ≤ s ↔ r < s ∨ r = s) :=
  ⟨not_lt.symm, le_iff_lt_or_eq⟩

abbrev WeakRationalOrder := definition_0_2_4

theorem corollary_0_2_5 (r s : Fraction) :
    r.val ≤ s.val ↔
    (0 < r.den * s.den ∧ r.num * s.den ≤ s.num * r.den) ∨
    (r.den * s.den < 0 ∧ s.num * r.den ≤ r.num * s.den) := by
  rw [← not_lt, definition_0_2_1_2]
  unfold Fraction.less
  rw [mul_comm s.den r.den]
  rcases lt_or_gt_of_ne (mul_ne_zero r.nz s.nz) with h | h <;>
    simp [h, not_lt_of_ge h.le]

abbrev WeakFractionOrder := corollary_0_2_5

theorem lemma_0_2_6 (r s : ℚ) (h : ∀ ε : ℚ, 0 < ε → r ≤ s + ε) : r ≤ s := by
  apply (definition_0_2_4 r s).1.mpr
  intro hsr
  have half := h ((r - s) / 2) (by linarith)
  linarith

abbrev RationalWiggle := lemma_0_2_6

theorem p022_l17 (r s : ℚ) (h : ∀ t : ℚ, s < t → r ≤ t) : r ≤ s :=
  lemma_0_2_6 r s fun ε hε => h _ (by linarith)

abbrev ComparisonWithAllLargerBounds := p022_l17

theorem remark_0_2_7 (r s : ℚ) : (s < r → False) → r ≤ s :=
  (definition_0_2_4 r s).1.mpr

abbrev DirectProofOfWeakOrder := remark_0_2_7

theorem corollary_0_2_8 (r s : ℚ) (h : ∀ ε : ℚ, 0 < ε → r < s + ε) : r ≤ s :=
  lemma_0_2_6 r s fun ε hε => (h ε hε).le

abbrev StrictRationalWiggle := corollary_0_2_8

theorem p022_l39 (r : ℚ) : |r| = if 0 ≤ r then r else -r := by
  split
  · exact abs_of_nonneg ‹0 ≤ r›
  · exact abs_of_neg (lt_of_not_ge ‹¬ 0 ≤ r›)

abbrev RationalAbsoluteValue := p022_l39

end Bridger.RealAnalysisConstructive.Chapter00
