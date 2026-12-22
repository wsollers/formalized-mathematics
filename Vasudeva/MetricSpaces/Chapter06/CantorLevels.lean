import Vasudeva.MetricSpaces.Chapter06.Products
import Vasudeva.MetricSpaces.Chapter02.Intervals

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter06
open Set

private lemma leftThird (x : ℝ) (A : Set ℝ) :
    x ∈ (fun t : ℝ => t / 3) '' A ↔ 3*x ∈ A := by
  constructor
  · rintro ⟨t, member, rfl⟩
    rwa [show 3 * (t/3) = t by ring]
  · exact fun member => ⟨_, member, by ring⟩

private lemma rightThird (x : ℝ) (A : Set ℝ) :
    x ∈ (fun t : ℝ => (2+t) / 3) '' A ↔ 3*x - 2 ∈ A := by
  constructor
  · rintro ⟨t, member, rfl⟩
    rwa [show 3 * ((2+t)/3) - 2 = t by ring]
  · exact fun member => ⟨_, member, by ring⟩

theorem p220_l01 : preCantorSet 1 = Icc 0 1 \ Ioo (1/3) (2/3) ∧
    preCantorSet 1 = Icc 0 (1/3) ∪ Icc (2/3) 1 := by
  constructor <;> ext x <;>
    simp only [preCantorSet, mem_union, leftThird, rightThird, mem_Icc, mem_sdiff, mem_Ioo] <;>
    constructor <;> intro member <;> grind
abbrev FirstMiddleThirdDeletion := p220_l01

theorem p220_l16 :
    preCantorSet 2 = preCantorSet 1 \ (Ioo (1/9) (2/9) ∪ Ioo (7/9) (8/9)) ∧
    preCantorSet 2 = Icc 0 (1/9) ∪ Icc (2/9) (1/3) ∪ Icc (2/3) (7/9) ∪ Icc (8/9) 1 := by
  have second := preCantorSet_succ 1
  constructor <;> ext x <;>
    simp only [second, p220_l01.2, mem_union, leftThird, rightThird, mem_Icc, mem_sdiff, mem_Ioo] <;>
    constructor <;> intro member <;> grind
abbrev SecondMiddleThirdDeletion := p220_l16

theorem p220_l43 : Antitone preCantorSet ∧ cantorSet = ⋂ n, preCantorSet (n+1) :=
  ⟨preCantorSet_antitone, (preCantorSet_antitone.iInter_nat_add 1).symm⟩
abbrev DescendingLevelsAndIntersection := p220_l43

-- Zero-based, in spatial order. Splitting at 2^n selects the first digit.
def cell : ℕ → ℕ → Set ℝ
  | 0, _ => Icc 0 1
  | n+1, k =>
    if k < 2^n then (fun t => t/3) '' cell n k
    else (fun t => (2+t)/3) '' cell n (k - 2^n)

private lemma cellsCover (n : ℕ) (x : ℝ) :
    x ∈ preCantorSet n ↔ ∃ k < 2^n, x ∈ cell n k := by
  induction n generalizing x with
  | zero => simp [cell]
  | succ n previous =>
    rw [preCantorSet_succ, mem_union, leftThird, rightThird, previous, previous, pow_succ]
    constructor
    · rintro (⟨k, bound, inside⟩ | ⟨k, bound, inside⟩)
      · exact ⟨k, by omega, by rw [cell, if_pos bound, leftThird]; exact inside⟩
      · refine ⟨k + 2^n, by omega, ?_⟩
        rw [cell, if_neg (by omega), Nat.add_sub_cancel, rightThird]
        exact inside
    · rintro ⟨k, bound, inside⟩
      rw [cell] at inside
      split_ifs at inside with lower
      · exact Or.inl ⟨k, lower, (leftThird _ _).mp inside⟩
      · exact Or.inr ⟨k - 2^n, by omega, (rightThird _ _).mp inside⟩

private lemma intervalCell (n k : ℕ) :
    ∃ a b : ℝ, a < b ∧ b - a = (3 ^ n : ℝ)⁻¹ ∧ cell n k = Icc a b := by
  induction n generalizing k with
  | zero => exact ⟨0, 1, zero_lt_one, by norm_num, rfl⟩
  | succ n previous =>
    rw [cell, pow_succ, mul_inv]
    split
    · obtain ⟨a, b, order, width, equal⟩ := previous k
      refine ⟨a/3, b/3, by linarith, by rw [← width]; ring, ?_⟩
      rw [equal]
      ext x
      rw [leftThird, mem_Icc, mem_Icc]
      constructor <;> rintro ⟨lower, upper⟩ <;> constructor <;> linarith
    · obtain ⟨a, b, order, width, equal⟩ := previous (k - 2^n)
      refine ⟨(2+a)/3, (2+b)/3, by linarith, by rw [← width]; ring, ?_⟩
      rw [equal]
      ext x
      rw [rightThird, mem_Icc, mem_Icc]
      constructor <;> rintro ⟨lower, upper⟩ <;> constructor <;> linarith

private lemma cellOrder (n : ℕ) {i j : ℕ} (order : i < j) (bound : j < 2^n)
    {x y : ℝ} (left : x ∈ cell n i) (right : y ∈ cell n j) : x < y := by
  induction n generalizing i j x y with
  | zero => norm_num at bound; omega
  | succ n previous =>
    rw [pow_succ] at bound
    rw [cell] at left right
    split_ifs at left right with first second
    · exact by linarith [previous order second ((leftThird _ _).mp left) ((leftThird _ _).mp right)]
    · have lower := preCantorSet_subset_unitInterval ((cellsCover n (3*x)).mpr
        ⟨i, first, (leftThird _ _).mp left⟩)
      have upper := preCantorSet_subset_unitInterval ((cellsCover n (3*y-2)).mpr
        ⟨j - 2^n, by omega, (rightThird _ _).mp right⟩)
      linarith [lower.2, upper.1]
    · omega
    · have near := previous (i := i - 2^n) (j := j - 2^n) (by omega) (by omega)
        ((rightThird _ _).mp left) ((rightThird _ _).mp right)
      linarith

theorem p220_l45 (n : ℕ) :
    preCantorSet n = (⋃ k < 2^n, cell n k) ∧
    (∀ k < 2^n, ∃ a b, a < b ∧ b - a = (3 ^ n : ℝ)⁻¹ ∧ cell n k = Icc a b) ∧
    ∀ i j, i < j → j < 2^n → ∀ x ∈ cell n i, ∀ y ∈ cell n j, x < y := by
  refine ⟨Set.ext fun x => by simpa only [mem_iUnion, exists_prop] using cellsCover n x,
    fun k _ => intervalCell n k, fun _ _ order bound _ left _ right =>
      cellOrder n order bound left right⟩
abbrev OrderedDisjointLevelIntervals := p220_l45

private lemma lowerCell {n k : ℕ} (lower : k < 2^n) :
    cell (n+1) k = (fun t => t/3) '' cell n k := by rw [cell, if_pos lower]

private lemma upperCell {n k : ℕ} (upper : ¬ k < 2^n) :
    cell (n+1) k = (fun t => (2+t)/3) '' cell n (k - 2^n) := by rw [cell, if_neg upper]

theorem p220_l45_deletion (n k : ℕ) (bound : k < 2^n) :
    ∃ a b : ℝ, a < b ∧ cell n k = Icc a b ∧
      cell (n+1) (2*k) ∪ cell (n+1) (2*k+1) =
        Icc a b \ Ioo ((2*a+b)/3) ((a+2*b)/3) := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by norm_num at bound <;> omega
    subst k
    refine ⟨0, 1, zero_lt_one, rfl, ?_⟩
    change preCantorSet 1 = _
    simpa only [mul_zero, mul_one, zero_add, add_zero] using p220_l01.1
  | succ n previous =>
    rw [pow_succ] at bound
    by_cases lower : k < 2^n
    · obtain ⟨a, b, order, parent, children⟩ := previous k lower
      refine ⟨a/3, b/3, by linarith, ?_, ?_⟩
      · rw [cell, if_pos lower, parent]
        ext x
        rw [leftThird, mem_Icc, mem_Icc]
        constructor <;> rintro ⟨lo, hi⟩ <;> constructor <;> linarith
      · have first : 2*k < 2^(n+1) := by rw [pow_succ]; omega
        have second : 2*k+1 < 2^(n+1) := by rw [pow_succ]; omega
        rw [lowerCell first, lowerCell second, ← image_union, children]
        ext x
        rw [leftThird]
        simp only [mem_sdiff, mem_Icc, mem_Ioo]
        grind
    · obtain ⟨a, b, order, parent, children⟩ := previous (k - 2^n) (by omega)
      refine ⟨(2+a)/3, (2+b)/3, by linarith, ?_, ?_⟩
      · rw [cell, if_neg lower, parent]
        ext x
        rw [rightThird, mem_Icc, mem_Icc]
        constructor <;> rintro ⟨lo, hi⟩ <;> constructor <;> linarith
      · have first : ¬ 2*k < 2^(n+1) := by rw [pow_succ]; omega
        have second : ¬ 2*k+1 < 2^(n+1) := by rw [pow_succ]; omega
        rw [upperCell first, upperCell second,
          show 2*k - 2^(n+1) = 2*(k - 2^n) by rw [pow_succ]; omega,
          show 2*k+1 - 2^(n+1) = 2*(k - 2^n)+1 by rw [pow_succ]; omega,
          ← image_union, children]
        ext x
        rw [rightThird]
        simp only [mem_sdiff, mem_Icc, mem_Ioo]
        grind
abbrev DeleteMiddleThirdOfEachCell := p220_l45_deletion

theorem p220_l53 :
    (∀ n, IsClosed (preCantorSet n)) ∧ IsClosed cantorSet ∧
      Bornology.IsBounded cantorSet ∧ IsCompact cantorSet :=
  ⟨isClosed_preCantorSet, isClosed_cantorSet, isCompact_cantorSet.isBounded, isCompact_cantorSet⟩
abbrev CantorCompactAndBounded := p220_l53

def rank : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | n+1, bits => (if bits 0 then 2^n else 0) + rank n (fun k => bits (k+1))

private lemma rankBound (n : ℕ) (bits : ℕ → Bool) : rank n bits < 2^n := by
  induction n generalizing bits with
  | zero => simp [rank]
  | succ n previous =>
    have := previous (fun k => bits (k+1))
    rw [rank, pow_succ]
    split <;> omega

private lemma rankParity (n : ℕ) (bits : ℕ → Bool) :
    rank (n+1) bits % 2 = if bits n then 1 else 0 := by
  induction n generalizing bits with
  | zero => cases value : bits 0 <;> simp [rank, value]
  | succ n previous =>
    have parity := previous (fun k => bits (k+1))
    rw [rank, pow_succ]
    split <;> omega

private lemma digitRecursion (bits : ℕ → Bool) :
    ternary bits =
      ((if bits 0 then 2 else 0) + ternary (fun k => bits (k+1))) / 3 := by
  have formula (s : ℕ → Bool) : ternary s = Real.ofDigits (digit ∘ s) := ternary_eq s
  rw [formula, formula, Real.ofDigits_eq_sum_add_ofDigits (digit ∘ bits) 1]
  cases first : bits 0 <;>
    norm_num [Real.ofDigitsTerm, Function.comp_def, digit, first] <;> ring

private lemma rankCell (n : ℕ) (bits : ℕ → Bool) : ternary bits ∈ cell n (rank n bits) := by
  induction n generalizing bits with
  | zero => exact example_6_1_2_iii.1 bits
  | succ n previous =>
    let tail := fun k => bits (k+1)
    have bound := rankBound n tail
    have member := previous tail
    rw [digitRecursion, rank]
    cases first : bits 0
    · change (0 + ternary tail) / 3 ∈ cell (n+1) (0 + rank n tail)
      rw [zero_add, zero_add, cell, if_pos bound]
      exact ⟨ternary tail, member, rfl⟩
    · change (2 + ternary tail) / 3 ∈ cell (n+1) (2^n + rank n tail)
      rw [cell, if_neg (not_lt.mpr (Nat.le_add_right (2^n) (rank n tail))),
        Nat.add_sub_cancel_left]
      exact ⟨ternary tail, member, rfl⟩

theorem p220_l61 (x : cantorSet) (n : ℕ) :
    ∃! k : ℕ, k < 2^(n+1) ∧ x.val ∈ cell (n+1) k ∧
      k % 2 = if cantorSetEquivNatToBool x n then 1 else 0 := by
  let bits := cantorSetEquivNatToBool x
  have evaluated : ternary bits = x.val := by
    rw [ternary_eq]
    simp [bits]
  have member := rankCell (n+1) bits
  rw [evaluated] at member
  refine ⟨rank (n+1) bits, ⟨rankBound _ _, member, rankParity _ _⟩, ?_⟩
  rintro k ⟨bound, inside, _⟩
  rcases lt_trichotomy k (rank (n+1) bits) with before | same | after
  · exact (lt_irrefl _ (cellOrder _ before (rankBound _ _) inside member)).elim
  · exact same
  · exact (lt_irrefl _ (cellOrder _ after bound member inside)).elim
abbrev ParityOfContainingInterval := p220_l61

theorem p220_l72 (x : cantorSet) :
    HasSum (fun i => ((digit (cantorSetEquivNatToBool x i)).val : ℝ) / 3 ^ (i+1)) x.val := by
  have sum : Summable (fun i => ((digit (cantorSetEquivNatToBool x i)).val : ℝ) / 3 ^ (i+1)) := by
    have terms := Real.summable_ofDigitsTerm (digits := digit ∘ cantorSetEquivNatToBool x)
    unfold Real.ofDigitsTerm at terms
    simpa [Function.comp_def, div_eq_mul_inv] using terms
  have equal : ternary (cantorSetEquivNatToBool x) = x.val := by
    rw [ternary_eq, Equiv.symm_apply_apply]
  have result := sum.hasSum
  change HasSum _ (ternary (cantorSetEquivNatToBool x)) at result
  rwa [equal] at result
abbrev TernaryReconstructionFromParity := p220_l72

end Vasudeva.MetricSpaces.Chapter06
