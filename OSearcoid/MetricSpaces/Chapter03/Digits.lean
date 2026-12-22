import OSearcoid.MetricSpaces.Chapter03.Midpoints
import Mathlib.Tactic.IntervalCases

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter03

open Set Real

theorem p070_l04 (x : ℝ) (inside : x ∈ Icc (0:ℝ) 1) :
    (∃ digits : ℕ → Fin 10, ofDigits digits = x) ∧
    (∃ digits : ℕ → Fin 3, ofDigits digits = x) := by
  obtain ⟨decimal, _, value⟩ := ofDigits_SurjOn (b := 10) (by decide) inside
  obtain ⟨ternary, _, other⟩ := ofDigits_SurjOn (b := 3) (by decide) inside
  exact ⟨⟨decimal, value⟩, ⟨ternary, other⟩⟩
abbrev DecimalAndTernaryExpansions := p070_l04

def prepend {b : ℕ} (first : Fin b) (rest : ℕ → Fin b) : ℕ → Fin b
  | 0 => first
  | i+1 => rest i

theorem headValue {b : ℕ} (digits : ℕ → Fin b) :
    ofDigits digits = ((digits 0).val + ofDigits (fun i => digits (i+1))) / (b:ℝ) := by
  rw [ofDigits_eq_sum_add_ofDigits digits 1]
  simp only [Finset.range_one, Finset.sum_singleton, ofDigitsTerm, zero_add, pow_one]
  ring

theorem prependValue {b : ℕ} (first : Fin b) (rest : ℕ → Fin b) :
    ofDigits (prepend first rest) = (first.val + ofDigits rest) / (b:ℝ) := headValue _

theorem p070_l12 :
    ofDigits (prepend 1 (prepend 2 (fun _ => (0 : Fin 10)))) = 12/100 ∧
    ofDigits (prepend 1 (prepend 1 (fun _ => Fin.last 9))) = 12/100 := by
  have zero : ofDigits (fun _ => (0 : Fin 10)) = 0 := by simp [ofDigits, ofDigitsTerm]
  norm_num [prependValue, zero, ofDigits_const_last_eq_one]
abbrev DecimalCarryFromRecurringNines := p070_l12

theorem p070_l13 :
    ofDigits (prepend 1 (prepend 2 (fun _ => (0 : Fin 3)))) = 5/9 ∧
    ofDigits (prepend 1 (prepend 1 (fun _ => Fin.last 2))) = 5/9 := by
  have zero : ofDigits (fun _ => (0 : Fin 3)) = 0 := by simp [ofDigits, ofDigitsTerm]
  norm_num [prependValue, zero, ofDigits_const_last_eq_one]
abbrev TernaryCarryFromRecurringTwos := p070_l13

abbrev Ternary := ℕ → Fin 3
def tailDigits (digits : Ternary) : Ternary := fun i => digits (i+1)

private theorem valueStep (digits : Ternary) :
    ofDigits digits = ((digits 0).val + ofDigits (tailDigits digits))/3 := by
  unfold tailDigits
  simpa only [Nat.cast_ofNat] using headValue digits

theorem stageDigits (n : ℕ) (x : ℝ) :
    x ∈ preCantorSet n ↔ ∃ digits : Ternary, ofDigits digits = x ∧ ∀ i < n, digits i ≠ 1 := by
  induction n generalizing x with
  | zero =>
    constructor
    · intro member
      obtain ⟨digits, value⟩ := (p070_l04 x member).2
      exact ⟨digits, value, by simp⟩
    · rintro ⟨digits, rfl, _⟩
      exact ⟨ofDigits_nonneg _, ofDigits_le_one _⟩
  | succ n earlier =>
    rw [preCantorSet_succ]
    constructor
    · rintro (⟨y, member, rfl⟩ | ⟨y, member, rfl⟩)
      · obtain ⟨digits, rfl, valid⟩ := (earlier _).mp member
        refine ⟨prepend 0 digits, by simp [prependValue], ?_⟩
        rintro (_ | i) bound
        · exact (by decide : (0 : Fin 3) ≠ 1)
        · exact valid i (by omega)
      · obtain ⟨digits, rfl, valid⟩ := (earlier _).mp member
        refine ⟨prepend 2 digits, by norm_num [prependValue], ?_⟩
        rintro (_ | i) bound
        · exact (by decide : (2 : Fin 3) ≠ 1)
        · exact valid i (by omega)
    · rintro ⟨digits, rfl, allowed⟩
      have tail := (earlier _).mpr ⟨tailDigits digits, rfl,
        fun i bound => allowed (i+1) (by omega)⟩
      have first := allowed 0 (Nat.succ_pos n)
      have choices : digits 0 = 0 ∨ digits 0 = 2 := by omega
      rw [valueStep digits]
      rcases choices with zero | two
      · exact Or.inl ⟨_, tail, by simp [zero]⟩
      · exact Or.inr ⟨_, tail, by norm_num [two]⟩

theorem p297_l41 (x : ℝ) (inside : x ∈ Icc (0:ℝ) 1) :
    x ∈ Ioo (1/3) (2/3) ↔ ∀ a : Ternary, ofDigits a = x → a 0 = 1 := by
  have deleted : x ∈ Ioo (1/3) (2/3) ↔ x ∉ preCantorSet 1 := by
    rw [p058_l18.1, mem_sdiff]; simp [inside]
  rw [deleted, stageDigits]
  simp [Nat.lt_one_iff]
abbrev FirstGapForcesLeadingOne := p297_l41

theorem p297_l48 (x : ℝ) (inside : x ∈ preCantorSet 1) :
    x ∈ Ioo (1/9) (2/9) ∪ Ioo (7/9) (8/9) ↔ ∀ a : Ternary, ofDigits a = x → a 1 = 1 := by
  have deleted : x ∈ Ioo (1/9) (2/9) ∪ Ioo (7/9) (8/9) ↔ x ∉ preCantorSet 2 := by
    rw [p058_l18.2.1] at inside
    rw [p058_l18.2.2]
    simp only [mem_union, mem_Ioo, mem_Icc] at inside ⊢
    grind
  constructor
  · intro gap digits value
    by_contra second
    have first : digits 0 ≠ 1 := by
      intro one
      have equation := valueStep digits
      rw [one, value] at equation
      norm_num at equation
      simp only [mem_union, mem_Ioo] at gap
      have lower := ofDigits_nonneg (tailDigits digits)
      have upper := ofDigits_le_one (tailDigits digits)
      grind
    exact deleted.mp gap ((stageDigits _ _).mpr ⟨digits, value, fun i bound => by
      interval_cases i <;> assumption⟩)
  intro forced
  apply deleted.mpr
  intro survived
  obtain ⟨digits, value, valid⟩ := (stageDigits _ _).mp survived
  exact valid 1 (by decide) (forced digits value)
abbrev SecondGapsForceSecondOne := p297_l48

theorem p297_l59 (x : ℝ) (n : ℕ) :
    x ∈ preCantorSet n ↔ ∃ digits : Ternary, ofDigits digits = x ∧ ∀ i < n, digits i ≠ 1 :=
  stageDigits n x
abbrev CantorStagesByFiniteDigitPrefixes := p297_l59

def averageDigits (a b : Ternary) : Ternary := fun i => if a i = b i then a i else 1

theorem p297_l63 {a b : Ternary} (first : ∀ i, a i ≠ 1) (second : ∀ i, b i ≠ 1) :
    ofDigits (averageDigits a b) = (ofDigits a + ofDigits b)/2 ∧
    ∀ i, 2 * (averageDigits a b i).val = (a i).val + (b i).val := by
  have digit (i : ℕ) : 2 * (averageDigits a b i).val = (a i).val + (b i).val := by
    have left := first i
    have right := second i
    unfold averageDigits
    split <;> omega
  refine ⟨?_, digit⟩
  have seriesA : HasSum (ofDigitsTerm a) (ofDigits a) := summable_ofDigitsTerm.hasSum
  have seriesB : HasSum (ofDigitsTerm b) (ofDigits b) := summable_ofDigitsTerm.hasSum
  have terms : ofDigitsTerm (averageDigits a b) = fun i => (ofDigitsTerm a i + ofDigitsTerm b i)/2 := by
    funext i
    have equality : 2 * ((averageDigits a b i).val : ℝ) = (a i).val + ((b i).val : ℝ) := by
      exact_mod_cast digit i
    unfold ofDigitsTerm
    rw [← add_mul, ← equality]
    ring
  unfold ofDigits
  rw [terms]
  exact ((seriesA.add seriesB).div_const 2).tsum_eq
abbrev DigitwiseCantorMidpointExpansion := @p297_l63

theorem p297_l69 {a b : Ternary} (different : ofDigits a ≠ ofDigits b) :
    ∃ s, (∀ i < s, a i = b i) ∧ a s ≠ b s ∧ averageDigits a b s = 1 := by
  have differs := Function.ne_iff.mp (show a ≠ b from fun same => different (congrArg ofDigits same))
  have first := Nat.find_spec differs
  exact ⟨Nat.find differs, fun i earlier => not_not.mp (Nat.find_min differs earlier),
    first, if_neg first⟩
abbrev FirstDifferingDigitsProduceOne := @p297_l69

private theorem extremes (a : Ternary) :
    (ofDigits a = 0 ↔ ∀ i, a i = 0) ∧ (ofDigits a = 1 ↔ ∀ i, a i = 2) := by
  have endpoint (b : Ternary) :
      (ofDigits b = 0 → b 0 = 0 ∧ ofDigits (tailDigits b) = 0) ∧
      (ofDigits b = 1 → b 0 = 2 ∧ ofDigits (tailDigits b) = 1) := by
    have low := ofDigits_nonneg (tailDigits b)
    have high := ofDigits_le_one (tailDigits b)
    rw [valueStep b]
    have choices : b 0 = 0 ∨ b 0 = 1 ∨ b 0 = 2 := by omega
    rcases choices with value | value | value <;> rw [value] <;> norm_num <;> grind
  refine ⟨⟨fun zero i => ?_, fun zeros => ?_⟩, ⟨fun one i => ?_, fun twos => ?_⟩⟩
  · induction i generalizing a with
    | zero => exact ((endpoint a).1 zero).1
    | succ i previous => exact previous (tailDigits a) ((endpoint a).1 zero).2
  · rw [show a = fun _ => 0 from funext zeros]
    simp [ofDigits, ofDigitsTerm]
  · induction i generalizing a with
    | zero => exact ((endpoint a).2 one).1
    | succ i previous => exact previous (tailDigits a) ((endpoint a).2 one).2
  · rw [show a = fun _ => Fin.last 2 from funext twos]
    exact ofDigits_const_last_eq_one 2

theorem p297_l71 (a : Ternary) (s : ℕ) (earlier : ∀ i < s, a i ≠ 1) (one : a s = 1) :
    ofDigits a ∈ cantorSet ↔ (∀ i, a (i+s+1) = 0) ∨ (∀ i, a (i+s+1) = 2) := by
  induction s generalizing a with
  | zero =>
    have lower := ofDigits_nonneg (tailDigits a)
    have upper := ofDigits_le_one (tailDigits a)
    have reduce : ofDigits a = (1 + ofDigits (tailDigits a))/3 := by
      rw [valueStep a, one]; norm_num
    change ofDigits a ∈ cantorSet ↔ (∀ i, tailDigits a i = 0) ∨ (∀ i, tailDigits a i = 2)
    rw [← (extremes _).1, ← (extremes _).2, reduce]
    constructor
    · intro member; have gap := splitGap member; grind
    rintro (zero | full)
    · rw [zero]
      simpa using branchMember oneInCantor (d := 0) (Or.inl rfl)
    · rw [full]
      norm_num
      have edge := branchMember zero_mem_cantorSet (d := 2) (Or.inr rfl)
      norm_num at edge
      exact edge
  | succ s smaller =>
    have first : (a 0).val = 0 ∨ (a 0).val = 2 := by
      have allowed := earlier 0 (Nat.succ_pos _)
      omega
    have strip : ofDigits a ∈ cantorSet ↔ ofDigits (tailDigits a) ∈ cantorSet := by
      rw [valueStep a]
      exact ⟨removeBranch first ⟨ofDigits_nonneg _, ofDigits_le_one _⟩, fun h => branchMember h first⟩
    rw [strip]
    exact smaller (tailDigits a) (fun i before => earlier (i+1) (by omega)) one
abbrev FirstOneRequiresConstantExtremeTail := p297_l71

theorem p297_l72 {a b : Ternary} (first : ∀ i, a i ≠ 1) (second : ∀ i, b i ≠ 1)
    {s : ℕ} (equalBefore : ∀ i < s, a i = b i) (different : a s ≠ b s) :
    (ofDigits a + ofDigits b)/2 ∈ cantorSet ↔
      (∀ i, a (i+s+1) = 0 ∧ b (i+s+1) = 0) ∨
      (∀ i, a (i+s+1) = 2 ∧ b (i+s+1) = 2) := by
  have earlier (i : ℕ) (before : i < s) : averageDigits a b i ≠ 1 := by
    rw [averageDigits, if_pos (equalBefore i before)]
    exact first i
  have middle : averageDigits a b s = 1 := if_neg different
  rw [← (p297_l63 first second).1, p297_l71 _ s earlier middle]
  apply or_congr <;> apply forall_congr' <;> intro i <;>
    unfold averageDigits <;> split <;> omega
abbrev CantorMidpointRequiresMatchingExtremeTails := @p297_l72

def terminalExpansion (x : ℝ) :=
  ∃ (digits : Ternary) (last : ℕ), ofDigits digits = x ∧
    (∀ i < last, digits i ≠ 1) ∧ digits last ≠ 0 ∧ (∀ i, digits (i+last+1) = 0)

private theorem terminateAtOne (a : Ternary) (s : ℕ) (earlier : ∀ i < s, a i ≠ 1)
    (one : a s = 1) (member : ofDigits a ∈ cantorSet) : terminalExpansion (ofDigits a) := by
  induction s generalizing a with
  | zero =>
    rcases (p297_l71 a 0 earlier one).mp member with zeros | twos
    · exact ⟨a, 0, rfl, earlier, by simp [one], zeros⟩
    have full : ofDigits (tailDigits a) = 1 := (extremes _).2.mpr twos
    have zero : ofDigits (fun _ => (0 : Fin 3)) = 0 := by simp [ofDigits, ofDigitsTerm]
    refine ⟨prepend 2 (fun _ => 0), 0, ?_, by simp, by decide, fun _ => rfl⟩
    rw [prependValue, valueStep a, one, full, zero]
    norm_num
  | succ s smaller =>
    have choices : (a 0).val = 0 ∨ (a 0).val = 2 := by
      have allowed := earlier 0 (Nat.succ_pos _)
      omega
    rw [valueStep a] at member
    obtain ⟨digits, last, equal, valid, finalDigit, zeros⟩ := smaller (tailDigits a)
      (fun i before => earlier (i+1) (by omega)) one
      (removeBranch choices ⟨ofDigits_nonneg _, ofDigits_le_one _⟩ member)
    refine ⟨prepend (a 0) digits, last+1, ?_, ?_, finalDigit, zeros⟩
    · rw [prependValue, equal, valueStep a]; norm_num
    rintro (_ | i) before
    · exact earlier _ (Nat.succ_pos _)
    · exact valid i (by omega)

theorem p297_l74 {a b : Ternary} (first : ∀ i, a i ≠ 1) (second : ∀ i, b i ≠ 1)
    (different : ofDigits a ≠ ofDigits b) :
    (ofDigits a + ofDigits b)/2 ∈ cantorSet ↔ terminalExpansion ((ofDigits a + ofDigits b)/2) := by
  rw [← (p297_l63 first second).1]
  constructor
  · intro member
    obtain ⟨s, equal, _, one⟩ := p297_l69 different
    exact terminateAtOne _ s (fun i before => by
      rw [averageDigits, if_pos (equal i before)]; exact first i) one member
  rintro ⟨digits, last, value, earlier, nonzero, zeros⟩
  rw [← value]
  by_cases one : digits last = 1
  · exact (p297_l71 _ _ earlier one).mpr (Or.inl zeros)
  apply ofDigits_zero_two_sequence_mem_cantorSet
  intro i
  rcases lt_trichotomy i last with before | same | after
  · exact earlier i before
  · exact same.symm ▸ one
  rw [show i = (i-last-1)+last+1 by omega, zeros]
  decide
abbrev CantorMidpointHasCleanTerminatingExpansion := @p297_l74

end OSearcoid.MetricSpaces.Chapter03
