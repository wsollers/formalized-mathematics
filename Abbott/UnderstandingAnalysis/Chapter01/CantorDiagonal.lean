import Abbott.UnderstandingAnalysis.Chapter01.DecimalEncoding

namespace Abbott.UnderstandingAnalysis.Chapter01

theorem DecimalRecurrence (d : ℕ → Fin 10) :
    Real.ofDigits d = (d 0).val / 10 + Real.ofDigits (fun i => d (i+1)) / 10 := by
  have he := Real.ofDigits_eq_sum_add_ofDigits d 1
  convert he using 1
  norm_num [Real.ofDigitsTerm, div_eq_mul_inv, mul_comm]

theorem TwoThreeDecimalBounds (d : ℕ → Fin 10) (hd : ∀ n, d n = 2 ∨ d n = 3) :
    (1/5 : ℝ) ≤ Real.ofDigits d ∧ Real.ofDigits d ≤ 2/5 := by
  have he := DecimalRecurrence d
  have h0 := Real.ofDigits_nonneg (fun i => d (i+1))
  have h1 := Real.ofDigits_le_one (fun i => d (i+1))
  rcases hd 0 with h | h <;> rw [h] at he <;> norm_num at he <;>
    constructor <;> linarith

theorem TwoThreeDecimalUnique (d e : ℕ → Fin 10) (hd : ∀ n, d n = 2 ∨ d n = 3)
    (he : Real.ofDigits d = Real.ofDigits e) : d = e := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h1 := Real.ofDigits_eq_sum_add_ofDigits d n
    have h2 := Real.ofDigits_eq_sum_add_ofDigits e n
    norm_num only [Nat.cast_ofNat] at h1 h2
    have hs : (∑ i ∈ Finset.range n, Real.ofDigitsTerm d i) =
        ∑ i ∈ Finset.range n, Real.ofDigitsTerm e i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Real.ofDigitsTerm, ih i (Finset.mem_range.mp hi)]
    have ht : Real.ofDigits (fun i => d (i+n)) = Real.ofDigits (fun i => e (i+n)) := by
      have hp : ((10:ℝ)^n)⁻¹ ≠ 0 := by positivity
      apply mul_left_cancel₀ hp
      rw [← add_left_cancel_iff (a := ∑ i ∈ Finset.range n, Real.ofDigitsTerm d i),
        ← h1, hs, ← h2]
      exact he
    have h3 := DecimalRecurrence (fun i => d (i+n))
    have h4 := DecimalRecurrence (fun i => e (i+n))
    have bd := TwoThreeDecimalBounds (fun i => d (i+1+n)) (fun i => hd (i+1+n))
    have be0 := Real.ofDigits_nonneg (fun i => e (i+1+n))
    have be1 := Real.ofDigits_le_one (fun i => e (i+1+n))
    simp only [Nat.zero_add] at h3 h4
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have h' : ((d n).val : ℝ) + 1 ≤ ((e n).val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      linarith [bd.1,bd.2]
    · have h' : ((e n).val : ℝ) + 1 ≤ ((d n).val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      linarith [bd.1,bd.2]

noncomputable def definition_P046L169 (f : ℕ+ → Set.Ioo (0 : ℝ) 1) (n : ℕ) : Fin 10 :=
  if Real.digits (f n.succPNat).val 10 n = 2 then 3 else 2
noncomputable abbrev CantorDiagonalDigits := definition_P046L169

noncomputable def CantorDiagonalReal (f : ℕ+ → Set.Ioo (0 : ℝ) 1) : ℝ :=
  Real.ofDigits (CantorDiagonalDigits f)

theorem CantorDiagonalDigitBounds (f : ℕ+ → Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    CantorDiagonalDigits f n = 2 ∨ CantorDiagonalDigits f n = 3 := by
  simp only [CantorDiagonalDigits,definition_P046L169]
  split_ifs <;> simp

theorem theorem_P046L170 (f : ℕ+ → Set.Ioo (0 : ℝ) 1) :
    CantorDiagonalReal f ∈ Set.Ioo (0 : ℝ) 1 := by
  have hb := TwoThreeDecimalBounds (CantorDiagonalDigits f) (CantorDiagonalDigitBounds f)
  change 0 < Real.ofDigits (CantorDiagonalDigits f) ∧ Real.ofDigits (CantorDiagonalDigits f) < 1
  constructor <;> linarith [hb.1,hb.2]
abbrev DiagonalRealLiesInOpenUnitInterval := theorem_P046L170

theorem exercise_1_6_2_b (f : ℕ+ → Set.Ioo (0 : ℝ) 1) (n : ℕ+) :
    CantorDiagonalReal f ≠ (f n).val := by
  intro he
  have hx := Real.ofDigits_digits (by decide : 1 < 10) ⟨(f n).property.1.le,(f n).property.2⟩
  have hu := TwoThreeDecimalUnique (CantorDiagonalDigits f) (Real.digits (f n).val 10)
    (CantorDiagonalDigitBounds f) (he.trans hx.symm)
  have h := congrFun hu n.natPred
  simp only [CantorDiagonalDigits, definition_P046L169, PNat.succPNat_natPred] at h
  split_ifs at h with hn
  · rw [hn] at h
    exact (by decide : (3 : Fin 10) ≠ 2) h
  · exact hn h.symm
abbrev DiagonalRealDiffersFromEveryListedReal := exercise_1_6_2_b

theorem exercise_1_6_2_a (f : ℕ+ → Set.Ioo (0 : ℝ) 1) :
    CantorDiagonalReal f ≠ (f 1).val := exercise_1_6_2_b f 1
abbrev DiagonalRealDiffersFromFirstListedReal := exercise_1_6_2_a

theorem exercise_1_6_2_c (f : ℕ+ → Set.Ioo (0 : ℝ) 1) : ¬ Function.Surjective f := by
  intro hf
  obtain ⟨n, hn⟩ := hf ⟨CantorDiagonalReal f, theorem_P046L170 f⟩
  exact exercise_1_6_2_b f n (congrArg Subtype.val hn).symm
abbrev DiagonalConstructionRefutesSurjectiveList := exercise_1_6_2_c

theorem theorem_1_6_1 : ¬ (Set.Ioo (0 : ℝ) 1).Countable := by
  intro hc
  have hi : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
  obtain ⟨e⟩ := (AbbottCountableBridge _).2 ⟨hc,hi.to_subtype⟩
  exact exercise_1_6_2_c e e.surjective
abbrev OpenUnitIntervalUncountableByDiagonalization := theorem_1_6_1

theorem exercise_1_6_1 : ¬ (Set.Ioo (0 : ℝ) 1).Countable ↔ ¬ Countable ℝ := by
  obtain ⟨e⟩ := theorem_P039L092 0 1 (by norm_num)
  exact not_congr e.countable_iff
abbrev IntervalUncountabilityEquivalentToRealUncountability := exercise_1_6_1

theorem exercise_1_6_3_a (f : ℕ+ → Set.Ioo (0 : ℝ) 1)
    (hcover : ∀ q : ℚ, (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 → ∃ n, (f n).val = (q : ℝ)) :
    Irrational (CantorDiagonalReal f) := by
  intro hq
  obtain ⟨q, hq⟩ := hq
  have hm : (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := hq.symm ▸ theorem_P046L170 f
  obtain ⟨n,hn⟩ := hcover q hm
  exact exercise_1_6_2_b f n (hq.symm.trans hn.symm)
abbrev DiagonalAgainstRationalsProducesIrrational := exercise_1_6_3_a

theorem exercise_1_6_3_b (d e : ℕ → Fin 10) (hd : ∀ n, d n = 2 ∨ d n = 3) :
    Real.ofDigits d = Real.ofDigits e ↔ d = e :=
  ⟨TwoThreeDecimalUnique d e hd, fun h => congrArg Real.ofDigits h⟩
abbrev TwoThreeDecimalHasNoAlternativeExpansion := exercise_1_6_3_b

end Abbott.UnderstandingAnalysis.Chapter01
