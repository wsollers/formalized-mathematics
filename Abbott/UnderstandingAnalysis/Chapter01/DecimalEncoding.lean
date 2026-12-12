import Abbott.UnderstandingAnalysis.Chapter01.Cardinality
import Mathlib.Analysis.Real.OfDigits

namespace Abbott.UnderstandingAnalysis.Chapter01

/-- Put a zero before every decimal digit, preventing trailing-nine ambiguity. -/
def SeparatedDecimalDigits (d : ℕ → Fin 10) (n : ℕ) : Fin 100 :=
  ⟨(d n).val, (d n).isLt.trans (by decide)⟩
noncomputable def SeparatedDecimalValue (d : ℕ → Fin 10) : ℝ :=
  Real.ofDigits (SeparatedDecimalDigits d)

theorem SeparatedDecimalRecurrence (d : ℕ → Fin 10) :
    SeparatedDecimalValue d = (d 0).val / 100 +
      SeparatedDecimalValue (fun i => d (i+1)) / 100 := by
  have he := Real.ofDigits_eq_sum_add_ofDigits (SeparatedDecimalDigits d) 1
  convert he using 1 <;>
    norm_num [SeparatedDecimalValue, Real.ofDigitsTerm, SeparatedDecimalDigits,
      div_eq_mul_inv, mul_comm]
  rfl

theorem SeparatedDecimalValueBounds (d : ℕ → Fin 10) :
    0 ≤ SeparatedDecimalValue d ∧ SeparatedDecimalValue d ≤ 1/10 := by
  refine ⟨Real.ofDigits_nonneg _, ?_⟩
  have he := SeparatedDecimalRecurrence d
  have ht : SeparatedDecimalValue (fun i => d (i+1)) ≤ 1 := Real.ofDigits_le_one _
  have hd : ((d 0).val : ℝ) ≤ 9 := by
    exact_mod_cast (show (d 0).val ≤ 9 by have := (d 0).isLt; omega)
  linarith

theorem SeparatedDecimalValueInjective : Function.Injective SeparatedDecimalValue := by
  intro d e he
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hd := Real.ofDigits_eq_sum_add_ofDigits (SeparatedDecimalDigits d) n
    have he' := Real.ofDigits_eq_sum_add_ofDigits (SeparatedDecimalDigits e) n
    norm_num only [Nat.cast_ofNat] at hd he'
    have hs : (∑ i ∈ Finset.range n, Real.ofDigitsTerm (SeparatedDecimalDigits d) i) =
        ∑ i ∈ Finset.range n, Real.ofDigitsTerm (SeparatedDecimalDigits e) i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [Real.ofDigitsTerm, SeparatedDecimalDigits, ih i (Finset.mem_range.mp hi)]
    have ht : SeparatedDecimalValue (fun i => d (i+n)) =
        SeparatedDecimalValue (fun i => e (i+n)) := by
      change Real.ofDigits (fun i => SeparatedDecimalDigits d (i+n)) =
        Real.ofDigits (fun i => SeparatedDecimalDigits e (i+n))
      have hp : ((100 : ℝ)^n)⁻¹ ≠ 0 := by positivity
      apply mul_left_cancel₀ hp
      rw [← add_left_cancel_iff (a := ∑ i ∈ Finset.range n,
        Real.ofDigitsTerm (SeparatedDecimalDigits d) i), ← hd, hs, ← he']
      exact he
    have h1 := SeparatedDecimalRecurrence (fun i => d (i+n))
    have h2 := SeparatedDecimalRecurrence (fun i => e (i+n))
    have bd := SeparatedDecimalValueBounds (fun i => d (i+1+n))
    have be := SeparatedDecimalValueBounds (fun i => e (i+1+n))
    simp only [Nat.zero_add] at h1 h2
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with h | h
    · have h' : ((d n).val : ℝ) + 1 ≤ ((e n).val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
      linarith
    · have h' : ((e n).val : ℝ) + 1 ≤ ((d n).val : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt h)
      linarith

noncomputable def SquareDecimalDigits
    (p : Set.Ioo (0 : ℝ) 1 × Set.Ioo (0 : ℝ) 1) (n : ℕ) : Fin 10 :=
  if n % 2 = 0 then Real.digits p.1.val 10 (n/2) else Real.digits p.2.val 10 (n/2)

theorem SquareDecimalDigitsInjective : Function.Injective SquareDecimalDigits := by
  intro p q h
  have hx : Real.digits p.1.val 10 = Real.digits q.1.val 10 := by
    funext n
    have he := congrFun h (2*n)
    simpa [SquareDecimalDigits] using he
  have hy : Real.digits p.2.val 10 = Real.digits q.2.val 10 := by
    funext n
    have he := congrFun h (2*n+1)
    simpa [SquareDecimalDigits, Nat.add_div] using he
  apply Prod.ext <;> apply Subtype.ext
  · have he := congrArg Real.ofDigits hx
    simpa only [Real.ofDigits_digits (by decide : 1 < 10)
      ⟨p.1.property.1.le, p.1.property.2⟩,
      Real.ofDigits_digits (by decide : 1 < 10) ⟨q.1.property.1.le, q.1.property.2⟩] using he
  · have he := congrArg Real.ofDigits hy
    simpa only [Real.ofDigits_digits (by decide : 1 < 10)
      ⟨p.2.property.1.le, p.2.property.2⟩,
      Real.ofDigits_digits (by decide : 1 < 10) ⟨q.2.property.1.le, q.2.property.2⟩] using he

noncomputable def SquareToIntervalDecimal
    (p : Set.Ioo (0 : ℝ) 1 × Set.Ioo (0 : ℝ) 1) : Set.Ioo (0 : ℝ) 1 :=
  ⟨(1 + SeparatedDecimalValue (SquareDecimalDigits p))/2, by
    have hb := SeparatedDecimalValueBounds (SquareDecimalDigits p)
    constructor <;> linarith [hb.1, hb.2]⟩

theorem exercise_1_5_7_b : Function.Injective SquareToIntervalDecimal ∧
    ¬ Function.Surjective SquareToIntervalDecimal := by
  constructor
  · intro p q h
    have he := congrArg Subtype.val h
    apply SquareDecimalDigitsInjective
    apply SeparatedDecimalValueInjective
    change (1 + SeparatedDecimalValue (SquareDecimalDigits p))/2 =
      (1 + SeparatedDecimalValue (SquareDecimalDigits q))/2 at he
    linarith
  · intro h
    obtain ⟨p, hp⟩ := h ⟨1/4, by constructor <;> norm_num⟩
    have he := congrArg Subtype.val hp
    have hb := (SeparatedDecimalValueBounds (SquareDecimalDigits p)).1
    change (1 + SeparatedDecimalValue (SquareDecimalDigits p))/2 = 1/4 at he
    linarith
abbrev DecimalInjectionFromSquareIsNotOnto := exercise_1_5_7_b

theorem theorem_P044L017 :
    Nonempty (Set.Ioo (0 : ℝ) 1 ≃ (Set.Ioo (0 : ℝ) 1 × Set.Ioo (0 : ℝ) 1)) := by
  exact Function.Embedding.antisymm
    ⟨fun x => (x,x), fun _ _ h => congrArg Prod.fst h⟩
    ⟨SquareToIntervalDecimal, exercise_1_5_7_b.1⟩
abbrev UnitIntervalAndSquareEquinumerous := theorem_P044L017

end Abbott.UnderstandingAnalysis.Chapter01
