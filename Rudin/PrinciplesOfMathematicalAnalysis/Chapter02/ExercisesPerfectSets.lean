import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.Exercises01
import Mathlib.MeasureTheory.Group.Measure

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
open Filter Topology
open scoped ENNReal
noncomputable section

def exercise_2_17_digits (s : ℕ → Bool) : ℕ → Fin 10 := fun n => if s n then 7 else 4
abbrev FourSevenDigitsFromBinarySequence := @exercise_2_17_digits

def exercise_2_17_value (s : ℕ → Bool) : ℝ := Real.ofDigits (exercise_2_17_digits s)
abbrev FourSevenDecimalValue := @exercise_2_17_value

def exercise_2_17_set : Set ℝ := Set.range exercise_2_17_value
abbrev DecimalFourSevenSet := @exercise_2_17_set

theorem exercise_2_17_representation : exercise_2_17_set =
    {x : ℝ | ∃ d : ℕ → Fin 10, (∀ n, d n = 4 ∨ d n = 7) ∧ Real.ofDigits d = x} := by
  classical
  ext x
  constructor
  · rintro ⟨s,rfl⟩
    refine ⟨exercise_2_17_digits s,?_,rfl⟩
    intro n; simp only [exercise_2_17_digits]; split_ifs <;> simp
  · rintro ⟨d,hd,rfl⟩
    refine ⟨fun n => decide (d n=7),?_⟩
    apply congrArg Real.ofDigits
    funext n
    rcases hd n with h | h <;> simp [exercise_2_17_digits,h]
abbrev BinaryImageIsExactlyFourSevenDecimalExpansions := @exercise_2_17_representation

theorem helper_four_seven_continuous : Continuous exercise_2_17_value := by
  apply Real.continuous_ofDigits.comp
  apply continuous_pi
  intro n
  exact (continuous_of_discreteTopology : Continuous (fun b : Bool => if b then (7:Fin 10) else 4)).comp
    (continuous_apply n)
abbrev FourSevenDecimalMapIsContinuous := @helper_four_seven_continuous

theorem helper_four_seven_injective : Function.Injective exercise_2_17_value := by
  classical
  intro s t he
  by_contra hst
  have hd : ∃ n, s n ≠ t n := Function.ne_iff.mp hst
  let n := Nat.find hd
  have hn : s n ≠ t n := Nat.find_spec hd
  have hp : ∀ i < n, exercise_2_17_digits s i = exercise_2_17_digits t i := by
    intro i hi
    have heq : s i=t i := not_not.mp (Nat.find_min hd hi)
    simp only [exercise_2_17_digits,heq]
  have hsum : (∑ i ∈ Finset.range n, Real.ofDigitsTerm (exercise_2_17_digits s) i) =
      ∑ i ∈ Finset.range n, Real.ofDigitsTerm (exercise_2_17_digits t) i := by
    apply Finset.sum_congr rfl
    intro i hi; simp only [Real.ofDigitsTerm,hp i (Finset.mem_range.mp hi)]
  change Real.ofDigits (exercise_2_17_digits s) = Real.ofDigits (exercise_2_17_digits t) at he
  rw [Real.ofDigits_eq_sum_add_ofDigits (exercise_2_17_digits s) (n+1),
    Real.ofDigits_eq_sum_add_ofDigits (exercise_2_17_digits t) (n+1),
    Finset.sum_range_succ,Finset.sum_range_succ,hsum] at he
  let a := Real.ofDigits (fun i => exercise_2_17_digits s (i+(n+1)))
  let b := Real.ofDigits (fun i => exercise_2_17_digits t (i+(n+1)))
  have hcoef : ((exercise_2_17_digits s n : Fin 10):ℝ)+a =
      ((exercise_2_17_digits t n : Fin 10):ℝ)+b := by
    apply mul_left_cancel₀ (show ((10:ℝ)^(n+1))⁻¹ ≠ 0 by positivity)
    dsimp [Real.ofDigitsTerm] at he
    dsimp [a,b]
    nlinarith [he]
  have ha0 : 0 ≤ a := Real.ofDigits_nonneg _
  have hb0 : 0 ≤ b := Real.ofDigits_nonneg _
  have ha1 : a ≤ 1 := Real.ofDigits_le_one _
  have hb1 : b ≤ 1 := Real.ofDigits_le_one _
  cases hs : s n <;> cases ht : t n <;>
    simp [hs,ht] at hn <;> norm_num [exercise_2_17_digits,hs,ht] at hcoef <;> linarith
abbrev FourSevenDecimalMapIsInjective := @helper_four_seven_injective

theorem helper_four_seven_positive (s : ℕ → Bool) : (0:ℝ) < exercise_2_17_value s := by
  have h := Real.ofDigits_eq_sum_add_ofDigits (exercise_2_17_digits s) 1
  have ht := Real.ofDigits_nonneg (fun i => exercise_2_17_digits s (i+1))
  dsimp [exercise_2_17_digits] at ht
  change 0 < Real.ofDigits (exercise_2_17_digits s)
  cases hs : s 0 <;> norm_num [Real.ofDigitsTerm,exercise_2_17_digits,hs] at h <;> linarith
abbrev FourSevenDecimalValuesArePositive := @helper_four_seven_positive

theorem exercise_2_17 : definition_2_4_uncountable exercise_2_17_set ∧
    exercise_2_17_set ⊆ Set.Icc (0:ℝ) 1 ∧
    ¬ definition_2_18j ((Subtype.val : Set.Icc (0:ℝ) 1 → ℝ) ⁻¹' exercise_2_17_set) ∧
    definition_2_32 exercise_2_17_set ∧ definition_2_18h exercise_2_17_set := by
  have hc : IsCompact exercise_2_17_set := isCompact_range helper_four_seven_continuous
  have hn : (0:ℝ) ∉ exercise_2_17_set := by
    rintro ⟨s,hs⟩; have hp := helper_four_seven_positive s; linarith
  refine ⟨?_,?_,?_,(helper_compact_iff _).mpr hc,?_⟩
  · apply (helper_uncountable_iff _).mpr
    intro h
    letI := h
    have hinj : Function.Injective (fun s => (⟨exercise_2_17_value s,Set.mem_range_self s⟩ : exercise_2_17_set)) :=
      fun s t he => helper_four_seven_injective (congrArg Subtype.val he)
    exact ((helper_uncountable_iff _).mp theorem_2_14) hinj.countable
  · rintro x ⟨s,rfl⟩; exact ⟨Real.ofDigits_nonneg _,Real.ofDigits_le_one _⟩
  · intro hd
    have he := ((helper_dense_iff _).mp hd).closure_eq
    have hclosed : IsClosed ((Subtype.val : Set.Icc (0:ℝ) 1 → ℝ) ⁻¹' exercise_2_17_set) :=
      hc.isClosed.preimage continuous_subtype_val
    rw [hclosed.closure_eq] at he
    have hz : (⟨0,by norm_num⟩ : Set.Icc (0:ℝ) 1) ∈
        (Subtype.val : Set.Icc (0:ℝ) 1 → ℝ) ⁻¹' exercise_2_17_set := by rw [he]; trivial
    exact hn hz
  · apply (helper_perfect_iff _).mpr
    refine ⟨hc.isClosed,?_⟩
    rintro x ⟨s,rfl⟩
    have hp := (helper_binary_sequences_preperfect s (Set.mem_univ _)).map
      helper_four_seven_continuous.continuousAt helper_four_seven_injective
    simpa only [Filter.map_principal,Set.image_univ,exercise_2_17_set] using hp
abbrev DecimalFourSevenSetProperties := @exercise_2_17

theorem helper_volume_reflected_cantor (q : ℝ) :
    MeasureTheory.volume ((fun x : ℝ => q-x) '' definition_2_44) = 0 := by
  have he : (fun x : ℝ => q-x) '' definition_2_44 =
      (fun x : ℝ => -1*x) ⁻¹' ((fun x : ℝ => q+x) ⁻¹' definition_2_44) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change q+ -1*(q-y) ∈ definition_2_44
      convert hy using 1 <;> ring
    · intro hx
      refine ⟨q-x,?_,by ring⟩
      simpa [sub_eq_add_neg] using hx
  rw [he,Real.volume_preimage_mul_left (by norm_num : (-1:ℝ) ≠ 0),
    MeasureTheory.measure_preimage_add,cantor_measure_zero,mul_zero]
abbrev ReflectedTranslatedCantorSetHasMeasureZero := @helper_volume_reflected_cantor

theorem exercise_2_18 : ∃ P : Set ℝ, P.Nonempty ∧ definition_2_18h P ∧
    ∀ q : ℚ, (q:ℝ) ∉ P := by
  let B : Set ℝ := ⋃ q : ℚ, (fun x : ℝ => (q:ℝ)-x) '' definition_2_44
  have hz : MeasureTheory.volume B = 0 := MeasureTheory.measure_iUnion_null
    (fun q => helper_volume_reflected_cantor (q:ℝ))
  have hne : B ≠ Set.univ := by
    intro he; rw [he] at hz; simpa using hz
  have hex : ∃ t, t ∉ B := by
    by_contra! h
    exact hne (Set.eq_univ_of_forall h)
  obtain ⟨t,ht⟩ := hex
  let P : Set ℝ := (fun x : ℝ => t+x) '' definition_2_44
  have hc : IsCompact P := ((helper_compact_iff _).mp cantor_compact).image (continuous_const.add continuous_id)
  have hf : Continuous (fun x : ℝ => t+x) := continuous_const.add continuous_id
  refine ⟨P,cantor_nonempty.image _,(helper_perfect_iff _).mpr ⟨hc.isClosed,?_⟩,?_⟩
  · rintro y ⟨x,hx,rfl⟩
    have hp := (((helper_perfect_iff _).mp cantor_perfect).acc x hx).map hf.continuousAt
      (add_right_injective t)
    simpa only [Filter.map_principal] using hp
  · intro q hq
    obtain ⟨x,hx,he⟩ := hq
    apply ht
    exact Set.mem_iUnion.mpr ⟨q,x,hx,by linarith⟩
abbrev PerfectRealSetAvoidingEveryRational := @exercise_2_18

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
