import Bruckner.ElementaryRealAnalysis.Chapter05.DigitIVPConstruction
import Bruckner.ElementaryRealAnalysis.Chapter05.IntermediateValues
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Dynamics.FixedPoints.Defs

/-! §5.4.1, Exercise 5.4.6 (PDF 330–331). The printed bound in (a) is
valid but not tight. In (d) one must lower the right endpoint to nine.
The intermediate value conclusion survives this correction. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Filter Set
open scoped Classical Real

noncomputable section

private theorem digitMean_bound (x : ℝ) : DigitMeanUpperLimit x ∈ Icc 0 9 := by
  let u (i : ℕ) : ℝ := (Real.digits x 10 i).val
  obtain ⟨h₁, h₂, h₃⟩ := Chapter02.exercise_2_13_17 u
  have hl := (Chapter02.ExtremeLimits.le_lower (x := u) (r := 0)
    (Eventually.of_forall fun i => Nat.cast_nonneg (Real.digits x 10 i).val)).trans (h₁.trans h₂)
  have hu : Chapter02.seqUpper (Chapter02.termMeans u) ≤ ((9 : ℝ) : EReal) := by
    refine h₃.trans (Chapter02.ExtremeLimits.upper_le (x := u) (r := 9) ?_)
    refine Eventually.of_forall fun i => ?_
    change ((Real.digits x 10 i).val : ℝ) ≤ 9
    exact_mod_cast Nat.le_of_lt_succ (Real.digits x 10 i).isLt
  have hbot := ((EReal.bot_lt_coe 0).trans_le hl).ne'
  have htop := (hu.trans_lt (EReal.coe_lt_top 9)).ne
  change (Chapter02.seqUpper (Chapter02.termMeans u)).toReal ∈ Icc 0 9
  constructor
  · simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal hl (EReal.coe_ne_bot _) htop
  · simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal hu hbot (EReal.coe_ne_top _)

theorem exercise_5_4_6_a : MapsTo DigitMeanUpperLimit (Ioo 0 1) (Icc 0 10) := by
  intro x _
  exact ⟨(digitMean_bound x).1, (digitMean_bound x).2.trans (by norm_num)⟩

abbrev DigitMeansRespectPrintedBound := exercise_5_4_6_a

private theorem pi_in_digit_range : π ∈ Icc (0 : ℝ) 9 :=
  ⟨Real.pi_pos.le, Real.pi_lt_four.le.trans (by norm_num)⟩

theorem exercise_5_4_6_b : ∃ x ∈ Ioo 0 1, DigitMeanUpperLimit x = π :=
  DigitIVP.prescribe zero_lt_one Set.Subset.rfl pi_in_digit_range

abbrev DecimalWithMeanPi := exercise_5_4_6_b

theorem exercise_5_4_6_c : ∃ x ∈ Ioo (0.01 : ℝ) 0.02, DigitMeanUpperLimit x = π :=
  DigitIVP.prescribe (by norm_num) (Ioo_subset_Ioo (by norm_num) (by norm_num)) pi_in_digit_range

abbrev DecimalWithMeanPiInSecondHundredth := exercise_5_4_6_c

theorem exercise_5_4_6_d_counterexample :
    (1 / 4 : ℝ) < 3 / 4 ∧ Ioo (1 / 4 : ℝ) (3 / 4) ⊆ Ioo 0 1 ∧
      (10 : ℝ) ∈ Icc 0 10 ∧ ¬ ∃ x ∈ Ioo (1 / 4 : ℝ) (3 / 4), DigitMeanUpperLimit x = 10 := by
  refine ⟨by norm_num, Ioo_subset_Ioo (by norm_num) (by norm_num), by norm_num [mem_Icc], ?_⟩
  rintro ⟨x, _, hx⟩
  linarith [(digitMean_bound x).2]

abbrev TenIsNotADigitMeanUpperLimit := exercise_5_4_6_d_counterexample

theorem exercise_5_4_6_d_corrected {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ Ioo 0 1) :
    DigitMeanUpperLimit '' Ioo a b = Icc 0 9 := by
  refine Set.ext fun d => ⟨?_, DigitIVP.prescribe hab hsub⟩
  rintro ⟨x, _, rfl⟩
  exact digitMean_bound x

abbrev ExactDigitMeanRangeOnEveryInterval := @exercise_5_4_6_d_corrected

theorem exercise_5_4_6_d_ivp : IntermediateValueOn DigitMeanUpperLimit (Ioo 0 1) := by
  intro a ha b hb hab d hd
  change d ∈ DigitMeanUpperLimit '' Ioo a b
  rw [exercise_5_4_6_d_corrected hab (Ioo_subset_Ioo ha.1.le hb.2.le)]
  exact Ioo_subset_Icc_self (uIoo_subset_Ioo (digitMean_bound a) (digitMean_bound b) hd)

abbrev DigitMeanHasIntermediateValues := exercise_5_4_6_d_ivp

abbrev exercise_5_4_6_e_fixed : Set ℝ := Ioo 0 1 ∩ Function.fixedPoints DigitMeanUpperLimit

abbrev DigitMeanFixedPoints := exercise_5_4_6_e_fixed

def exercise_5_4_6_e_function (x : ℝ) : ℝ :=
  if x ∈ DigitMeanFixedPoints then 0 else DigitMeanUpperLimit x

abbrev ModifiedDigitMean := exercise_5_4_6_e_function

private theorem modified_bound (x : ℝ) : ModifiedDigitMean x ∈ Icc 0 9 := by
  unfold ModifiedDigitMean exercise_5_4_6_e_function
  split
  · norm_num [mem_Icc]
  · exact digitMean_bound x

-- A prescribed level d can lose only the argument d itself. Select the
-- value in a half-interval that does not contain that argument.
private theorem modified_prescribe {a b d : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ Ioo 0 1)
    (hd : d ∈ Icc 0 9) : ∃ c ∈ Ioo a b, ModifiedDigitMean c = d := by
  have hex : ∃ c ∈ Ioo a b, DigitMeanUpperLimit c = d ∧ c ≠ d := by
    obtain ⟨m, ham, hmb⟩ := exists_between hab
    rcases le_total d m with h | h
    · have hs : Ioo m b ⊆ Ioo a b := Ioo_subset_Ioo ham.le le_rfl
      obtain ⟨c, hc, he⟩ := DigitIVP.prescribe hmb (hs.trans hsub) hd
      exact ⟨c, hs hc, he, (h.trans_lt hc.1).ne'⟩
    · have hs : Ioo a m ⊆ Ioo a b := Ioo_subset_Ioo le_rfl hmb.le
      obtain ⟨c, hc, he⟩ := DigitIVP.prescribe ham (hs.trans hsub) hd
      exact ⟨c, hs hc, he, (hc.2.trans_le h).ne⟩
  obtain ⟨c, hc, he, hne⟩ := hex
  have hn : c ∉ DigitMeanFixedPoints := fun h =>
    hne ((Function.mem_fixedPoints_iff.mp h.2).symm.trans he)
  exact ⟨c, hc, by rw [ModifiedDigitMean, exercise_5_4_6_e_function, if_neg hn, he]⟩

theorem exercise_5_4_6_e : IntermediateValueOn ModifiedDigitMean (Ioo 0 1) := by
  intro a ha b hb hab d hd
  exact modified_prescribe hab (Ioo_subset_Ioo ha.1.le hb.2.le)
    (Ioo_subset_Icc_self (uIoo_subset_Ioo (modified_bound a) (modified_bound b) hd))

abbrev RemovingDigitMeanFixedPointsPreservesIntermediateValues := exercise_5_4_6_e

theorem exercise_5_4_6_f :
    IntermediateValueOn (fun x => -ModifiedDigitMean x) (Ioo 0 1) ∧
    IntermediateValueOn id (Ioo (0 : ℝ) 1) ∧
    ¬ IntermediateValueOn (fun x => -ModifiedDigitMean x + x) (Ioo 0 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha b hb hab d hd
    change d ∈ uIoo (-ModifiedDigitMean a) (-ModifiedDigitMean b) at hd
    have hn : -d ∈ uIoo (ModifiedDigitMean a) (ModifiedDigitMean b) := by
      rw [uIoo_eq_union] at hd ⊢
      rcases hd with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
      · exact Or.inl ⟨by linarith, by linarith⟩
    obtain ⟨c, hc, he⟩ := exercise_5_4_6_e a ha b hb hab (-d) hn
    refine ⟨c, hc, ?_⟩
    change -ModifiedDigitMean c = d
    rw [he, neg_neg]
  · intro a _ b _ hab d hd
    exact ⟨d, by simpa only [id_eq, uIoo_of_lt hab] using hd, rfl⟩
  · obtain ⟨a, ha, hae⟩ := modified_prescribe (by norm_num : (0 : ℝ) < 1 / 2)
      (Ioo_subset_Ioo le_rfl (by norm_num)) (by norm_num [mem_Icc] : (0 : ℝ) ∈ Icc 0 9)
    obtain ⟨b, hb, hbe⟩ := modified_prescribe (by norm_num : (1 / 2 : ℝ) < 1)
      (Ioo_subset_Ioo (by norm_num) le_rfl) (by norm_num [mem_Icc] : (9 : ℝ) ∈ Icc 0 9)
    have hab := ha.2.trans hb.1
    have hz : (0 : ℝ) ∈ uIoo (-ModifiedDigitMean a + a) (-ModifiedDigitMean b + b) :=
      Ioo_subset_uIoo' ⟨by linarith [hb.2], by linarith [ha.1]⟩
    intro h
    obtain ⟨c, hc, he⟩ := h a ⟨ha.1, hab.trans hb.2⟩ b ⟨ha.1.trans hab, hb.2⟩ hab 0 hz
    have hc' : c ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans hc.1, hc.2.trans hb.2⟩
    change -ModifiedDigitMean c + c = 0 at he
    have hfix : ModifiedDigitMean c = c := by linarith
    unfold ModifiedDigitMean exercise_5_4_6_e_function at hfix
    split at hfix
    · exact hc'.1.ne hfix
    · rename_i hn
      exact hn ⟨hc', Function.mem_fixedPoints_iff.mpr hfix⟩

abbrev AddingIdentityCanDestroyIntermediateValues := exercise_5_4_6_f

end
end Bruckner.ElementaryRealAnalysis.Chapter05
