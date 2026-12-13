import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannLebesgue
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannOne
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! §8.10, Problem 1(a–d), PDF 555, and Note 240, PDF 558.
The display prints two infima. We keep that reading separate from the
infimum and supremum specified in the next line and in Note 240. As in
Exercise 8.2.17, M is the upper sum and m the lower sum. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Chapter04
open scoped Pointwise

noncomputable section

abbrev PartitionSumValues (F : ℕ → (ℕ → ℝ) → ℝ) (a b : ℝ) : Set ℝ :=
  {r | ∃ (n : ℕ) (x : ℕ → ℝ), IntervalPartition a b n x ∧ F n x = r}

def p555_l17 (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf (PartitionSumValues (UpperSum f) a b)

abbrev UpperIntegral := p555_l17

def p555_l23_literal (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf (PartitionSumValues (LowerSum f) a b)

abbrev PrintedLowerIntegral := p555_l23_literal

def p555_l23_corrected (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sSup (PartitionSumValues (LowerSum f) a b)

abbrev LowerIntegral := p555_l23_corrected

def p555_l24 (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  a < b ∧ GloballyBoundedOn f (Icc a b) ∧ LowerIntegral f a b = UpperIntegral f a b

abbrev DarbouxIntegrable := p555_l24

def p555_l24_literal (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  a < b ∧ GloballyBoundedOn f (Icc a b) ∧ PrintedLowerIntegral f a b = UpperIntegral f a b

abbrev PrintedDarbouxIntegrable := p555_l24_literal

variable {a b : ℝ} {f : ℝ → ℝ}

theorem darbouxIntegralBounds (hab : a < b) (hb : GloballyBoundedOn f (Icc a b)) :
    IsLUB (PartitionSumValues (LowerSum f) a b) (LowerIntegral f a b) ∧
    IsGLB (PartitionSumValues (UpperSum f) a b) (UpperIntegral f a b) := by
  obtain ⟨n, x, hp, _⟩ := Chapter05.p344_l24 hab zero_lt_one
  constructor
  · refine isLUB_csSup ⟨_, n, x, hp, rfl⟩ ⟨UpperSum f n x, ?_⟩
    rintro _ ⟨m, y, hq, rfl⟩
    exact exercise_8_2_17_b hb hq hp
  · refine isGLB_csInf ⟨_, n, x, hp, rfl⟩ ⟨LowerSum f n x, ?_⟩
    rintro _ ⟨m, y, hq, rfl⟩
    exact exercise_8_2_17_b hb hp hq

abbrev DarbouxIntegralsAreExtremalBounds := @darbouxIntegralBounds

theorem exercise_8_10_1_a_corrected (hab : a < b) (hb : GloballyBoundedOn f (Icc a b)) :
    LowerIntegral f a b ≤ UpperIntegral f a b := by
  obtain ⟨hl, hu⟩ := darbouxIntegralBounds hab hb
  apply hu.2
  rintro _ ⟨m, y, hq, rfl⟩
  apply hl.2
  rintro _ ⟨n, x, hp, rfl⟩
  exact exercise_8_2_17_b hb hp hq

abbrev LowerDarbouxIntegralLeUpper := @exercise_8_10_1_a_corrected

theorem exercise_8_10_1_b_corrected (hf : RiemannIntegrable f a b) :
    DarbouxIntegrable f a b := by
  obtain ⟨I, hI⟩ := hf
  have hb := p534_l04 hI
  obtain ⟨hl, hu⟩ := darbouxIntegralBounds hI.1 hb
  refine ⟨hI.1, hb, le_antisymm (exercise_8_10_1_a_corrected hI.1 hb) ?_⟩
  by_contra h
  have hε := sub_pos.mpr (lt_of_not_ge h)
  obtain ⟨n, x, hp, hs⟩ := (theorem_8_16 (f := f) hI.1).mp ⟨I, hI⟩ _ hε
  rw [oscillationSum_eq_ofReal_sub hb hp, ENNReal.ofReal_lt_ofReal_iff hε] at hs
  exact hs.not_ge (sub_le_sub (hu.1 ⟨n, x, hp, rfl⟩) (hl.1 ⟨n, x, hp, rfl⟩))

abbrev RiemannImpliesDarbouxIntegrability := @exercise_8_10_1_b_corrected

/-- The infimum of the differences allows the two partitions to be
chosen independently. Their common refinement can only narrow the gap. -/
theorem exercise_8_10_1_c_corrected (hf : DarbouxIntegrable f a b) :
    RiemannIntegrable f a b := by
  obtain ⟨hab, hb, he⟩ := hf
  obtain ⟨hl, hu⟩ := darbouxIntegralBounds hab hb
  apply (theorem_8_16 hab).mpr
  intro ε hε
  have hgap : UpperIntegral f a b - LowerIntegral f a b < ε := by
    rw [he, sub_self]
    exact hε
  obtain ⟨v, hv, _, hvε⟩ := (hu.sub hl).exists_between hgap
  obtain ⟨_, ⟨n, x, hp, rfl⟩, _, ⟨m, y, hq, rfl⟩, rfl⟩ := Set.mem_sub.mp hv
  obtain ⟨r, z, hz, hx, hy⟩ := commonRefinement hp hq
  refine ⟨r, z, hz, ?_⟩
  rw [oscillationSum_eq_ofReal_sub hb hz, ENNReal.ofReal_lt_ofReal_iff hε]
  exact (sub_le_sub (exercise_8_2_17_a hb hp hz hx).2.2
    (exercise_8_2_17_a hb hq hz hy).1).trans_lt hvε

abbrev DarbouxImpliesRiemannIntegrability := @exercise_8_10_1_c_corrected

theorem note_240 : DarbouxIntegrable f a b ↔ RiemannIntegrable f a b :=
  ⟨exercise_8_10_1_c_corrected, exercise_8_10_1_b_corrected⟩

abbrev DarbouxIffRiemannIntegrable := @note_240

theorem exercise_8_10_1_d_corrected (hf : RiemannIntegrable f a b) :
    UpperIntegral f a b = LowerIntegral f a b ∧
    LowerIntegral f a b = ∫ z in a..b, f z := by
  obtain ⟨hab, hb, he⟩ := exercise_8_10_1_b_corrected hf
  obtain ⟨hl, hu⟩ := darbouxIntegralBounds hab hb
  have hL : HasRiemannIntegral f a b (LowerIntegral f a b) := by
    refine ⟨hab, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hs⟩ := (theorem_8_15 hab).mp hf ε hε
    refine ⟨δ, hδ, fun n x t hp hm ht => ?_⟩
    have hgap := hs n x hp hm
    rw [oscillationSum_eq_ofReal_sub hb hp, ENNReal.ofReal_lt_ofReal_iff hε] at hgap
    have hbracket : LowerIntegral f a b ∈ Icc (LowerSum f n x) (UpperSum f n x) :=
      ⟨hl.1 ⟨n, x, hp, rfl⟩, he.trans_le (hu.1 ⟨n, x, hp, rfl⟩)⟩
    rw [← Real.dist_eq]
    exact (Real.dist_le_of_mem_Icc (exercise_8_2_17_d hb hp ht) hbracket).trans_lt hgap
  exact ⟨he.symm, (theorem_8_17_value hL).2⟩

abbrev BothDarbouxIntegralsEqualTheRiemannIntegral := @exercise_8_10_1_d_corrected

/-- With the printed infimum, the single-cell partition already minimizes
the lower sum. Refinement cannot repair the resulting discrepancy. -/
theorem p555_l23_minimum (hab : a < b) (hb : GloballyBoundedOn f (Icc a b)) :
    IsLeast (PartitionSumValues (LowerSum f) a b) (sInf (f '' Icc a b) * (b - a)) := by
  let x (i : ℕ) := if i = 0 then a else b
  have hp : IntervalPartition a b 1 x := by
    refine ⟨Nat.zero_lt_one, by simp [x], by simp [x], fun i hi => ?_⟩
    have hi₀ := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
    simpa [x, hi₀] using hab
  constructor
  · exact ⟨1, x, hp, by simp [LowerSum, p517_l29, Finset.sum_range_one, x, mul_comm]⟩
  rintro _ ⟨n, y, hq, rfl⟩
  exact (exercise_8_2_17_c hb hq).1

abbrev SingleCellMinimizesTheLowerSum := @p555_l23_minimum

private theorem printedLeLower (hab : a < b) (hb : GloballyBoundedOn f (Icc a b)) :
    PrintedLowerIntegral f a b ≤ LowerIntegral f a b := by
  have hm := p555_l23_minimum hab hb
  rw [PrintedLowerIntegral, p555_l23_literal, hm.csInf_eq]
  exact (darbouxIntegralBounds hab hb).1.1 hm.1

theorem exercise_8_10_1_a (hab : a < b) (hb : GloballyBoundedOn f (Icc a b)) :
    PrintedLowerIntegral f a b ≤ UpperIntegral f a b :=
  (printedLeLower hab hb).trans (exercise_8_10_1_a_corrected hab hb)

abbrev PrintedLowerIntegralLeUpper := @exercise_8_10_1_a

theorem exercise_8_10_1_c (hf : PrintedDarbouxIntegrable f a b) :
    RiemannIntegrable f a b := by
  obtain ⟨hab, hb, he⟩ := hf
  exact exercise_8_10_1_c_corrected ⟨hab, hb, le_antisymm
    (exercise_8_10_1_a_corrected hab hb) (he.symm.trans_le (printedLeLower hab hb))⟩

abbrev PrintedDarbouxConditionStillImpliesRiemann := @exercise_8_10_1_c

theorem p555_l23_counterexample :
    HasRiemannIntegral (fun z => z) 0 1 (1 / 2) ∧
    PrintedLowerIntegral (fun z => z) 0 1 = 0 ∧
    UpperIntegral (fun z => z) 0 1 = 1 / 2 ∧
    ¬ PrintedDarbouxIntegrable (fun z => z) 0 1 := by
  have hvId : (∫ z in (0 : ℝ)..1, z) = 1 / 2 := by norm_num [integral_id]
  have hI : HasRiemannIntegral (fun z => z) 0 1 (1 / 2) := by
    rw [← hvId]
    exact continuous_hasRiemannIntegral zero_lt_one continuousOn_id
  have hp : PrintedLowerIntegral (fun z => z) 0 1 = 0 := by
    rw [PrintedLowerIntegral, p555_l23_literal,
      (p555_l23_minimum zero_lt_one (p534_l04 hI)).csInf_eq]
    change sInf (id '' Icc (0 : ℝ) 1) * (1 - 0) = 0
    rw [image_id, csInf_Icc zero_le_one, zero_mul]
  obtain ⟨he, hv⟩ := exercise_8_10_1_d_corrected (f := fun z => z) (a := 0) (b := 1) ⟨_, hI⟩
  have hu := he.trans (hv.trans hvId)
  refine ⟨hI, hp, hu, fun h => ?_⟩
  have hbad := h.2.2
  norm_num [hp, hu] at hbad

abbrev IdentityRefutesThePrintedLowerIntegral := p555_l23_counterexample

end

end Bruckner.ElementaryRealAnalysis.Chapter08
