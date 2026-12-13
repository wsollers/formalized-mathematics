import Bruckner.ElementaryRealAnalysis.Chapter07.MeanApplications
import Bruckner.ElementaryRealAnalysis.Chapter08.IntegralChallengesDarboux
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannExamples
import Mathlib.Algebra.Order.Interval.Finset.SuccPred

/-! §8.10, Problems 1(e) and 2, PDF 556. Note 241 (PDF 558)
attributes the right-endpoint estimate to the 1947 Putnam competition. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Chapter04 MeasureTheory
open Chapter05 (RealCharacteristic)
open scoped Pointwise

variable {a b M : ℝ} {f g : ℝ → ℝ} {n : ℕ} {x : ℕ → ℝ}

private theorem valueLeCellSup (hf : GloballyBoundedOn f (Icc a b))
    (hp : IntervalPartition a b n x) {i : ℕ} (hi : i < n)
    {z : ℝ} (hz : z ∈ Icc (x i) (x (i + 1))) :
    f z ≤ sSup (f '' Icc (x i) (x (i + 1))) := by
  obtain ⟨K, hK⟩ := hf
  refine le_csSup ⟨K, ?_⟩ (mem_image_of_mem f hz)
  rintro _ ⟨u, hu, rfl⟩
  exact (le_abs_self _).trans (hK u (cellSubset hp hi hu))

private theorem upperSumAddLe (hf : GloballyBoundedOn f (Icc a b))
    (hg : GloballyBoundedOn g (Icc a b)) (hp : IntervalPartition a b n x) :
    UpperSum (fun z => f z + g z) n x ≤ UpperSum f n x + UpperSum g n x := by
  simp only [UpperSum, p517_l23, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hw := (hp.2.2.2 i hi').le
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hw)
  refine csSup_le ((nonempty_Icc.mpr hw).image (fun z => f z + g z)) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact add_le_add (valueLeCellSup hf hp hi' hz) (valueLeCellSup hg hp hi' hz)

theorem exercise_8_10_1_e (hab : a < b) (hf : GloballyBoundedOn f (Icc a b))
    (hg : GloballyBoundedOn g (Icc a b)) :
    UpperIntegral (fun z => f z + g z) a b ≤ UpperIntegral f a b + UpperIntegral g a b := by
  have hfg : GloballyBoundedOn (fun z => f z + g z) (Icc a b) := by
    obtain ⟨K, hK⟩ := hf
    obtain ⟨L, hL⟩ := hg
    exact ⟨K + L, fun z hz => (abs_add_le _ _).trans (add_le_add (hK z hz) (hL z hz))⟩
  have hu := (darbouxIntegralBounds hab hfg).2
  have huf := (darbouxIntegralBounds hab hf).2
  have hug := (darbouxIntegralBounds hab hg).2
  apply (huf.add hug).2
  intro v hv
  obtain ⟨_, ⟨n, x, hp, rfl⟩, _, ⟨m, y, hq, rfl⟩, rfl⟩ := Set.mem_add.mp hv
  obtain ⟨r, z, hz, hx, hy⟩ := commonRefinement hp hq
  calc
    _ ≤ UpperSum (fun t => f t + g t) r z := hu.1 ⟨r, z, hz, rfl⟩
    _ ≤ UpperSum f r z + UpperSum g r z := upperSumAddLe hf hg hz
    _ ≤ _ := add_le_add (exercise_8_2_17_a hf hp hz hx).2.2
      (exercise_8_2_17_a hg hq hz hy).2.2

abbrev UpperDarbouxIntegralIsSubadditive := @exercise_8_10_1_e

/-- The rational indicator and its negative cancel identically. On every
partition, rational tags give the first function sum one and irrational
tags give the second sum zero. -/
theorem exercise_8_10_1_e_strict :
    ∃ f g : ℝ → ℝ, GloballyBoundedOn f (Icc 0 1) ∧ GloballyBoundedOn g (Icc 0 1) ∧
      UpperIntegral (fun z => f z + g z) 0 1 < UpperIntegral f 0 1 + UpperIntegral g 0 1 := by
  let f := RealCharacteristic RationalPoints
  let g (z : ℝ) := -f z
  have hf : GloballyBoundedOn f (Icc 0 1) := ⟨1, example_8_13.1⟩
  have hg : GloballyBoundedOn g (Icc 0 1) := by
    refine ⟨1, fun z hz => ?_⟩
    rw [show g z = -f z from rfl, abs_neg]
    exact example_8_13.1 z hz
  have h₁ : 1 ≤ UpperIntegral f 0 1 := by
    apply (darbouxIntegralBounds zero_lt_one hf).2.2
    rintro _ ⟨n, x, hp, rfl⟩
    obtain ⟨t, ht, _, he⟩ := (p535_l10 hp).1
    exact he.symm.trans_le (exercise_8_2_17_d hf hp ht).2
  have h₀ : 0 ≤ UpperIntegral g 0 1 := by
    apply (darbouxIntegralBounds zero_lt_one hg).2.2
    rintro _ ⟨n, x, hp, rfl⟩
    obtain ⟨t, ht, _, he⟩ := (p535_l10 hp).2
    have hz : TaggedSum g n x t = 0 := by
      calc
        _ = -TaggedSum f n x t := by
          simp only [TaggedSum, p510_l19, g, mul_neg, Finset.sum_neg_distrib]
        _ = 0 := by rw [show TaggedSum f n x t = 0 from he, neg_zero]
    exact hz.symm.trans_le (exercise_8_2_17_d hg hp ht).2
  have hsum : (fun z => f z + g z) = (fun _ : ℝ => (0 : ℝ)) :=
    funext fun _ => add_neg_cancel _
  have hzero : RiemannIntegrable (fun _ => 0) 0 1 := p533_l42 zero_lt_one continuousOn_const
  obtain ⟨hu, hl⟩ := exercise_8_10_1_d_corrected hzero
  refine ⟨f, g, hf, hg, ?_⟩
  rw [hsum, hu, hl, intervalIntegral.integral_zero]
  exact add_pos_of_pos_of_nonneg (zero_lt_one.trans_le h₁) h₀

abbrev UpperDarbouxSubadditivityCanBeStrict := exercise_8_10_1_e_strict

theorem exercise_8_10_2 (hf : DifferentiableOn ℝ f (Icc 0 1))
    (hb : ∀ z ∈ Ioo (0 : ℝ) 1, |deriv f z| ≤ M) (hn : 0 < n) :
    |(∫ z in (0 : ℝ)..1, f z) - 1 / (n : ℝ) *
      ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / n)| ≤ M / n := by
  have hc := hf.continuousOn
  have hLip := (Chapter07.note_187 hc (hf.mono Ioo_subset_Icc_self) M).mpr hb
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb (1 / 2) (by constructor <;> norm_num))
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let x (k : ℕ) := (k : ℝ) / n
  have dx (k : ℕ) : x (k + 1) - x k = 1 / (n : ℝ) := by
    simp only [x, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
  have hp : IntervalPartition 0 1 n x := by
    refine ⟨hn, by simp [x], div_self hn'.ne', fun i _ => ?_⟩
    rw [← sub_pos, dx]
    exact one_div_pos.mpr hn'
  have hi (i : ℕ) (h : i < n) : IntervalIntegrable f volume (x i) (x (i + 1)) :=
    (theorem_8_17_value (continuous_hasRiemannIntegral (hp.2.2.2 i h)
      (hc.mono (cellSubset hp h)))).1
  have herr (i : ℕ) (h : i < n) (z : ℝ) (hz : z ∈ Icc (x i) (x (i + 1))) :
      |f (x (i + 1)) - f z| ≤ M / n := by
    calc
      _ ≤ M * |x (i + 1) - z| :=
        hLip _ (cellSubset hp h (rightTags hp i h)) z (cellSubset hp h hz)
      _ ≤ M * (x (i + 1) - x i) := by
        rw [abs_of_nonneg (sub_nonneg.mpr hz.2)]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left hz.1 _) hM
      _ = M / n := by rw [dx, mul_one_div]
  have hsum : TaggedSum f n x (fun i => x (i + 1)) =
      1 / (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / n) := by
    have hs := Finset.sum_Ico_add' (fun k : ℕ => f (x k)) 0 n 1
    rw [Nat.Ico_zero_eq_range, zero_add, Finset.Ico_add_one_right_eq_Icc] at hs
    simp only [TaggedSum, p510_l19, dx, ← Finset.mul_sum]
    exact congrArg (fun v : ℝ => 1 / (n : ℝ) * v) hs
  have he := taggedIntegralError hp hi (t := fun i => x (i + 1))
    (K := fun _ => M / n) herr
  rw [← Finset.mul_sum, sumWidths hp, sub_zero, mul_one, hsum, abs_sub_comm] at he
  exact he

abbrev RightEndpointAverageErrorFromDerivativeBound := @exercise_8_10_2

abbrev note_241 := @exercise_8_10_2
abbrev Putnam1947RightEndpointEstimate := @note_241

end Bruckner.ElementaryRealAnalysis.Chapter08
