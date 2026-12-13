import Bruckner.ElementaryRealAnalysis.Chapter02.Cauchy
import Bruckner.ElementaryRealAnalysis.Chapter06.BorelLimits
import Bruckner.ElementaryRealAnalysis.Chapter08.EqualSums
import Bruckner.ElementaryRealAnalysis.Chapter09.PointwiseExamples
import Bruckner.ElementaryRealAnalysis.Chapter09.PointwiseExamplesTent
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Order.Filter.AtTopBot.Prod

/-! Exercises 9.2.5–6, 9.2.10–11 and Note 243. The inner limits in
the two orders are proved to exist, not merely evaluated using `limUnder`.
All the book's sequence indices start at Lean index zero. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Filter Set
open scoped Topology

noncomputable section

/-- First taking the sequence limit gives zero; taking it last gives one.
For the first order it suffices to know the inner limit near the outer point. -/
abbrev IteratedZeroOne {α : Type*} (L : Filter α) (G : ℕ → α → ℝ) : Prop :=
  (∀ᶠ x in L, Tendsto (fun n => G n x) atTop (𝓝 0)) ∧
  (∀ n, Tendsto (G n) L (𝓝 1)) ∧
  Tendsto (fun x => limUnder atTop (fun n => G n x)) L (𝓝 0) ∧
  Tendsto (fun n => limUnder L (G n)) atTop (𝓝 1)

private theorem iteratedZeroOne_of_inner {α : Type*} {L : Filter α} [L.NeBot]
    {G : ℕ → α → ℝ} (hz : ∀ᶠ x in L, Tendsto (fun n => G n x) atTop (𝓝 0))
    (ho : ∀ n, Tendsto (G n) L (𝓝 1)) : IteratedZeroOne L G :=
  ⟨hz, ho, tendsto_const_nhds.congr' (hz.mono fun _ h => h.limUnder_eq.symm),
    tendsto_const_nhds.congr fun n => (ho n).limUnder_eq.symm⟩

/-- Equal partitions with `k+1` cells, evaluated at their right endpoints. -/
abbrev TentRightSum (n k : ℕ) : ℝ :=
  1 / ((k : ℝ) + 1) * ∑ i ∈ Finset.Icc 1 (k + 1), MovingTent n (i / ((k : ℝ) + 1))

theorem exercise_9_2_5 :
    IteratedZeroOne (𝓝[Ico (0 : ℝ) 1] 1) (fun n x => x ^ (n + 1)) ∧
    IteratedZeroOne (𝓝[Ico (0 : ℝ) 1] 1) (fun n => slope (ScaledPower n) 1) ∧
    IteratedZeroOne atTop TentRightSum := by
  haveI : (𝓝[Ico (0 : ℝ) 1] 1).NeBot := right_nhdsWithin_Ico_neBot zero_lt_one
  have h₁ : (1 : ℝ) ∈ Icc 0 1 := right_mem_Icc.mpr zero_le_one
  refine ⟨iteratedZeroOne_of_inner ?_ ?_, iteratedZeroOne_of_inner ?_ ?_,
    iteratedZeroOne_of_inner ?_ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simpa only [PowerEndpointLimit, p563_l19, if_neg hx.2.ne] using
      example_9_4.2.1 x (Ico_subset_Icc_self hx)
  · intro n
    simpa only [one_pow] using ((example_9_4.1 n 1 h₁).mono Ico_subset_Icc_self).tendsto
  · filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [slope_def_field]
    simpa only [sub_zero, zero_div] using
      ((example_9_5.2.1 x (Ico_subset_Icc_self hx)).sub (example_9_5.2.1 1 h₁)).div_const (x - 1)
  · intro n
    have hd := (example_9_5.1 n 1).mono Ico_subset_Icc_self
    simpa only [one_pow] using
      (hasDerivWithinAt_iff_tendsto_slope' (show (1 : ℝ) ∉ Ico 0 1 by simp)).mp hd
  · refine Eventually.of_forall fun k => ?_
    have hz (i : ℕ) (hi : i ∈ Finset.Icc 1 (k + 1)) :
        Tendsto (fun n => MovingTent n (i / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      apply example_9_6.2.1 (i / ((k : ℝ) + 1))
      refine ⟨by positivity, (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).mpr ?_⟩
      rw [one_mul]
      exact_mod_cast (Finset.mem_Icc.mp hi).2
    simpa only [TentRightSum, Finset.sum_const_zero, mul_zero] using
      (tendsto_finsetSum (Finset.Icc 1 (k + 1)) hz).const_mul (1 / ((k : ℝ) + 1))
  · intro n
    simpa only [TentRightSum, Nat.cast_add, Nat.cast_one, sub_zero, mul_one, zero_add] using
      (tendsto_add_atTop_iff_nat 1).mpr
        (Chapter08.equalRightEndpointSums (example_9_6.2.2.1 n))

abbrev ThreeFailuresOfInterchangingLimits := exercise_9_2_5

/-- Joint convergence means a common threshold for both indices. The
diagonal and the next diagonal of the triangular array disagree forever. -/
theorem exercise_9_2_6 :
    (∀ (t : ℕ → ℕ → ℝ) (l : ℝ),
      Tendsto (fun p : ℕ × ℕ => t p.1 p.2) atTop (𝓝 l) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |t m n - l| < ε) ∧
    ¬ ∃ l : ℝ, Tendsto (fun p : ℕ × ℕ => StrictLowerTriangle p.1 p.2) atTop (𝓝 l) := by
  have criterion (t : ℕ → ℕ → ℝ) (l : ℝ) :
      Tendsto (fun p : ℕ × ℕ => t p.1 p.2) atTop (𝓝 l) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, |t m n - l| < ε := by
    simp only [Metric.tendsto_nhds, eventually_atTop_prod_self', Real.dist_eq]
  refine ⟨criterion, ?_⟩
  rintro ⟨l, hl⟩
  obtain ⟨N, hN⟩ := (criterion StrictLowerTriangle l).mp hl (1 / 2) (by norm_num)
  have hz := hN N le_rfl N le_rfl
  have ho := hN (N + 1) (Nat.le_succ _) N le_rfl
  simp only [StrictLowerTriangle, p566_l09, if_pos le_rfl,
    if_neg (Nat.not_succ_le_self N), abs_lt] at hz ho
  linarith

abbrev JointDoubleLimitAndTriangularDivergence := exercise_9_2_6

/-- Note 243, on the erroneous limit argument in Exercise 9.2.8. -/
theorem note_243 :
    let t := fun m n : ℕ => ((m : ℝ) + 1) / (((m : ℝ) + 1) + ((n : ℝ) + 1))
    (∀ m, Tendsto (t m) atTop (𝓝 0)) ∧
    (∀ n, Tendsto (fun m => t m n) atTop (𝓝 1)) ∧
    Tendsto (fun m => limUnder atTop (t m)) atTop (𝓝 0) ∧
    Tendsto (fun n => limUnder atTop (fun m => t m n)) atTop (𝓝 1) := by
  intro t
  have hr (m : ℕ) : Tendsto (t m) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (tendsto_add_atTop_iff_nat 1).mpr (tendsto_natCast_atTop_atTop (R := ℝ))
    have hd : Tendsto (fun n : ℕ => ((m : ℝ) + 1) + ((n : ℝ) + 1)) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by positivity)) ht
    exact (tendsto_const_nhds (x := (m : ℝ) + 1)).div_atTop hd
  have hc (n : ℕ) : Tendsto (fun m => t m n) atTop (𝓝 1) := by
    simpa only [t, Nat.cast_add, Nat.cast_one] using
      (tendsto_add_atTop_iff_nat 1).mpr (tendsto_natCast_div_add_atTop ((n : ℝ) + 1))
  exact ⟨hr, hc, tendsto_const_nhds.congr fun m => (hr m).limUnder_eq.symm,
    tendsto_const_nhds.congr fun n => (hc n).limUnder_eq.symm⟩

abbrev LuzinProfessorRatioHasUnequalIteratedLimits := note_243

theorem exercise_9_2_10 {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : PointwiseLimitOn F f univ) (α : ℝ) :
    {x | α < f x} =
      ⋃ m : ℕ, ⋃ r : ℕ, ⋂ n ≥ r, {x | α + 1 / ((m : ℝ) + 1) ≤ F n x} :=
  Chapter06.exercise_6_6_7 (f := F) (g := f) (fun x => h x (mem_univ x)) α

abbrev PointwiseSuperlevelByEventualWeakMargins := @exercise_9_2_10

theorem exercise_9_2_11 (F : ℕ → ℝ → ℝ) :
    {x | ∃ l : ℝ, Tendsto (fun n => F n x) atTop (𝓝 l)} =
      ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n ≥ N, ⋂ m ≥ N,
        {x | |F n x - F m x| ≤ 1 / ((k : ℝ) + 1)} := by
  ext x
  simp only [mem_setOf_eq, mem_iInter, mem_iUnion]
  rw [Chapter02.theorem_2_41, Metric.cauchySeq_iff]
  constructor
  · intro h k
    obtain ⟨N, hN⟩ := h (1 / ((k : ℝ) + 1)) (by positivity)
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [← Real.dist_eq]
    exact (hN n hn m hm).le
  intro h ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn m hm => ?_⟩
  rw [Real.dist_eq]
  exact (hN n hn m hm).trans_lt hk

abbrev ConvergenceSetByPairwiseCauchyTails := exercise_9_2_11

end

end Bruckner.ElementaryRealAnalysis.Chapter09
