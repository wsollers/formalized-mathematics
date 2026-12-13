import Bruckner.ElementaryRealAnalysis.Chapter05.Extremal
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

/-! Exercises 5.7.1–6 and Notes 130–132. For the maximizing sequence,
index `n` denotes the book's term `n + 1`. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology
open Chapter04 (RationalPoints)

theorem exercise_5_7_1 :
    ∃ f : ℝ → ℝ, (∀ x, ¬ ContinuousAt f x) ∧
      (∃! x, IsGreatest (f '' (Set.univ : Set ℝ)) (f x)) ∧
      (∃! x, IsLeast (f '' (Set.univ : Set ℝ)) (f x)) := by
  classical
  let f : ℝ → ℝ := fun x => if x ∈ RationalPoints then
    (if x = 0 then -2 else if x = 1 then 2 else 1) else 0
  have h₀ : f 0 = -2 := by
    have h : (0 : ℝ) ∈ RationalPoints := ⟨0, Rat.cast_zero⟩
    simp [f, h]
  have h₁ : f 1 = 2 := by
    have h : (1 : ℝ) ∈ RationalPoints := ⟨1, Rat.cast_one⟩
    simp only [f, if_pos h, if_neg one_ne_zero, if_true]
  refine ⟨f, ?_, ⟨1, ⟨mem_image_of_mem f (mem_univ _), ?_⟩, ?_⟩,
    ⟨0, ⟨mem_image_of_mem f (mem_univ _), ?_⟩, ?_⟩⟩
  · intro x hc
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc (1 / 2) (by norm_num)
    obtain ⟨⟨r, hr, hq⟩, ⟨s, hs, hi⟩⟩ :=
      Chapter04.example_4_2_5.2 x (x + δ) (lt_add_of_pos_right x hδ)
    have hnear (y : ℝ) (hy : y ∈ Ioo x (x + δ)) : dist (f y) (f x) < 1 / 2 := by
      apply h
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
      linarith [hy.2]
    have hclose : dist (f r) (f s) < 1 := by
      linarith [dist_triangle_right (f r) (f s) (f x), hnear r hr, hnear s hs]
    have hirr : s ∉ RationalPoints := hi
    simp only [f, if_pos hq, if_neg hirr] at hclose
    split_ifs at hclose <;> norm_num [Real.dist_eq] at hclose
  · rintro _ ⟨y, _, rfl⟩
    rw [h₁]
    unfold f
    split_ifs <;> norm_num
  · intro y hy
    have h : f 1 ≤ f y := hy.2 (mem_image_of_mem f (mem_univ _))
    rw [h₁] at h
    by_contra hne
    simp only [f, if_neg hne] at h
    split_ifs at h <;> norm_num at h
  · rintro _ ⟨y, _, rfl⟩
    rw [h₀]
    unfold f
    split_ifs <;> norm_num
  · intro y hy
    have h : f y ≤ f 0 := hy.2 (mem_image_of_mem f (mem_univ _))
    rw [h₀] at h
    by_contra hne
    simp only [f, if_neg hne] at h
    split_ifs at h <;> norm_num at h

abbrev NowhereContinuousWithUniqueExtremizers := exercise_5_7_1

theorem note_130 {K : Set ℝ} {f : ℝ → ℝ} {y : ℕ → ℝ} (hy : ∀ n, y n ∈ f '' K) :
    ∃ x : ℕ → ℝ, (∀ n, x n ∈ K) ∧ f ∘ x = y := by
  have h : ∀ n, ∃ t ∈ K, f t = y n := hy
  choose x hx hxy using h
  exact ⟨x, hx, funext hxy⟩

abbrev LiftSequenceInImageToDomain := @note_130

theorem exercise_5_7_2 {K : Set ℝ} {f : ℝ → ℝ} (hK : IsCompact K) (hf : ContinuousOn f K) :
    IsCompact (f '' K) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro y hy
  obtain ⟨x, hx, rfl⟩ := note_130 hy
  obtain ⟨z, hz, φ, hφ, ht⟩ := hK.tendsto_subseq hx
  refine ⟨f z, mem_image_of_mem f hz, φ, hφ, ?_⟩
  have hw : Tendsto (x ∘ φ) atTop (𝓝[K] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun n => hx (φ n)⟩
  exact (hf z hz).tendsto.comp hw

abbrev ContinuousCompactImageBySubsequences := @exercise_5_7_2

theorem note_131 {a b M : ℝ} {f : ℝ → ℝ} (hM : IsLUB (f '' Icc a b) M) :
    ∃ x : ℕ → ℝ, (∀ n, x n ∈ Icc a b) ∧
      ∀ n : ℕ, M - 1 / ((n : ℝ) + 1) < f (x n) := by
  have h (n : ℕ) : ∃ t ∈ Icc a b, M - 1 / ((n : ℝ) + 1) < f t := by
    obtain ⟨_, ⟨t, ht, rfl⟩, hlt, _⟩ :=
      hM.exists_between (sub_lt_self M (show 0 < 1 / ((n : ℝ) + 1) by positivity))
    exact ⟨t, ht, hlt⟩
  choose x hx hlt using h
  exact ⟨x, hx, hlt⟩

abbrev ChooseIntervalMaximizingSequence := @note_131

private theorem intervalGreatestBySubsequence {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ∃ M, IsGreatest (f '' Icc a b) M := by
  let M := sSup (f '' Icc a b)
  have hM : IsLUB (f '' Icc a b) M := (p348_l23 hab hf).2.2
  obtain ⟨x, hx, hlt⟩ := note_131 hM
  have hs := (Chapter04.theorem_4_21 (Icc a b)).mp ⟨isClosed_Icc, Metric.isBounded_Icc a b⟩
  obtain ⟨z, hz, φ, hφ, ht⟩ := @hs x hx
  have hw : Tendsto (x ∘ φ) atTop (𝓝[Icc a b] z) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun n => hx (φ n)⟩
  have hlow : Tendsto (fun n : ℕ => M - 1 / ((n : ℝ) + 1)) atTop (𝓝 M) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := M)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : M ≤ f z := le_of_tendsto_of_tendsto' (hlow.comp hφ.tendsto_atTop)
    ((hf z hz).tendsto.comp hw) (fun n => (hlt (φ n)).le)
  exact ⟨M, ⟨z, hz, le_antisymm (hM.1 (mem_image_of_mem f hz)) hm⟩, hM.1⟩

theorem exercise_5_7_3 {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    (∃ M, IsGreatest (f '' Icc a b) M) ∧ (∃ m, IsLeast (f '' Icc a b) m) := by
  exact ⟨intervalGreatestBySubsequence hab hf,
    p349_l12 (intervalGreatestBySubsequence hab hf.neg)⟩

abbrev IntervalExtremaByBolzanoWeierstrass := @exercise_5_7_3

theorem exercise_5_7_4 :
    ∃ f : ℝ → ℝ, ContinuousOn f RationalPoints ∧
      ¬ ∃ M, IsGreatest (f '' RationalPoints) M := by
  refine ⟨fun x => x, continuous_id.continuousOn, ?_⟩
  rintro ⟨_, ⟨_, ⟨q, rfl⟩, rfl⟩, h⟩
  have ht : ((q + 1 : ℚ) : ℝ) ≤ (q : ℝ) := h ⟨_, ⟨q + 1, rfl⟩, rfl⟩
  rw [Rat.cast_add, Rat.cast_one] at ht
  exact (lt_add_one _).not_ge ht

abbrev ContinuousRationalIdentityHasNoMaximum := exercise_5_7_4

theorem note_132 {f : ℝ → ℝ} {x₀ : ℝ} (ht : Tendsto f atTop (𝓝 0))
    (hb : Tendsto f atBot (𝓝 0)) (hx : 0 < f x₀) :
    ∃ N : ℝ, x₀ ∈ Icc (-N) N ∧ ∀ x, N < x ∨ x < -N → |f x| < f x₀ / 2 := by
  obtain ⟨p, hp⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp ht _ (half_pos hx))
  obtain ⟨q, hq⟩ := eventually_atBot.mp (Metric.tendsto_nhds.mp hb _ (half_pos hx))
  let N := max |x₀| (max p (-q))
  have hxN : |x₀| ≤ N := le_max_left _ _
  have hpN : p ≤ N := (le_max_left p (-q)).trans (le_max_right _ _)
  have hqN : -q ≤ N := (le_max_right p (-q)).trans (le_max_right _ _)
  refine ⟨N, abs_le.mp hxN, ?_⟩
  intro x h
  rcases h with h | h
  · simpa only [Real.dist_eq, sub_zero] using hp x (hpN.trans h.le)
  · simpa only [Real.dist_eq, sub_zero] using hq x (by linarith)

abbrev HalfHeightBoundOnBothTails := @note_132

private theorem greatestOfPositiveValue {f : ℝ → ℝ} {x₀ : ℝ} (hf : Continuous f)
    (ht : Tendsto f atTop (𝓝 0)) (hb : Tendsto f atBot (𝓝 0)) (hx : 0 < f x₀) :
    ∃ M, IsGreatest (f '' (Set.univ : Set ℝ)) M := by
  obtain ⟨N, hxN, htail⟩ := note_132 ht hb hx
  obtain ⟨M, ⟨z, _, hz⟩, hM⟩ := (theorem_5_50 (hxN.1.trans hxN.2) hf.continuousOn).1
  refine ⟨M, ⟨z, mem_univ _, hz⟩, ?_⟩
  rintro _ ⟨x, _, rfl⟩
  by_cases hi : x ∈ Icc (-N) N
  · exact hM (mem_image_of_mem f hi)
  have hout : N < x ∨ x < -N := by
    by_cases h : x ≤ N
    · exact Or.inr (lt_of_not_ge fun hl => hi ⟨hl, h⟩)
    · exact Or.inl (lt_of_not_ge h)
  exact (((le_abs_self _).trans (htail x hout).le).trans (half_lt_self hx).le).trans
    (hM (mem_image_of_mem f hxN))

theorem exercise_5_7_5 {f : ℝ → ℝ} (hf : Continuous f)
    (ht : Tendsto f atTop (𝓝 0)) (hb : Tendsto f atBot (𝓝 0)) :
    (∃ M, IsGreatest (f '' (Set.univ : Set ℝ)) M) ∨
    (∃ m, IsLeast (f '' (Set.univ : Set ℝ)) m) := by
  by_cases hp : ∃ x, 0 < f x
  · obtain ⟨x, hx⟩ := hp
    exact Or.inl (greatestOfPositiveValue hf ht hb hx)
  by_cases hn : ∃ x, f x < 0
  · obtain ⟨x, hx⟩ := hn
    right
    apply p349_l12
    exact greatestOfPositiveValue (f := fun t => -f t) (x₀ := x) hf.neg
      (by simpa only [neg_zero] using ht.neg) (by simpa only [neg_zero] using hb.neg)
      (neg_pos.mpr hx)
  left
  refine ⟨f 0, mem_image_of_mem f (mem_univ _), ?_⟩
  rintro _ ⟨x, _, rfl⟩
  exact (le_of_not_gt fun h => hp ⟨x, h⟩).trans (le_of_not_gt fun h => hn ⟨0, h⟩)

abbrev VanishingAtBothInfinitiesGivesAnExtremum := @exercise_5_7_5

theorem exercise_5_7_5_counterexample :
    ∃ f : ℝ → ℝ, Continuous f ∧ Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0) ∧
      (∃ M, IsGreatest (f '' (Set.univ : Set ℝ)) M) ∧
      ¬ ∃ m, IsLeast (f '' (Set.univ : Set ℝ)) m := by
  let f : ℝ → ℝ := fun x => (|x| + 1)⁻¹
  have hp (x : ℝ) : 0 < |x| + 1 := by positivity
  have hd : Continuous (fun x : ℝ => |x| + 1) := continuous_id.abs.add continuous_const
  have hc : Continuous f := hd.inv₀ (fun x => (hp x).ne')
  have hi : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have ht : Tendsto f atTop (𝓝 0) :=
    hi.comp (tendsto_atTop_add_const_right atTop 1 tendsto_abs_atTop_atTop)
  have hb : Tendsto f atBot (𝓝 0) :=
    hi.comp (tendsto_atTop_add_const_right atBot 1 tendsto_abs_atBot_atTop)
  refine ⟨f, hc, ht, hb, greatestOfPositiveValue (x₀ := 0) hc ht hb (inv_pos.mpr (hp 0)), ?_⟩
  rintro ⟨_, ⟨x, _, rfl⟩, hm⟩
  have hle : f x ≤ 0 := ge_of_tendsto' ht (fun y => hm (mem_image_of_mem f (mem_univ y)))
  exact (inv_pos.mpr (hp x)).not_ge hle

abbrev PositiveVanishingFunctionHasNoMinimum := exercise_5_7_5_counterexample

theorem exercise_5_7_6_obstruction :
    Continuous (fun x : ℝ => x) ∧ Function.Periodic (fun x : ℝ => x) 0 ∧
    (¬ ∃ M, IsGreatest ((fun x => x) '' (Set.univ : Set ℝ)) M) ∧
    (¬ ∃ m, IsLeast ((fun x => x) '' (Set.univ : Set ℝ)) m) := by
  refine ⟨continuous_id, fun x => add_zero x, ?_, ?_⟩
  · rintro ⟨M, _, hM⟩
    exact (lt_add_one M).not_ge (hM ⟨M + 1, mem_univ _, rfl⟩)
  · rintro ⟨m, _, hm⟩
    exact (sub_lt_self m zero_lt_one).not_ge (hm ⟨m - 1, mem_univ _, rfl⟩)

abbrev ZeroPeriodAllowsIdentityWithoutExtrema := exercise_5_7_6_obstruction

theorem exercise_5_7_6_corrected {f : ℝ → ℝ} {p : ℝ} (hf : Continuous f)
    (hp : p ≠ 0) (h : Function.Periodic f p) :
    (∃ M, IsGreatest (f '' (Set.univ : Set ℝ)) M) ∧
    (∃ m, IsLeast (f '' (Set.univ : Set ℝ)) m) := by
  rw [image_univ, ← h.image_uIcc hp 0, uIcc]
  exact theorem_5_50 inf_le_sup hf.continuousOn

abbrev NonzeroPeriodGivesBothExtrema := @exercise_5_7_6_corrected

end Bruckner.ElementaryRealAnalysis.Chapter05
