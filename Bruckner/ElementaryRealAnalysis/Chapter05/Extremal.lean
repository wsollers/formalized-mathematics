import Bruckner.ElementaryRealAnalysis.Chapter05.UniformCore
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! §5.7. The interval proof uses the reciprocal of the gap to the supremum.
Theorem 5.52 needs a nonempty domain, unlike the compact-image assertion. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set
open scoped Topology

theorem p348_l15 {a b x : ℝ} {f : ℝ → ℝ} (hx : x ∈ Icc a b)
    (he : IsGreatest (f '' Icc a b) (f x) ∨ IsLeast (f '' Icc a b) (f x)) :
    x = a ∨ x = b ∨ ¬ DifferentiableAt ℝ f x ∨ HasDerivAt f 0 x := by
  by_cases ha : x = a
  · exact Or.inl ha
  by_cases hb : x = b
  · exact Or.inr (Or.inl hb)
  refine Or.inr (Or.inr ?_)
  by_cases hd : DifferentiableAt ℝ f x
  · right
    have hI : Icc a b ∈ 𝓝 x := Icc_mem_nhds (lt_of_le_of_ne hx.1 (Ne.symm ha))
      (lt_of_le_of_ne hx.2 hb)
    have hzero : deriv f x = 0 := by
      rcases he with h | h
      · have hm : IsMaxOn f (Icc a b) x :=
          isMaxOn_iff.mpr fun _ hy => h.2 (mem_image_of_mem f hy)
        exact (hm.isLocalMax hI).hasDerivAt_eq_zero hd.hasDerivAt
      · have hm : IsMinOn f (Icc a b) x :=
          isMinOn_iff.mpr fun _ hy => h.2 (mem_image_of_mem f hy)
        exact (hm.isLocalMin hI).hasDerivAt_eq_zero hd.hasDerivAt
    simpa only [hzero] using hd.hasDerivAt
  · exact Or.inl hd

abbrev CandidatesForIntervalExtrema := @p348_l15

private theorem upperBoundOfIntervalContinuity {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) : BddAbove (f '' Icc a b) := by
  obtain ⟨B, hB⟩ := theorem_5_49 hf
  refine ⟨B, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (le_abs_self _).trans (hB x hx)

theorem p348_l23 {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    UniformContinuousOn f (Icc a b) ∧ BddAbove (f '' Icc a b) ∧
      IsLUB (f '' Icc a b) (sSup (f '' Icc a b)) := by
  have hb := upperBoundOfIntervalContinuity hf
  exact ⟨theorem_5_48 hf, hb, isLUB_csSup ((nonempty_Icc.mpr hab).image f) hb⟩

abbrev ContinuousIntervalImageHasFiniteSupremum := @p348_l23

theorem p348_l26 {A : Set ℝ} {f : ℝ → ℝ} {M : ℝ} (hf : ContinuousOn f A)
    (hM : IsLUB (f '' A) M) (hne : M ∉ f '' A) :
    ContinuousOn (fun x => 1 / (M - f x)) A ∧ ∀ x ∈ A, 0 < 1 / (M - f x) := by
  have hgap (x : ℝ) (hx : x ∈ A) : 0 < M - f x :=
    sub_pos.mpr (lt_of_le_of_ne (hM.1 (mem_image_of_mem f hx)) fun h => hne ⟨x, hx, h⟩)
  exact ⟨continuousOn_const.div (continuousOn_const.sub hf) (fun x hx => (hgap x hx).ne'),
    fun x hx => one_div_pos.mpr (hgap x hx)⟩

abbrev PositiveContinuousReciprocalGap := @p348_l26

theorem p348_l28 {A : Set ℝ} {f : ℝ → ℝ} {M : ℝ} (hM : IsLUB (f '' A) M) :
    IsGLB ((fun x => M - f x) '' A) 0 := by
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact sub_nonneg.mpr (hM.1 (mem_image_of_mem f hx))
  · intro c hc
    have hu : M - c ∈ upperBounds (f '' A) := by
      rintro _ ⟨x, hx, rfl⟩
      have h : c ≤ M - f x := hc (mem_image_of_mem (fun t => M - f t) hx)
      linarith
    linarith [hM.2 hu]

abbrev SupremumGapsHaveInfimumZero := @p348_l28

theorem p349_l04 {A : Set ℝ} {f : ℝ → ℝ} {M : ℝ} (hM : IsLUB (f '' A) M)
    (hne : M ∉ f '' A) : ¬ BddAbove ((fun x => 1 / (M - f x)) '' A) := by
  rintro ⟨B, hB⟩
  have hp : 0 < |B| + 1 := by linarith [abs_nonneg B]
  obtain ⟨_, ⟨x, hx, rfl⟩, _, hlt⟩ :=
    (p348_l28 hM).exists_between (one_div_pos.mpr hp)
  have hg : 0 < M - f x :=
    sub_pos.mpr (lt_of_le_of_ne (hM.1 (mem_image_of_mem f hx)) fun h => hne ⟨x, hx, h⟩)
  have h := one_div_lt_one_div_of_lt hg hlt
  rw [one_div_one_div] at h
  have hu : 1 / (M - f x) ≤ B := hB (mem_image_of_mem (fun t => 1 / (M - f t)) hx)
  linarith [le_abs_self B]

abbrev UnattainedSupremumMakesReciprocalUnbounded := @p349_l04

private theorem intervalGreatestByReciprocal {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ∃ M, IsGreatest (f '' Icc a b) M := by
  have hM := (p348_l23 hab hf).2.2
  refine ⟨sSup (f '' Icc a b), ?_, hM.1⟩
  by_contra hne
  exact p349_l04 hM hne (upperBoundOfIntervalContinuity (p348_l26 hf hM hne).1)

theorem p349_l12 {A : Set ℝ} {f : ℝ → ℝ}
    (h : ∃ M, IsGreatest ((fun x => -f x) '' A) M) :
    ∃ m, IsLeast (f '' A) m := by
  obtain ⟨_, ⟨x, hx, rfl⟩, hu⟩ := h
  refine ⟨f x, mem_image_of_mem f hx, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact neg_le_neg_iff.mp (hu (mem_image_of_mem (fun t => -f t) hy))

abbrev MinimumFromMaximumOfNegation := @p349_l12

theorem theorem_5_50 {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    (∃ M, IsGreatest (f '' Icc a b) M) ∧ (∃ m, IsLeast (f '' Icc a b) m) := by
  exact ⟨intervalGreatestByReciprocal hab hf,
    p349_l12 (intervalGreatestByReciprocal hab hf.neg)⟩

abbrev ContinuousClosedIntervalExtrema := @theorem_5_50

theorem example_5_51 :
    ContinuousOn (fun x : ℝ => 1 / x) (Ioo 0 1) ∧
    (¬ ∃ M, IsGreatest ((fun x : ℝ => 1 / x) '' Ioo 0 1) M) ∧
    (¬ ∃ m, IsLeast ((fun x : ℝ => 1 / x) '' Ioo 0 1) m) ∧
    ContinuousOn (fun x : ℝ => x) (Ici 0) ∧
    (¬ ∃ M, IsGreatest ((fun x : ℝ => x) '' Ici 0) M) ∧
    IsLeast ((fun x : ℝ => x) '' Ici 0) 0 := by
  refine ⟨example_5_45.1, ?_, ?_,
    continuous_id.continuousOn, ?_, ⟨⟨0, mem_Ici.mpr le_rfl, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    have hy : x / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hx.1, (half_lt_self hx.1).trans hx.2⟩
    exact (one_div_lt_one_div_of_lt hy.1 (half_lt_self hx.1)).not_ge
      (h (mem_image_of_mem (fun t => 1 / t) hy))
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    obtain ⟨y, hxy, hy⟩ := exists_between hx.2
    have hmem : y ∈ Ioo (0 : ℝ) 1 := ⟨hx.1.trans hxy, hy⟩
    exact (one_div_lt_one_div_of_lt hx.1 hxy).not_ge
      (h (mem_image_of_mem (fun t => 1 / t) hmem))
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    have hlt : x < x + 1 := lt_add_one x
    exact hlt.not_ge (h ⟨x + 1, (mem_Ici.mp hx).trans hlt.le, rfl⟩)
  · rintro _ ⟨x, hx, rfl⟩
    exact hx

abbrev ExtremaFailOnOpenIntervalAndClosedRay := example_5_51

theorem p349_l23 (A : Set ℝ) : IsCompact A ↔ IsClosed A ∧ Bornology.IsBounded A :=
  Metric.isCompact_iff_isClosed_bounded

abbrev RealCompactnessByClosednessAndBoundedness := p349_l23

theorem theorem_5_52_empty :
    IsClosed (∅ : Set ℝ) ∧ Bornology.IsBounded (∅ : Set ℝ) ∧
    ContinuousOn (fun x : ℝ => x) ∅ ∧
    (¬ ∃ M, IsGreatest ((fun x : ℝ => x) '' ∅) M) ∧
    (¬ ∃ m, IsLeast ((fun x : ℝ => x) '' ∅) m) := by
  refine ⟨isClosed_empty, Bornology.isBounded_empty, continuous_id.continuousOn, ?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, _⟩, _⟩
    exact hx
  · rintro ⟨_, ⟨x, hx, _⟩, _⟩
    exact hx

abbrev EmptyCompactDomainHasNeitherExtremum := theorem_5_52_empty

theorem theorem_5_52_corrected {A : Set ℝ} {f : ℝ → ℝ} (hne : A.Nonempty)
    (hc : IsClosed A) (hb : Bornology.IsBounded A) (hf : ContinuousOn f A) :
    (∃ M, IsGreatest (f '' A) M) ∧ (∃ m, IsLeast (f '' A) m) := by
  have hK := ((p349_l23 A).mpr ⟨hc, hb⟩).image_of_continuousOn hf
  exact ⟨hK.exists_isGreatest (hne.image f), hK.exists_isLeast (hne.image f)⟩

abbrev ContinuousNonemptyCompactExtrema := @theorem_5_52_corrected

end Bruckner.ElementaryRealAnalysis.Chapter05
