import Bruckner.ElementaryRealAnalysis.Chapter05.Extremal
import Bruckner.ElementaryRealAnalysis.Chapter07.Derivative
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! §7.5. Local extrema are interior extrema. The interval in the
derivative hypothesis is retained even though it is a neighborhood. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter
open scoped Topology

variable {a b x d : ℝ} {I : Set ℝ} {f : ℝ → ℝ}

theorem p445_l39 (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    (∃ x ∈ Icc a b, IsMaxOn f (Icc a b) x) ∧
    (∃ x ∈ Icc a b, IsMinOn f (Icc a b) x) := by
  obtain ⟨⟨_, ⟨u, hu, rfl⟩, hM⟩, ⟨_, ⟨v, hv, rfl⟩, hm⟩⟩ := Chapter05.theorem_5_50 hab hf
  exact ⟨⟨u, hu, isMaxOn_iff.mpr fun _ hy => hM (mem_image_of_mem f hy)⟩,
    v, hv, isMinOn_iff.mpr fun _ hy => hm (mem_image_of_mem f hy)⟩

abbrev BothAbsoluteExtremaAreAttained := @p445_l39

private theorem symmetricWindow (P : ℝ → Prop) :
    (x ∈ interior I ∧ ∀ᶠ y in 𝓝 x, P y) ↔
    ∃ δ > 0, Icc (x - δ) (x + δ) ⊆ I ∧ ∀ y ∈ Icc (x - δ) (x + δ), P y := by
  rw [mem_interior_iff_mem_nhds]
  constructor
  · rintro ⟨hI, hP⟩
    obtain ⟨δ, hδ, hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (inter_mem hI (show {y | P y} ∈ 𝓝 x from hP))
    rw [Real.closedBall_eq_Icc] at hs
    exact ⟨δ, hδ, fun _ hy => (hs hy).1, fun _ hy => (hs hy).2⟩
  · rintro ⟨δ, hδ, hs, hP⟩
    have ht := Icc_mem_nhds (show x - δ < x by linarith) (show x < x + δ by linarith)
    exact ⟨mem_of_superset ht hs, (eventually_mem_set.mpr ht).mono hP⟩

theorem p445_l43 (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    (x ∈ interior I ∧ IsLocalMax f x) ↔
    ∃ δ > 0, Icc (x - δ) (x + δ) ⊆ I ∧
      ∀ y ∈ Icc (x - δ) (x + δ), f y ≤ f x :=
  symmetricWindow (fun y => f y ≤ f x)

abbrev LocalMaximumByClosedSymmetricInterval := p445_l43

theorem p445_l45 (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    (x ∈ interior I ∧ IsLocalMin f x) ↔
    ∃ δ > 0, Icc (x - δ) (x + δ) ⊆ I ∧
      ∀ y ∈ Icc (x - δ) (x + δ), f x ≤ f y :=
  symmetricWindow (fun y => f x ≤ f y)

abbrev LocalMinimumByClosedSymmetricInterval := p445_l45

abbrev p445_l47 (f : ℝ → ℝ) (x : ℝ) := HasDerivAt f 0 x
abbrev CriticalPoint := p445_l47

theorem p446_l12 {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ y ∈ Icc (x - δ) (x + δ), f y ≤ f x) :
    (∀ y ∈ Ioo x (x + δ), (f y - f x) / (y - x) ≤ 0) ∧
    (∀ y ∈ Ioo (x - δ) x, 0 ≤ (f y - f x) / (y - x)) := by
  constructor
  · rintro y ⟨hl, hr⟩
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (h y ⟨by linarith, hr.le⟩)) (sub_nonneg.mpr hl.le)
  · rintro y ⟨hl, hr⟩
    exact div_nonneg_of_nonpos
      (sub_nonpos.mpr (h y ⟨hl.le, by linarith⟩)) (sub_nonpos.mpr hr.le)

abbrev OppositeSecantSignsAtAMaximum := @p446_l12

theorem p446_l21 (hd : HasDerivAt f d x) :
    Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[>] x) (𝓝 d) ∧
    Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[<] x) (𝓝 d) := by
  have h := (p419_l15 f x d).mp hd
  exact ⟨h.mono_left (nhdsGT_le_nhdsNE x), h.mono_left (nhdsLT_le_nhdsNE x)⟩

abbrev BothOneSidedSecantLimitsAreTheDerivative := @p446_l21

private theorem stationaryMax (hx : x ∈ interior I) (hm : IsLocalMax f x)
    (hd : HasDerivAt f d x) : d = 0 := by
  obtain ⟨δ, hδ, _, hs⟩ := (p445_l43 f I x).mp ⟨hx, hm⟩
  obtain ⟨hr, hl⟩ := p446_l12 hδ hs
  obtain ⟨hR, hL⟩ := p446_l21 hd
  apply le_antisymm
  · apply le_of_tendsto hR
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show x < x + δ by linarith))] with y hy ht using hr y ⟨hy, ht⟩
  · apply ge_of_tendsto hL
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (show x - δ < x by linarith))] with y hy ht using hl y ⟨ht, hy⟩

theorem theorem_7_18 (hx : x ∈ interior I) (hm : IsLocalExtr f x)
    (hd : HasDerivWithinAt f d I x) : d = 0 := by
  have h := hd.hasDerivAt (mem_interior_iff_mem_nhds.mp hx)
  rcases hm with hmin | hmax
  · exact neg_eq_zero.mp (stationaryMax hx hmin.neg h.neg)
  · exact stationaryMax hx hmax h

abbrev InteriorDifferentiableExtremumIsStationary := @theorem_7_18

def p446_l37 (f : ℝ → ℝ) (a b : ℝ) : Set ℝ :=
  {x | (x ∈ Ioo a b ∧ CriticalPoint f x) ∨
       (x ∈ Ioo a b ∧ ¬ DifferentiableAt ℝ f x) ∨ x = a ∨ x = b}

abbrev IntervalExtremumCandidates := p446_l37

private theorem extremumCandidate (hx : x ∈ Icc a b) (he : IsExtrOn f (Icc a b) x) :
    x ∈ IntervalExtremumCandidates f a b := by
  change (x ∈ Ioo a b ∧ CriticalPoint f x) ∨
    (x ∈ Ioo a b ∧ ¬ DifferentiableAt ℝ f x) ∨ x = a ∨ x = b
  rcases hx.1.eq_or_lt with ha | ha
  · exact .inr (.inr (.inl ha.symm))
  rcases hx.2.eq_or_lt with hb | hb
  · exact .inr (.inr (.inr hb))
  by_cases hd : DifferentiableAt ℝ f x
  · have hm : IsLocalExtr f x := he.isLocalExtr (Icc_mem_nhds ha hb)
    have hz := theorem_7_18 (mem_interior_iff_mem_nhds.mpr (Icc_mem_nhds ha hb)) hm
      hd.hasDerivAt.hasDerivWithinAt
    exact .inl ⟨⟨ha, hb⟩, by simpa only [CriticalPoint, p445_l47, hz] using hd.hasDerivAt⟩
  · exact .inr (.inl ⟨⟨ha, hb⟩, hd⟩)

theorem p446_l38 (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    (∃ x ∈ IntervalExtremumCandidates f a b, IsMaxOn f (Icc a b) x) ∧
    (∃ x ∈ IntervalExtremumCandidates f a b, IsMinOn f (Icc a b) x) := by
  obtain ⟨⟨u, hu, hM⟩, ⟨v, hv, hm⟩⟩ := p445_l39 hab hf
  exact ⟨⟨u, extremumCandidate hu hM.isExtr, hM⟩, v, extremumCandidate hv hm.isExtr, hm⟩

abbrev AbsoluteExtremaAmongThreeTypesOfCandidates := @p446_l38

theorem p446_l42 :
    (∃ f : ℝ → ℝ, ContinuousOn f (Icc (-1) 1) ∧ IsMaxOn f (Icc (-1) 1) 0 ∧
      CriticalPoint f 0) ∧
    (∃ f : ℝ → ℝ, ContinuousOn f (Icc (-1) 1) ∧ IsMaxOn f (Icc (-1) 1) 0 ∧
      ¬ DifferentiableAt ℝ f 0) ∧
    (∃ f : ℝ → ℝ, ContinuousOn f (Icc (-1) 1) ∧ IsMaxOn f (Icc (-1) 1) (-1)) ∧
    (∃ f : ℝ → ℝ, ContinuousOn f (Icc (-1) 1) ∧ IsMaxOn f (Icc (-1) 1) 1) := by
  refine ⟨⟨fun t => -(t ^ 2), (continuous_id.pow 2).neg.continuousOn, ?_, ?_⟩,
    ⟨fun t => -|t|, continuous_abs.neg.continuousOn, ?_, ?_⟩,
    ⟨fun t => -t, continuous_id.neg.continuousOn, isMaxOn_iff.mpr fun _ h => neg_le_neg h.1⟩,
    id, continuous_id.continuousOn, isMaxOn_iff.mpr fun _ h => h.2⟩
  · exact isMaxOn_iff.mpr fun t _ => neg_le_neg (by simpa using sq_nonneg t)
  · simpa [CriticalPoint, p445_l47, Pi.neg_def] using (example_7_2 0).2.neg
  · exact isMaxOn_iff.mpr fun t _ => neg_le_neg (by simpa using abs_nonneg t)
  · intro h
    apply not_differentiableAt_abs_zero
    have hn : DifferentiableAt ℝ (fun t : ℝ => -(-|t|)) 0 := h.neg
    simpa only [neg_neg] using hn

abbrev StationaryCornerAndBothEndpointExamples := p446_l42

theorem p447_l04 (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (x : ℝ) :
    (IsMaxOn f (Icc a b) x ↔ IsMaxOn f (IntervalExtremumCandidates f a b) x) ∧
    (IsMinOn f (Icc a b) x ↔ IsMinOn f (IntervalExtremumCandidates f a b) x) := by
  have hs : IntervalExtremumCandidates f a b ⊆ Icc a b := by
    rintro y (⟨hy, _⟩ | ⟨hy, _⟩ | rfl | rfl)
    · exact Ioo_subset_Icc_self hy
    · exact Ioo_subset_Icc_self hy
    · exact left_mem_Icc.mpr hab
    · exact right_mem_Icc.mpr hab
  obtain ⟨⟨u, hu, hM⟩, ⟨v, hv, hm⟩⟩ := p446_l38 hab hf
  simp only [isMaxOn_iff, isMinOn_iff] at hM hm ⊢
  exact ⟨⟨fun h y hy => h y (hs hy), fun h y hy => (hM y hy).trans (h u hu)⟩,
    ⟨fun h y hy => h y (hs hy), fun h y hy => (h v hv).trans (hm y hy)⟩⟩

abbrev ComparingCandidatesSufficesForBothExtrema := @p447_l04

theorem p447_l07 :
    (∃ f : ℝ → ℝ, Differentiable ℝ f ∧ {x | CriticalPoint f x} = {0}) ∧
    (∃ g : ℝ → ℝ, Differentiable ℝ g ∧ Icc (0 : ℝ) 1 ⊆ {x | CriticalPoint g x}) := by
  refine ⟨⟨fun t => t ^ 2, fun x => (example_7_2 x).2.differentiableAt, ?_⟩,
    fun _ => 0, fun x => (hasDerivAt_const x (0 : ℝ)).differentiableAt,
    fun x _ => hasDerivAt_const x 0⟩
  ext x
  change HasDerivAt (fun t : ℝ => t ^ 2) 0 x ↔ x = 0
  constructor
  · intro h
    linarith [h.unique (example_7_2 x).2]
  · rintro rfl
    simpa using (example_7_2 0).2

abbrev SingletonAndIntervalOfCriticalPoints := p447_l07

theorem exercise_7_5_1 :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ HasDerivAt f 0 0 ∧
      ¬ IsLocalMax f 0 ∧ ¬ IsLocalMin f 0 := by
  refine ⟨fun t => t ^ 3, differentiable_id.pow 3, ?_, ?_, ?_⟩
  · simpa using (hasDerivAt_id' (0 : ℝ)).fun_pow 3
  · intro h
    obtain ⟨δ, hδ, _, hs⟩ := (p445_l43 _ univ _).mp ⟨by simp, h⟩
    have ht := hs δ ⟨by linarith, by linarith⟩
    exact (not_le.mpr (pow_pos hδ 3)) (by simpa using ht)
  · intro h
    obtain ⟨δ, hδ, _, hs⟩ := (p445_l45 _ univ _).mp ⟨by simp, h⟩
    have ht := hs (-δ) ⟨by linarith, by linarith⟩
    exact (not_le.mpr (pow_pos hδ 3)) (by simpa [show (-δ) ^ 3 = -(δ ^ 3) by ring] using ht)

abbrev StationaryCubicWithoutLocalExtremum := exercise_7_5_1

end Bruckner.ElementaryRealAnalysis.Chapter07
