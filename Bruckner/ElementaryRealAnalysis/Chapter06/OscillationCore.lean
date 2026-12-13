import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.Linarith

/-! §6.7.1, pp. 378–381. Extended diameters allow infinite oscillation.
At an endpoint the centered intervals are intersected with the domain.
The same formula makes sense at every ambient center, even off the domain.
The sublevel set of this extension is open in ℝ; its trace on the domain
is open in the subspace topology, not necessarily in ℝ. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set
open scoped ENNReal Topology

noncomputable section

abbrev definition_6_24 (f : ℝ → ℝ) (I : Set ℝ) : ℝ≥0∞ := Metric.ediam (f '' I)

abbrev OscillationOn := definition_6_24

abbrev definition_6_26 (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) : ℝ≥0∞ :=
  ⨅ δ : ℝ, ⨅ _ : 0 < δ, OscillationOn f (I ∩ Ioo (x - δ) (x + δ))

abbrev OscillationWithin := definition_6_26

namespace OscillationBounds

variable {f : ℝ → ℝ} {I : Set ℝ} {x y δ : ℝ} {γ : ℝ≥0∞}

theorem pair_le (f : ℝ → ℝ) (hx : x ∈ I) (hy : y ∈ I) :
    edist (f x) (f y) ≤ OscillationOn f I :=
  Metric.edist_le_ediam_of_mem (mem_image_of_mem f hx) (mem_image_of_mem f hy)

theorem le_interval (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) (hδ : 0 < δ) :
    OscillationWithin f I x ≤ OscillationOn f (I ∩ Ioo (x - δ) (x + δ)) :=
  iInf₂_le (f := fun r (_ : 0 < r) => OscillationOn f (I ∩ Ioo (x - r) (x + r))) δ hδ

theorem interval_lt_iff :
    OscillationWithin f I x < γ ↔
      ∃ δ : ℝ, 0 < δ ∧ OscillationOn f (I ∩ Ioo (x - δ) (x + δ)) < γ := by
  simp only [OscillationWithin, definition_6_26, iInf_lt_iff, exists_prop]

theorem center_mem (x : ℝ) (hδ : 0 < δ) : x ∈ Ioo (x - δ) (x + δ) :=
  ⟨sub_lt_self x hδ, lt_add_of_pos_right x hδ⟩

end OscillationBounds

open OscillationBounds

theorem definition_6_24_supremum (f : ℝ → ℝ) (I : Set ℝ) :
    OscillationOn f I = ⨆ x ∈ I, ⨆ y ∈ I, ENNReal.ofReal |f x - f y| := by
  apply le_antisymm
  · apply Metric.ediam_image_le_iff.mpr
    intro x hx y hy
    rw [edist_dist, Real.dist_eq]
    exact le_iSup₂_of_le x hx (le_iSup₂_of_le y hy le_rfl)
  · refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
    simpa only [edist_dist, Real.dist_eq] using pair_le f hx hy

abbrev OscillationAsSupremumOfDifferences := definition_6_24_supremum

variable {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ}

/-- The two half-ε estimates give (2), with no ordering requirement on the pair. -/
theorem p400_l25 (hc : ContinuousWithinAt f I x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ u ∈ I ∩ Ioo (x - δ) (x + δ), |f u - f x| < ε / 2) ∧
      ∀ u ∈ I ∩ Ioo (x - δ) (x + δ), ∀ v ∈ I ∩ Ioo (x - δ) (x + δ),
        |f u - f v| ≤ |f u - f x| + |f x - f v| ∧ |f u - f x| + |f x - f v| < ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.mp hc (ε / 2) (half_pos hε)
  have hs : ∀ u ∈ I ∩ Ioo (x - δ) (x + δ), |f u - f x| < ε / 2 := by
    rintro u ⟨hu, hu'⟩
    rw [← Real.ball_eq_Ioo] at hu'
    simpa only [Real.dist_eq] using h hu (Metric.mem_ball.mp hu')
  refine ⟨δ, hδ, hs, fun u hu v hv => ⟨?_, ?_⟩⟩
  · simpa only [Real.dist_eq] using dist_triangle (f u) (f x) (f v)
  · rw [abs_sub_comm (f x) (f v)]
    exact (add_lt_add (hs u hu) (hs v hv)).trans_eq (add_halves ε)

abbrev HalfEpsilonControlsEveryPair := @p400_l25

/-- Estimate (3) also bounds every smaller closed interval. -/
theorem p401_l04 (hc : ContinuousWithinAt f I x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ OscillationOn f (I ∩ Ioo (x - δ) (x + δ)) ≤ ENNReal.ofReal ε ∧
      ∀ r : ℝ, 0 < r → r < δ →
        OscillationOn f (I ∩ Icc (x - r) (x + r)) ≤ ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, _, h⟩ := p400_l25 hc hε
  have hb : OscillationOn f (I ∩ Ioo (x - δ) (x + δ)) ≤ ENNReal.ofReal ε := by
    apply Metric.ediam_image_le_iff.mpr
    intro u hu v hv
    rw [edist_dist, Real.dist_eq]
    exact ENNReal.ofReal_le_ofReal ((h u hu v hv).1.trans (h u hu v hv).2.le)
  refine ⟨δ, hδ, hb, fun r _ hr => le_trans ?_ hb⟩
  apply Metric.ediam_mono
  apply image_mono
  rintro u ⟨hu, hlu, hru⟩
  exact ⟨hu, by linarith, by linarith⟩

abbrev SmallOscillationOnOpenAndSmallerClosedIntervals := @p401_l04

theorem p400_l20 (hc : ContinuousWithinAt f I x) : OscillationWithin f I x = 0 := by
  by_contra h
  obtain ⟨ε, _, hε, hlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp (pos_iff_ne_zero.mpr h)
  obtain ⟨δ, hδ, hb, _⟩ := p401_l04 hc (ENNReal.ofReal_pos.mp hε)
  exact hlt.not_ge ((le_interval f I x hδ).trans hb)

abbrev ContinuityForcesZeroOscillation := @p400_l20

theorem p401_l10 (hx : x ∈ I) (h : OscillationWithin f I x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ OscillationOn f (I ∩ Ioo (x - δ) (x + δ)) < ENNReal.ofReal ε ∧
      (⨆ u ∈ I ∩ Ioo (x - δ) (x + δ), ENNReal.ofReal |f u - f x|) < ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hb⟩ := interval_lt_iff.mp (h.trans_lt (ENNReal.ofReal_pos.mpr hε))
  refine ⟨δ, hδ, hb, lt_of_le_of_lt (iSup₂_le fun u hu => ?_) hb⟩
  simpa only [edist_dist, Real.dist_eq] using pair_le f hu ⟨hx, center_mem x hδ⟩

abbrev ZeroOscillationControlsSupremumFromCenter := @p401_l10

theorem p401_l14 (hx : x ∈ I) (h : OscillationWithin f I x = 0) :
    ContinuousWithinAt f I x := by
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hb, _⟩ := p401_l10 hx h hε
  refine ⟨δ, hδ, ?_⟩
  intro u hu hu'
  have hm : u ∈ I ∩ Ioo (x - δ) (x + δ) := by
    rw [← Real.ball_eq_Ioo]
    exact ⟨hu, Metric.mem_ball.mpr hu'⟩
  exact edist_lt_ofReal.mp ((pair_le f hm ⟨hx, center_mem x hδ⟩).trans_lt hb)

abbrev ZeroOscillationForcesContinuity := @p401_l14

theorem theorem_6_25 {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ} (hx : x ∈ I) :
    ContinuousWithinAt f I x ↔ OscillationWithin f I x = 0 :=
  ⟨p400_l20, p401_l14 hx⟩

abbrev ContinuousWithinIffZeroOscillation := @theorem_6_25

theorem p401_l24 (f : ℝ → ℝ) (x : ℝ) :
    ContinuousAt f x ↔ (⨅ δ : ℝ, ⨅ _ : 0 < δ, OscillationOn f (Ioo (x - δ) (x + δ))) = 0 := by
  simpa only [continuousWithinAt_univ, OscillationWithin, definition_6_26, univ_inter]
    using theorem_6_25 (f := f) (mem_univ x)

abbrev OrdinaryContinuityByCenteredOscillation := p401_l24

theorem p402_l19 {β : ℝ≥0∞} (h : OscillationWithin f I x < β) :
    ∃ δ : ℝ, 0 < δ ∧ OscillationOn f (I ∩ Ioo (x - δ) (x + δ)) < β ∧
      ∀ u ∈ I ∩ Ioo (x - δ) (x + δ), ∀ v ∈ I ∩ Ioo (x - δ) (x + δ),
        ENNReal.ofReal |f u - f v| ≤ β := by
  obtain ⟨δ, hδ, hb⟩ := interval_lt_iff.mp h
  refine ⟨δ, hδ, hb, fun u hu v hv => ?_⟩
  simpa only [edist_dist, Real.dist_eq] using (pair_le f hu hv).trans hb.le

abbrev LocalPairBoundBelowAnIntermediateThreshold := @p402_l19

theorem p402_l24 (f : ℝ → ℝ) (I : Set ℝ) {x y δ : ℝ} (hδ : 0 < δ)
    (hy : y ∈ Ioo (x - δ) (x + δ)) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ Ioo (y - r) (y + r) ⊆ Ioo (x - δ) (x + δ) ∧
      OscillationWithin f I y ≤ OscillationOn f (I ∩ Ioo (y - r) (y + r)) ∧
      OscillationOn f (I ∩ Ioo (y - r) (y + r)) ≤ OscillationOn f (I ∩ Ioo (x - δ) (x + δ)) := by
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hy)
  let r := min s (δ / 2)
  have hr : 0 < r := lt_min hs (half_pos hδ)
  have hinc : Ioo (y - r) (y + r) ⊆ Ioo (x - δ) (x + δ) := by
    rw [← Real.ball_eq_Ioo]
    exact (Metric.ball_subset_ball (min_le_left _ _)).trans hsub
  exact ⟨r, hr, (min_le_right _ _).trans_lt (half_lt_self hδ), hinc, le_interval f I y hr,
    Metric.ediam_mono (image_mono (inter_subset_inter_right I hinc))⟩

abbrev RecenterInsideAnOscillationInterval := @p402_l24

theorem theorem_6_27 (f : ℝ → ℝ) (I : Set ℝ) (γ : ℝ≥0∞) :
    IsOpen {x | OscillationWithin f I x < γ} ∧ IsClosed {x | γ ≤ OscillationWithin f I x} := by
  have ho : IsOpen {x | OscillationWithin f I x < γ} := by
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨β, hβ, hγ⟩ := exists_between (show OscillationWithin f I x < γ from hx)
    obtain ⟨δ, hδ, hb, _⟩ := p402_l19 hβ
    refine ⟨δ, hδ, ?_⟩
    rw [Real.ball_eq_Ioo]
    intro y hy
    obtain ⟨_, _, _, _, h₁, h₂⟩ := p402_l24 f I hδ hy
    exact (h₁.trans h₂).trans_lt (hb.trans hγ)
  refine ⟨ho, ?_⟩
  have he : {x | γ ≤ OscillationWithin f I x} = {x | OscillationWithin f I x < γ}ᶜ := by
    ext x
    simp
  rw [he]
  exact ho.isClosed_compl

abbrev OscillationSublevelsOpenSuperlevelsClosed := theorem_6_27

theorem theorem_6_27_relative (f : ℝ → ℝ) {I : Set ℝ} (hI : IsClosed I) (γ : ℝ≥0∞) :
    IsOpen {x : I | OscillationWithin f I x < γ} ∧
      IsClosed {x : I | γ ≤ OscillationWithin f I x} ∧
      IsClosed (I ∩ {x | γ ≤ OscillationWithin f I x}) := by
  obtain ⟨ho, hc⟩ := theorem_6_27 f I γ
  exact ⟨ho.preimage continuous_subtype_val, hc.preimage continuous_subtype_val, hI.inter hc⟩

abbrev OscillationLevelSetsInClosedDomain := @theorem_6_27_relative

theorem p403_l04 (f : ℝ → ℝ) {I : Set ℝ} (hI : IsClosed I) (γ : ℝ≥0∞) :
    I \ (I ∩ {x | OscillationWithin f I x < γ}) = I ∩ {x | γ ≤ OscillationWithin f I x} ∧
      IsClosed (I \ (I ∩ {x | OscillationWithin f I x < γ})) := by
  have he : I \ (I ∩ {x | OscillationWithin f I x < γ}) =
      I ∩ {x | γ ≤ OscillationWithin f I x} := by
    ext x
    by_cases hx : x ∈ I <;> simp [hx]
  refine ⟨he, ?_⟩
  rw [he]
  exact (theorem_6_27_relative f hI γ).2.2

abbrev RelativeComplementIsClosedOscillationSuperlevel := @p403_l04

/-- The constant zero function on `[0,1]` rules out ambient openness of the trace. -/
theorem theorem_6_27_counterexample :
    ¬ IsOpen (Icc (0 : ℝ) 1 ∩
      {x | OscillationWithin (fun _ => 0) (Icc 0 1) x < 1}) := by
  have he : Icc (0 : ℝ) 1 ∩ {x | OscillationWithin (fun _ => 0) (Icc 0 1) x < 1} =
      Icc (0 : ℝ) 1 := by
    refine inter_eq_left.mpr fun x hx => ?_
    exact ((theorem_6_25 (f := fun _ => 0) hx).mp continuousWithinAt_const).trans_lt zero_lt_one
  rw [he]
  intro ho
  have hz : (0 : ℝ) ∈ interior (Icc (0 : ℝ) 1) := by
    rw [ho.interior_eq]
    exact ⟨le_rfl, zero_le_one⟩
  rw [interior_Icc] at hz
  exact lt_irrefl _ hz.1

abbrev OscillationSublevelTraceNeedNotBeOpen := theorem_6_27_counterexample

end

end Bruckner.ElementaryRealAnalysis.Chapter06
