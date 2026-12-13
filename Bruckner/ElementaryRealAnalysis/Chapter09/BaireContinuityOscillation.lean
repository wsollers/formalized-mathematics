import Bruckner.ElementaryRealAnalysis.Chapter06.BorelExercises
import Bruckner.ElementaryRealAnalysis.Chapter06.ContinuitySets
import Bruckner.ElementaryRealAnalysis.Chapter09.BaireContinuityBands
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.GDelta.MetrizableSpace

/-! §9.8, pp. 587–589. Both applications of category are relative. Open
pieces replace subintervals so that the same proof works on closed subsets.
Only the limit is extended to use Chapter 6's oscillation notation, which
always intersects the test intervals with the original domain. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter Chapter06
open scoped Topology ENNReal

noncomputable section

abbrev p609_l30 (g : ℝ → ℝ) (I : Set ℝ) (n : ℕ) : Set I :=
  {x : I | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ OscillationWithin g I x.val}

abbrev RelativeOscillationThreshold := p609_l30

theorem p610_l04 (g : ℝ → ℝ) (I : Set ℝ) :
    (∀ n, IsClosed (p609_l30 g I n)) ∧
      {x : I | ¬ ContinuousAt (I.restrict g) x} = ⋃ n, p609_l30 g I n := by
  refine ⟨fun n => (theorem_6_27 g I (ENNReal.ofReal (1 / ((n : ℝ) + 1)))).2.preimage
    continuous_subtype_val, ?_⟩
  ext x
  have hc : ContinuousWithinAt g I x.val ↔ ContinuousAt (I.restrict g) x :=
    continuousWithinAt_iff_continuousAt_restrict g x.property
  have hd : x.val ∈ {y | y ∈ I ∧ ¬ ContinuousWithinAt g I y} ↔
      x.val ∈ ⋃ n, p404_l46 g I n := by rw [(p405_l10 g I).1]
  simpa only [p404_l46, p609_l30, mem_iUnion, mem_inter_iff, mem_setOf_eq,
    x.property, true_and, hc] using hd

abbrev RelativeDiscontinuitiesAreClosedThresholdUnion := p610_l04

theorem p610_l06 {I : Set ℝ} [BaireSpace I] (g : ℝ → ℝ) {J : Set I}
    (ho : IsOpen J) (hne : J.Nonempty) (hd : ∀ x ∈ J, ¬ ContinuousAt (I.restrict g) x) :
    ∃ (n : ℕ) (H : Set I), H ⊆ J ∧ IsOpen H ∧ H.Nonempty ∧ H ⊆ p609_l30 g I n := by
  let E (n : ℕ) : Set J := (Subtype.val : J → I) ⁻¹' p609_l30 g I n
  obtain ⟨hc, he⟩ := p610_l04 g I
  have hE : ∀ n, IsClosed (E n) := fun n => (hc n).preimage continuous_subtype_val
  have hcover : (⋃ n, E n) = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : x.val ∈ {y : I | ¬ ContinuousAt (I.restrict g) y} := hd x.val x.property
    rw [he] at hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨n, hn⟩
  letI : BaireSpace J := ho.baireSpace
  letI : Nonempty J := hne.to_subtype
  obtain ⟨n, hn⟩ := nonempty_interior_of_iUnion_of_closed hE hcover
  refine ⟨n, (Subtype.val : J → I) '' interior (E n), ?_,
    ho.isOpenMap_subtype_val _ isOpen_interior, hn.image _, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · rintro _ ⟨x, hx, rfl⟩
    exact show x ∈ E n from interior_subset hx

abbrev DiscontinuousOpenPieceHasPositiveOscillationSubpiece := @p610_l06

theorem p610_l07 {I : Set ℝ} (g : ℝ → ℝ) {n : ℕ} {K : Set I}
    (ho : IsOpen K) (hne : K.Nonempty) (hK : K ⊆ p609_l30 g I n) :
    ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ Metric.ediam (I.restrict g '' K) := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  have hl : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ OscillationWithin g I x.val := hK hx
  refine hl.trans ((OscillationBounds.le_interval g I x.val hr).trans (Metric.ediam_mono ?_))
  rintro _ ⟨y, ⟨hy, hyr⟩, rfl⟩
  rw [← Real.ball_eq_Ioo] at hyr
  exact ⟨⟨y, hy⟩, hball (show (⟨y, hy⟩ : I) ∈ Metric.ball x r from hyr), rfl⟩

abbrev OscillationLowerBoundForcesLargeImageDiameter := @p610_l07

/-- The width of a range band need not bound the diameter of its preimage,
even in a region where the point oscillation is at least one everywhere. -/
theorem p610_l17_counterexample :
    ∃ (g : ℝ → ℝ) (a b : ℝ), a < b ∧ b - a < 1 ∧
      (∀ x, 1 ≤ OscillationWithin g univ x) ∧ 1 ≤ Metric.ediam (g ⁻¹' Ioo a b) := by
  let g := Chapter05.RealCharacteristic Chapter04.RationalPoints
  refine ⟨g, 3 / 4, 5 / 4, by norm_num, by norm_num, ?_, ?_⟩
  · intro x
    unfold OscillationWithin definition_6_26
    refine le_iInf fun r => le_iInf fun hr => ?_
    obtain ⟨⟨u, hu, huq⟩, ⟨v, hv, hvq⟩⟩ := Chapter04.example_4_2_5.2
      (x - r) (x + r) ((sub_lt_self _ hr).trans (lt_add_of_pos_right _ hr))
    have h := OscillationBounds.pair_le (I := univ ∩ Ioo (x - r) (x + r))
      (x := u) (y := v) g ⟨mem_univ _, hu⟩ ⟨mem_univ _, hv⟩
    have h₁ : g u = 1 := (Chapter05.p318_l33 u).1 huq
    have h₀ : g v = 0 := (Chapter05.p318_l33 v).2 hvq
    simpa only [h₁, h₀, edist_dist, Real.dist_eq, sub_zero, abs_one,
      ENNReal.ofReal_one] using h
  · have hmem (x : ℝ) (hx : x ∈ Chapter04.RationalPoints) :
        x ∈ g ⁻¹' Ioo (3 / 4) (5 / 4) := by
      have hg : g x = 1 := (Chapter05.p318_l33 x).1 hx
      change g x ∈ Ioo (3 / 4) (5 / 4)
      rw [hg]
      exact ⟨by norm_num, by norm_num⟩
    simpa only [edist_dist, Real.dist_eq, sub_zero, abs_one, ENNReal.ofReal_one] using
      Metric.edist_le_ediam_of_mem (hmem 1 ⟨1, Rat.cast_one⟩) (hmem 0 ⟨0, Rat.cast_zero⟩)

abbrev NarrowRangeBandCanHaveWidePreimage := p610_l17_counterexample

theorem p610_l17_corrected {I : Set ℝ} (g : ℝ → ℝ) {n : ℕ} {H : Set I}
    (hH : H ⊆ p609_l30 g I n) {a b : ℝ} (hw : b - a < 1 / ((n : ℝ) + 1)) :
    Metric.ediam (I.restrict g '' ((I.restrict g ⁻¹' Ioo a b) ∩ H)) <
        ENNReal.ofReal (1 / ((n : ℝ) + 1)) ∧
      interior ((I.restrict g ⁻¹' Ioo a b) ∩ H) = ∅ := by
  let B := (I.restrict g ⁻¹' Ioo a b) ∩ H
  have hsub : I.restrict g '' B ⊆ Ioo a b := image_subset_iff.mpr inter_subset_left
  have hsmall : Metric.ediam (I.restrict g '' B) < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
    refine (Metric.ediam_mono hsub).trans_lt ?_
    rw [Real.ediam_Ioo]
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    exact (ENNReal.ofReal_lt_ofReal_iff hp).mpr hw
  refine ⟨hsmall, not_nonempty_iff_eq_empty.mp fun hn => ?_⟩
  have hlarge := p610_l07 g isOpen_interior hn
    (interior_subset.trans (inter_subset_right.trans hH))
  exact hsmall.not_ge (hlarge.trans (Metric.ediam_mono (image_mono interior_subset)))

abbrev NarrowImagePreimageHasEmptyInteriorAtHighOscillation := @p610_l17_corrected

variable {I : Set ℝ} {G : ℕ → I → ℝ} {g : I → ℝ}

/-- No regularity off `I` is required, even for the approximating sequence. -/
theorem theorem_9_39_baire [BaireSpace I] (hG : ∀ n, Continuous (G n))
    (hlim : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (g x))) :
    Dense {x | ContinuousAt g x} ∧ IsGδ {x | ContinuousAt g x} ∧
      {x | ContinuousAt g x} ∈ residual I := by
  let f := Function.extend (Subtype.val : I → ℝ) g (fun _ => 0)
  have he : I.restrict f = g :=
    funext fun x => Subtype.val_injective.extend_apply g (fun _ => 0) x
  have hd : Dense {x | ContinuousAt g x} := by
    apply dense_iff_inter_open.mpr
    intro J ho hne
    by_contra hmiss
    have hn : ∀ x ∈ J, ¬ ContinuousAt (I.restrict f) x := by
      rw [he]
      exact fun x hx hc => hmiss ⟨x, hx, hc⟩
    obtain ⟨n, H, _, hH, hHne, hosc⟩ := p610_l06 f ho hne hn
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨K, hKH, hK, hKne, hsmall⟩ := p610_l35 hG hlim hH hHne hp
    have hlarge := p610_l07 f hK hKne (hKH.trans hosc)
    rw [he] at hlarge
    exact hsmall.not_ge hlarge
  have hδ := IsGδ.setOf_continuousAt g
  exact ⟨hd, hδ, residual_of_dense_Gδ hδ hd⟩

abbrev PointwiseLimitContinuityOnBaireSubspace := @theorem_9_39_baire

private theorem intervalGDelta (hI : I.OrdConnected) : IsGδ I := by
  have h := exercise_6_6_1_d {I} (finite_singleton I) (by
    intro J hJ
    rw [mem_singleton_iff] at hJ
    rw [hJ]
    exact hI)
  rwa [sUnion_singleton] at h

theorem theorem_9_39 (hI : I.OrdConnected) (hG : ∀ n, Continuous (G n))
    (hlim : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (g x))) :
    Dense {x | ContinuousAt g x} ∧ IsGδ {x | ContinuousAt g x} := by
  letI : BaireSpace I := (intervalGDelta hI).baireSpace_of_t2Space_locallyCompactSpace
  obtain ⟨hd, hδ, _⟩ := theorem_9_39_baire hG hlim
  exact ⟨hd, hδ⟩

abbrev PointwiseLimitHasDenseGDeltaOfContinuity := @theorem_9_39

theorem p610_l42 (hI : I.OrdConnected) (hG : ∀ n, Continuous (G n))
    (hlim : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (g x))) :
    {x | ContinuousAt g x} ∈ residual I ∧
      ∀ a : ℝ, IsFσ {x | a < g x} ∧ IsFσ {x | g x < a} := by
  obtain ⟨hd, hδ⟩ := theorem_9_39 hI hG hlim
  exact ⟨residual_of_dense_Gδ hδ hd, p610_l42_levels hG hlim⟩

abbrev ResidualContinuityAndFSigmaStrictLevels := @p610_l42

/-- Even relative closedness suffices, and the empty restriction is harmless. -/
theorem p611_l04 (hI : I.OrdConnected) (hG : ∀ n, Continuous (G n))
    (hlim : ∀ x, Tendsto (fun n => G n x) atTop (𝓝 (g x)))
    {P : Set ℝ} (hPI : P ⊆ I) (hP : IsClosed ((Subtype.val : I → ℝ) ⁻¹' P)) :
    Dense {x | ContinuousAt (g ∘ inclusion hPI) x} ∧
      IsGδ {x | ContinuousAt (g ∘ inclusion hPI) x} := by
  obtain ⟨C, hC, he⟩ := hP.image_val
  rw [Subtype.image_preimage_val, inter_eq_right.mpr hPI] at he
  have hδ : IsGδ P := by
    rw [he]
    exact hC.isGδ.inter (intervalGDelta hI)
  letI : BaireSpace P := hδ.baireSpace_of_t2Space_locallyCompactSpace
  obtain ⟨hd, hg, _⟩ := theorem_9_39_baire
    (G := fun n => G n ∘ inclusion hPI) (g := g ∘ inclusion hPI)
    (fun n => (hG n).comp (continuous_inclusion hPI)) (fun x => hlim (inclusion hPI x))
  exact ⟨hd, hg⟩

abbrev PointwiseLimitOnRelativelyClosedSubset := @p611_l04

end

end Bruckner.ElementaryRealAnalysis.Chapter09
