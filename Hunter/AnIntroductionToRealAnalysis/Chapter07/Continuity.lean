import Hunter.AnIntroductionToRealAnalysis.Chapter07.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter07

open Filter Set Topology

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem p105_l07 (c : X) : c ∈ derivedSet (univ : Set X) ↔ (𝓝[≠] c).NeBot := by
  rw [mem_derivedSet, accPt_principal_iff_nhdsWithin, ← compl_eq_univ_sdiff]

abbrev NontrivialPuncture := @p105_l07

theorem definition_7_43 {c : X} (_hc : c ∈ derivedSet (univ : Set X)) (f : X → Y) (y : Y) :
    Tendsto f (𝓝[≠] c) (𝓝 y) ↔ ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ x,
      0 < dist x c → dist x c < δ → dist (f x) y < ε := by
  simp only [Metric.tendsto_nhdsWithin_nhds, mem_compl_iff, mem_singleton_iff, dist_pos]

abbrev MetricPuncturedLimit := @definition_7_43

theorem p105_l07_extension {c : X} {f g : X → Y} (y : Y) (h : EqOn f g {c}ᶜ) :
    Tendsto f (𝓝[≠] c) (𝓝 y) ↔ Tendsto g (𝓝[≠] c) (𝓝 y) :=
  tendsto_congr' (eventuallyEq_nhdsWithin_of_eqOn h)

abbrev IgnoreMissingDomainValue := @p105_l07_extension

theorem p105_l13 (c : X) (f : X → Y) (y : Y) :
    Tendsto f (𝓝[≠] c) (𝓝 y) ↔
      ∀ W ∈ 𝓝 y, ∃ U ∈ 𝓝 c, MapsTo f (U \ {c}) W := by
  rw [tendsto_def]
  exact forall₂_congr fun _ _ => mem_nhdsWithin_iff_exists_mem_nhds_inter

abbrev PuncturedNeighborhoodMapping := @p105_l13

theorem definition_7_44 (f : X → Y) (c : X) :
    ContinuousAt f c ↔ ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ x,
      dist x c < δ → dist (f x) (f c) < ε := Metric.continuousAt_iff

abbrev MetricPointContinuity := @definition_7_44

theorem p105_l18 (f : X → Y) : Continuous f ↔ ∀ c, ContinuousAt f c :=
  continuous_iff_continuousAt

abbrev GlobalByPointContinuity := @p105_l18

theorem p105_l19 (f : X → Y) (c : X) :
    ContinuousAt f c ↔ ∀ W ∈ 𝓝 (f c), ∃ U ∈ 𝓝 c, MapsTo f U W := by
  rw [ContinuousAt, tendsto_def]
  constructor
  · exact fun h W hw => ⟨f ⁻¹' W, h W hw, fun _ hx => hx⟩
  · intro h W hw
    obtain ⟨U, hu, hs⟩ := h W hw
    exact mem_of_superset hu hs

abbrev NeighborhoodMappingCriterion := @p105_l19

theorem example_7_45 (f : E 2 → ℝ) (c : E 2) :
    ContinuousAt f c ↔ ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ x,
      ‖x - c‖ < δ → |f x - f c| < ε := by
  simp only [definition_7_44, dist_eq_norm, Real.norm_eq_abs]

abbrev ScalarFieldContinuity := example_7_45

theorem p105_l25_corrected (f : E 2 → ℝ) (c : E 2) :
    ContinuousAt f c ↔ ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ x : E 2,
      √((x 0 - c 0) ^ 2 + (x 1 - c 1) ^ 2) < δ → |f x - f c| < ε := by
  simp only [definition_7_44, example_7_4, Real.dist_eq]

abbrev ScalarFieldCoordinateTest := p105_l25_corrected

theorem example_7_46_counterexample :
    ∃ f : ℝ → E 2, (∀ ε > (0 : ℝ), ∃ δ > 0, ∀ x : ℝ,
      |x - 0| < δ → √((f x 0 - f 0 0) ^ 2 + (f x 0 - f 0 0) ^ 2) < ε) ∧
      ¬ ContinuousAt f 0 := by
  let f : ℝ → E 2 := fun t => WithLp.toLp 2 ![0, if t = 0 then 0 else 1]
  refine ⟨f, fun ε hε => ⟨1, zero_lt_one, fun x _ => ?_⟩, ?_⟩
  · simpa [f, PiLp.toLp_apply] using hε
  · intro h
    obtain ⟨δ, hδ, hd⟩ := (definition_7_44 f 0).mp h 1 zero_lt_one
    have hp : 0 < δ / 2 := half_pos hδ
    have ht := hd (δ / 2) (by rw [Real.dist_eq, sub_zero, abs_of_pos hp]; linarith)
    rw [example_7_4] at ht
    norm_num [f, PiLp.toLp_apply, hp.ne'] at ht

abbrev InvisibleSecondCoordinateJump := example_7_46_counterexample

theorem example_7_46_corrected (f : ℝ → E 2) (c : ℝ) :
    (ContinuousAt f c ↔ ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ x,
      |x - c| < δ → ‖f x - f c‖ < ε) ∧
    (ContinuousAt f c ↔ ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ x,
      |x - c| < δ → √((f x 0 - f c 0) ^ 2 + (f x 1 - f c 1) ^ 2) < ε) := by
  constructor
  · simp only [definition_7_44, dist_eq_norm, Real.norm_eq_abs]
  · simp only [definition_7_44, Real.dist_eq, example_7_4]

abbrev PlaneCurveContinuity := example_7_46_corrected

theorem example_7_47 {n m : ℕ} (f : E n → E m) (c : E n) :
    ContinuousAt f c ↔ ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ x,
      ‖x - c‖ < δ → ‖f x - f c‖ < ε := by
  simp only [definition_7_44, dist_eq_norm]

abbrev EuclideanMapContinuity := @example_7_47

def definition_7_48 (f : X → Y) (c : X) : Prop :=
  ∀ u : ℕ → X, Tendsto u atTop (𝓝 c) → Tendsto (f ∘ u) atTop (𝓝 (f c))

abbrev SequencePreservationAt := @definition_7_48

theorem proposition_7_49 (f : X → Y) (c : X) :
    definition_7_48 f c ↔ ContinuousAt f c :=
  tendsto_nhds_iff_seq_tendsto.symm

abbrev ContinuityBySequences := @proposition_7_49

theorem definition_7_50 (f : X → Y) :
    UniformContinuous f ↔ ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ x y,
      dist x y < δ → dist (f x) (f y) < ε := Metric.uniformContinuous_iff

abbrev OneModulusForAllPairs := @definition_7_50

theorem theorem_7_51 (f : X → Y) :
    Continuous f ↔ ∀ W, IsOpen W → IsOpen (f ⁻¹' W) := continuous_def

abbrev MetricOpenPreimageCriterion := @theorem_7_51

theorem p106_l31 {S : Set X} (hs : IsCompact S) {f : X → Y} (hf : ContinuousOn f S) :
    IsCompact (f '' S) := hs.image_of_continuousOn hf

abbrev RestrictedCompactImage := @p106_l31

theorem theorem_7_52 [CompactSpace X] {f : X → Y} (hf : Continuous f) :
    IsCompact (range f) := isCompact_range hf

abbrev MetricCompactRange := @theorem_7_52

theorem p106_l35 {S : Set X} (hs : IsCompact S) {f : X → Y} (hf : ContinuousOn f S) :
    UniformContinuousOn f S := hs.uniformContinuousOn_of_continuous hf

abbrev CompactSetUniformContinuity := @p106_l35

theorem theorem_7_53 [CompactSpace X] {f : X → Y} (hf : Continuous f) :
    UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf

abbrev MetricHeineCantor := @theorem_7_53

end Hunter.AnIntroductionToRealAnalysis.Chapter07
