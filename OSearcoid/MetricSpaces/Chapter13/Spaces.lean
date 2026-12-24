import OSearcoid.MetricSpaces.Chapter13.Barriers
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UniformSpace.Equiv

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter13

open Set Function Metric Filter Bornology Chapter04 Chapter07 Chapter09
open scoped Topology
variable {X Y Z : Type*} [source : MetricSpace X] [target : MetricSpace Y] [MetricSpace Z]

def definition_13_6_1_topological (X Y : Type*) [MetricSpace X] [MetricSpace Y] :=
  Nonempty (X ≃ₜ Y)
abbrev HomeomorphicSpaces := definition_13_6_1_topological

def definition_13_6_1_uniform (X Y : Type*) [MetricSpace X] [MetricSpace Y] :=
  Nonempty (X ≃ᵤ Y)
abbrev UniformlyEquivalentSpaces := definition_13_6_1_uniform

def definition_13_6_1_lipschitz (X Y : Type*) [MetricSpace X] [MetricSpace Y] :=
  ∃ pairing : X ≃ Y, hasConstant pairing ∧ hasConstant pairing.symm
abbrev LipschitzEquivalentSpaces := definition_13_6_1_lipschitz

theorem p256_l34 (pairing : X ≃ᵢ Y) : LipschitzEquivalentSpaces X Y :=
  ⟨pairing.toEquiv, ⟨1, example_9_4_4 pairing.isometry⟩,
    ⟨1, example_9_4_4 pairing.symm.isometry⟩⟩
abbrev SurjectiveIsometriesAreLipschitzEquivalences := @p256_l34

theorem p256_l36 (same : LipschitzEquivalentSpaces X Y) : UniformlyEquivalentSpaces X Y := by
  obtain ⟨pairing, ⟨_, forward⟩, ⟨_, backward⟩⟩ := same
  exact ⟨{ toEquiv := pairing
           uniformContinuous_toFun := (asLipschitz forward).uniformContinuous
           uniformContinuous_invFun := (asLipschitz backward).uniformContinuous }⟩
abbrev BiLipschitzCorrespondenceGivesAUniformEquivalence := @p256_l36

theorem p256_l37 (same : UniformlyEquivalentSpaces X Y) : HomeomorphicSpaces X Y := by
  obtain ⟨pairing⟩ := same
  exact ⟨pairing.toHomeomorph⟩
abbrev UniformEquivalenceOfSpacesImpliesHomeomorphism := @p256_l37

theorem p257_l04_topological {T : Type*} {d e : MetricSpace T}
    (same : TopologicallyEquivalent d e) : @HomeomorphicSpaces T T d e :=
  ⟨@Homeomorph.mk T T (underlyingTopology d) (underlyingTopology e) (Equiv.refl T)
    (corollary_13_1_3_iv.mp same).1 (corollary_13_1_3_iv.mp same).2⟩
abbrev CompatibleMetricsGiveHomeomorphicSpacesViaIdentity := @p257_l04_topological

theorem p257_l04_uniform {T : Type*} {d e : MetricSpace T}
    (same : UniformlyEquivalent d e) : @UniformlyEquivalentSpaces T T d e :=
  ⟨@UniformEquiv.mk T T d.toUniformSpace e.toUniformSpace (Equiv.refl T) same.1 same.2⟩
abbrev UniformMetricEquivalenceGivesAUniformIdentityPairing := @p257_l04_uniform

theorem p257_l04_lipschitz {T : Type*} {d e : MetricSpace T}
    (same : LipschitzEquivalent d e) : @LipschitzEquivalentSpaces T T d e :=
  ⟨Equiv.refl T, same.1, same.2⟩
abbrev LipschitzMetricEquivalenceGivesABiLipschitzIdentity := @p257_l04_lipschitz

theorem theorem_13_6_2_i_open (h : X ≃ₜ Y) (S : Set X) : IsOpen (h '' S) ↔ IsOpen S :=
  h.isOpen_image
abbrev HomeomorphismsIdentifyOpenSubsets := @theorem_13_6_2_i_open

theorem theorem_13_6_2_i_closed (h : X ≃ₜ Y) (S : Set X) : IsClosed (h '' S) ↔ IsClosed S :=
  h.isClosed_image
abbrev HomeomorphismsIdentifyClosedSubsets := @theorem_13_6_2_i_closed

theorem theorem_13_6_2_i_dense (h : X ≃ₜ Y) (S : Set X) : Dense (h '' S) ↔ Dense S := by
  rw [dense_iff_closure_eq, dense_iff_closure_eq, ← h.image_closure]
  constructor
  · intro full
    apply eq_univ_of_forall
    intro x
    obtain ⟨y, inClosure, sameImage⟩ : h x ∈ h '' closure S := by rw [full]; trivial
    exact h.injective sameImage ▸ inClosure
  intro full
  rw [full, image_univ, h.surjective.range_eq]
abbrev HomeomorphismsIdentifyDenseSubsets := @theorem_13_6_2_i_dense

theorem theorem_13_6_2_i_compact (h : X ≃ₜ Y) (S : Set X) :
    IsCompact (h '' S) ↔ IsCompact S := h.isCompact_image
abbrev HomeomorphismsIdentifyCompactSubsets := @theorem_13_6_2_i_compact

theorem theorem_13_6_2_i_local (h : X ≃ₜ Y) (S : Set X) :
    LocallyCompactSpace S ↔ LocallyCompactSpace (h '' S) :=
  (h.image S).locallyCompactSpace_iff
abbrev HomeomorphismsIdentifyLocallyCompactSubspaces := @theorem_13_6_2_i_local

theorem theorem_13_6_2_i_connected (h : X ≃ₜ Y) (S : Set X) :
    IsPreconnected (h '' S) ↔ IsPreconnected S := h.isPreconnected_image
abbrev HomeomorphismsIdentifyConnectedSubsetsIncludingTheEmptySet := @theorem_13_6_2_i_connected

theorem theorem_13_6_2_i_limits (h : X ≃ₜ Y) (x : ℕ → X) (a : X) :
    Tendsto (h ∘ x) atTop (𝓝 (h a)) ↔ Tendsto x atTop (𝓝 a) := by
  refine ⟨fun limit => ?_, fun limit => (h.continuous.tendsto _).comp limit⟩
  simpa [Function.comp_def] using (h.symm.continuous.tendsto _).comp limit
abbrev HomeomorphismsIdentifySequencesWithTheirLimits := @theorem_13_6_2_i_limits

theorem theorem_13_6_2_i_domain (h : X ≃ₜ Y) (f : X → Z) :
    Continuous (f ∘ h.symm) ↔ Continuous f := h.symm.comp_continuous_iff'
abbrev TransportContinuousMapsAlongTheInverseHomeomorphism := @theorem_13_6_2_i_domain

theorem theorem_13_6_2_i_target (h : X ≃ₜ Y) (f : Z → X) :
    Continuous (h ∘ f) ↔ Continuous f := h.comp_continuous_iff
abbrev TransportContinuousMapsAlongTheForwardHomeomorphism := @theorem_13_6_2_i_target

theorem theorem_13_6_2_ii_cauchy (h : X ≃ᵤ Y) (x : ℕ → X) :
    CauchySeq (h ∘ x) ↔ CauchySeq x := by
  refine ⟨fun cauchy => ?_, h.uniformContinuous.comp_cauchySeq⟩
  simpa [Function.comp_def] using h.symm.uniformContinuous.comp_cauchySeq cauchy
abbrev UniformEquivalencesIdentifyCauchySequences := @theorem_13_6_2_ii_cauchy

theorem theorem_13_6_2_ii_total (h : X ≃ᵤ Y) (S : Set X) :
    TotallyBounded (h '' S) ↔ TotallyBounded S := totallyBounded_image_iff h.isUniformInducing
abbrev UniformEquivalencesIdentifyTotallyBoundedSubsets := @theorem_13_6_2_ii_total

theorem theorem_13_6_2_ii_complete (h : X ≃ᵤ Y) (S : Set X) :
    IsComplete (h '' S) ↔ IsComplete S := isComplete_image_iff h.isUniformInducing
abbrev UniformEquivalencesIdentifyCompleteSubsets := @theorem_13_6_2_ii_complete

theorem theorem_13_6_2_ii_domain (h : X ≃ᵤ Y) (f : X → Z) :
    UniformContinuous (f ∘ h.symm) ↔ UniformContinuous f := by
  refine ⟨fun regular => ?_, fun regular => regular.comp h.symm.uniformContinuous⟩
  simpa [Function.comp_def] using regular.comp h.uniformContinuous
abbrev TransportUniformMapsAlongTheInverseUniformEquivalence := @theorem_13_6_2_ii_domain

theorem theorem_13_6_2_ii_target (h : X ≃ᵤ Y) (f : Z → X) :
    UniformContinuous (h ∘ f) ↔ UniformContinuous f := by
  refine ⟨fun regular => ?_, fun regular => h.uniformContinuous.comp regular⟩
  simpa [Function.comp_def] using h.symm.uniformContinuous.comp regular
abbrev TransportUniformMapsAlongTheForwardUniformEquivalence := @theorem_13_6_2_ii_target

variable (h : X ≃ Y) (forward : hasConstant h) (reverse : hasConstant h.symm)
include forward reverse

theorem theorem_13_6_2_iii_bounded (S : Set X) :
    IsBounded (h '' S) ↔ IsBounded S := by
  obtain ⟨_, bound⟩ := forward
  obtain ⟨_, back⟩ := reverse
  refine ⟨fun bounded => ?_, (asLipschitz bound).isBounded_image⟩
  simpa [image_image, Function.comp_def] using (asLipschitz back).isBounded_image bounded
abbrev BiLipschitzMapsIdentifyBoundedSubsets := @theorem_13_6_2_iii_bounded

private theorem nearestTransport (nearest : definition_7_11_2 X) : definition_7_11_2 Y := by
  apply Chapter12.theorem_12_6_1_ii.mpr
  intro S closed bounded
  have backBound := (asLipschitz reverse.choose_spec).isBounded_image bounded
  have backClosed : IsClosed (h.symm '' S) := by
    rw [h.image_symm_eq_preimage]
    exact closed.preimage (asLipschitz forward.choose_spec).continuous
  have compact := Chapter12.theorem_12_6_1_ii.mp nearest _ backClosed backBound
  simpa [image_image, Function.comp_def] using compact.image (asLipschitz forward.choose_spec).continuous

theorem theorem_13_6_2_iii_nearest (S : Set X) :
    definition_7_11_2 S ↔ definition_7_11_2 (h '' S) := by
  let pairing := h.image S
  have first : hasConstant pairing :=
    ⟨_, forward.choose_spec.1, fun x y => forward.choose_spec.2 x.val y.val⟩
  have second : hasConstant pairing.symm :=
    ⟨_, reverse.choose_spec.1, fun x y => reverse.choose_spec.2 x.val y.val⟩
  exact ⟨nearestTransport pairing first second, nearestTransport pairing.symm second first⟩
abbrev BiLipschitzMapsIdentifyProperSubspaces := @theorem_13_6_2_iii_nearest

theorem theorem_13_6_2_iii_domain (f : X → Z) : hasConstant (f ∘ h.symm) ↔ hasConstant f := by
  refine ⟨fun regular => ?_, fun regular => lipschitzCompose regular reverse⟩
  have roundTrip : hasConstant ((f ∘ h.symm) ∘ h) := lipschitzCompose regular forward
  simpa [Function.comp_def] using roundTrip
abbrev TransportLipschitzMapsAlongTheInversePairing := @theorem_13_6_2_iii_domain

theorem theorem_13_6_2_iii_target (f : Z → X) : hasConstant (h ∘ f) ↔ hasConstant f := by
  refine ⟨fun regular => ?_, fun regular => lipschitzCompose forward regular⟩
  have roundTrip : hasConstant (h.symm ∘ (h ∘ f)) := lipschitzCompose reverse regular
  simpa [Function.comp_def] using roundTrip
abbrev TransportLipschitzMapsAlongTheForwardPairing := @theorem_13_6_2_iii_target

omit forward reverse in
theorem example_13_6_3 (pairing : X ≃ₜ Y) [BaireSpace X] : BaireSpace Y :=
  pairing.symm.isOpenEmbedding.baireSpace
abbrev HomeomorphicCopiesOfBaireSpacesAreBaire := @example_13_6_3

omit forward reverse in
theorem p258_l05 [CompleteSpace X] {S : Set X} (opened : IsOpen S) : BaireSpace S :=
  Chapter10.example_10_11_5_open opened
abbrev TheBairePropertyHoldsOnOpenPartsOfCompleteSpaces := @p258_l05

omit forward reverse in
theorem example_13_6_4 [CompleteSpace X] : ¬ HomeomorphicSpaces ℚ X := by
  rintro ⟨pairing⟩
  exact Chapter10.p202_l36 Chapter10.p202_l33.1 (example_13_6_3 pairing.symm)
abbrev RationalsAreNotHomeomorphicToAnyCompleteMetricSpace := @example_13_6_4

end OSearcoid.MetricSpaces.Chapter13
