import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Basic

noncomputable section
namespace Lee.IntroductionToSmoothManifolds.AppendixA

open Topology Filter

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem exercise_A_1_a (F : X → Y) : Continuous F ↔ ∀ A, F '' closure A ⊆ closure (F '' A) :=
  continuous_iff_image_closure_subset_closure_image
abbrev ContinuityByClosures := @exercise_A_1_a

theorem exercise_A_1_b (F : X → Y) : Continuous F ↔ ∀ B, F ⁻¹' interior B ⊆ interior (F ⁻¹' B) :=
  continuous_iff_preimage_interior_subset_interior_preimage
abbrev ContinuityByInteriors := @exercise_A_1_b

theorem exercise_A_1 (F : X → Y) :
    (Continuous F ↔ ∀ A, F '' closure A ⊆ closure (F '' A)) ∧
    (Continuous F ↔ ∀ B, F ⁻¹' interior B ⊆ interior (F ⁻¹' B)) :=
  ⟨exercise_A_1_a F, exercise_A_1_b F⟩
abbrev EquivalentContinuityTests := @exercise_A_1

theorem exercise_A_2_a : Continuous (id : X → X) := continuous_id
abbrev IdentityContinuous := @exercise_A_2_a

theorem exercise_A_2_b (F : X → Y) (h : ∀ x y, F x = F y) : Continuous F := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [show F = fun _ => F x from funext fun y => h y x]
  exact continuousAt_const
abbrev ConstantContinuous := @exercise_A_2_b

theorem exercise_A_2_c {F : X → Y} {G : Y → Z} (hF : Continuous F) (hG : Continuous G) :
    Continuous (G ∘ F) := hG.comp hF
abbrev CompositionContinuous := @exercise_A_2_c

theorem exercise_A_2 (F : X → Y) (G : Y → Z) :
    Continuous (id : X → X) ∧ ((∀ x y, F x = F y) → Continuous F) ∧
    (Continuous F → Continuous G → Continuous (G ∘ F)) :=
  ⟨exercise_A_2_a, exercise_A_2_b F, exercise_A_2_c⟩
abbrev BasicContinuousMaps := @exercise_A_2

theorem exercise_A_3 {F : X → Y} (h : Continuous F) {p : X} {s : ℕ → X} (hs : Tendsto s atTop (𝓝 p)) :
    Tendsto (F ∘ s) atTop (𝓝 (F p)) := (h.tendsto p).comp hs
abbrev LimitOfImages := @exercise_A_3

theorem exercise_A_10 (M : Type*) [MetricSpace M] : T2Space M := inferInstance
abbrev MetricSpacesHausdorff := @exercise_A_10

theorem exercise_A_11 [T2Space X] :
    (∀ S : Set X, S.Finite → IsClosed S) ∧
    (∀ (s : ℕ → X) (x y : X), Tendsto s atTop (𝓝 x) → Tendsto s atTop (𝓝 y) → x = y) :=
  ⟨fun _ h => h.isClosed, fun _ _ _ hx hy => tendsto_nhds_unique hx hy⟩
abbrev FiniteClosedUniqueLimit := @exercise_A_11

theorem exercise_A_34 {F : X → Y} (h : IsLocalHomeomorph F) : IsOpenMap F := h.isOpenMap
abbrev LocalHomeomorphismOpen := @exercise_A_34

theorem exercise_A_35 {F : X → Y} (h : IsLocalHomeomorph F) (hb : Function.Bijective F) : IsHomeomorph F :=
  ⟨h.continuous, exercise_A_34 h, hb⟩
abbrev BijectiveLocalHomeomorphism := @exercise_A_35

theorem lemma_A_52_a [CompactSpace X] [T2Space Y] {F : X → Y} (h : Continuous F) : IsClosedMap F :=
  fun _ hS => (hS.isCompact.image h).isClosed
abbrev CompactClosedMap := @lemma_A_52_a

theorem lemma_A_52_b [CompactSpace X] [T2Space Y] {F : X → Y} (h : Continuous F)
    (hs : Function.Surjective F) : IsQuotientMap F := (lemma_A_52_a h).isQuotientMap h hs
abbrev CompactSurjectionQuotient := @lemma_A_52_b

theorem lemma_A_52_c [CompactSpace X] [T2Space Y] {F : X → Y} (h : Continuous F)
    (hi : Function.Injective F) : IsEmbedding F := (h.isClosedEmbedding hi).isEmbedding
abbrev CompactInjectionEmbedding := @lemma_A_52_c

theorem lemma_A_52_d [CompactSpace X] [T2Space Y] {F : X → Y} (h : Continuous F)
    (hb : Function.Bijective F) : IsHomeomorph F := isHomeomorph_iff_continuous_bijective.mpr ⟨h, hb⟩
abbrev CompactBijectionHomeomorphism := @lemma_A_52_d

theorem lemma_A_52 [CompactSpace X] [T2Space Y] {F : X → Y} (h : Continuous F) :
    IsClosedMap F ∧ (Function.Surjective F → IsQuotientMap F) ∧
    (Function.Injective F → IsEmbedding F) ∧ (Function.Bijective F → IsHomeomorph F) :=
  ⟨lemma_A_52_a h, lemma_A_52_b h, lemma_A_52_c h, lemma_A_52_d h⟩
abbrev ClosedMapLemma := @lemma_A_52

end Lee.IntroductionToSmoothManifolds.AppendixA
