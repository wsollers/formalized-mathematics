import Mathlib.Topology.Homeomorph.Lemmas

namespace Kinsey.TopologyOfSurfaces.Chapter01

abbrev definition_1_1 {A : Type*} (relation : A → A → Prop) := Equivalence relation
abbrev EquivalenceRelation := @definition_1_1

abbrev definition_1_2 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :=
  Nonempty (X ≃ₜ Y)
abbrev TopologicallyEquivalent := definition_1_2

theorem definition_1_2_maps (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    definition_1_2 X Y ↔ ∃ forward : X → Y, ∃ backward : Y → X,
      Function.LeftInverse backward forward ∧ Function.RightInverse backward forward ∧
        Continuous forward ∧ Continuous backward := by
  constructor
  · rintro ⟨homeomorphism⟩
    exact ⟨homeomorphism, homeomorphism.symm, homeomorphism.symm_apply_apply,
      homeomorphism.apply_symm_apply, homeomorphism.continuous, homeomorphism.symm.continuous⟩
  · rintro ⟨forward, backward, leftInverse, rightInverse, forwardContinuous, backwardContinuous⟩
    exact ⟨⟨⟨forward, backward, leftInverse, rightInverse⟩, forwardContinuous, backwardContinuous⟩⟩

abbrev HomeomorphismData := definition_1_2_maps

section
variable {Index : Type*} (spaces : Index → Type*) [∀ i, TopologicalSpace (spaces i)]

theorem p010_l15 : Equivalence (fun i j => definition_1_2 (spaces i) (spaces j)) := by
  refine ⟨fun _ => ⟨Homeomorph.refl _⟩, ?_, ?_⟩
  · rintro i j ⟨homeomorphism⟩
    exact ⟨homeomorphism.symm⟩
  · rintro i j k ⟨firstMap⟩ ⟨secondMap⟩
    exact ⟨firstMap.trans secondMap⟩

abbrev HomeomorphismEquivalence := @p010_l15

def p011_l04 (property : Index → Prop) :=
  ∀ i j, (spaces i ≃ₜ spaces j) → (property i ↔ property j)
abbrev TopologicalProperty := @p011_l04

theorem p011_l05 {P Q R : Index → Prop} (invariantP : p011_l04 spaces P)
    (invariantQ : p011_l04 spaces Q) (invariantR : p011_l04 spaces R)
    {a b c : Index} (homeomorphismAB : spaces a ≃ₜ spaces b)
    (propertiesAtA : P a ∧ Q a ∧ R a) (notPAtC : ¬ P c) :
    (P b ∧ Q b ∧ R b) ∧ ¬ definition_1_2 (spaces c) (spaces a) ∧
      ¬ definition_1_2 (spaces c) (spaces b) := by
  have pAtB := (invariantP _ _ homeomorphismAB).mp propertiesAtA.1
  exact ⟨⟨pAtB, (invariantQ _ _ homeomorphismAB).mp propertiesAtA.2.1,
      (invariantR _ _ homeomorphismAB).mp propertiesAtA.2.2⟩,
    fun ⟨mapCA⟩ => notPAtC ((invariantP _ _ mapCA).mpr propertiesAtA.1),
    fun ⟨mapCB⟩ => notPAtC ((invariantP _ _ mapCB).mpr pAtB)⟩

abbrev TransportAndObstruction := @p011_l05

theorem p011_l14 : p011_l04 spaces (fun i => ConnectedSpace (spaces i)) :=
  fun _ _ homeomorphism => homeomorphism.connectedSpace_iff

abbrev ConnectednessInvariant := @p011_l14

end

theorem p010_l18 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace X] (targetNotConnected : ¬ ConnectedSpace Y)
    (forward : X → Y) (backward : Y → X) (forwardSurjective : Function.Surjective forward) :
    ¬ Continuous forward ∧ ¬ IsHomeomorph backward := by
  refine ⟨fun forwardContinuous => targetNotConnected (forwardSurjective.connectedSpace forwardContinuous),
    fun backwardHomeomorph => ?_⟩
  exact targetNotConnected ((backwardHomeomorph.homeomorph backward).connectedSpace_iff.mpr inferInstance)

abbrev CutAndPasteObstruction := p010_l18

end Kinsey.TopologyOfSurfaces.Chapter01
