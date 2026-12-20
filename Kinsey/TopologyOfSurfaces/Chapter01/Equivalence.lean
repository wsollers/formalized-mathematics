import Mathlib.Topology.Homeomorph.Lemmas

namespace Kinsey.TopologyOfSurfaces.Chapter01

abbrev definition_1_1 {A : Type*} (r : A → A → Prop) := Equivalence r
abbrev EquivalenceRelation := @definition_1_1

abbrev definition_1_2 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :=
  Nonempty (X ≃ₜ Y)
abbrev TopologicallyEquivalent := definition_1_2

theorem definition_1_2_maps (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    definition_1_2 X Y ↔ ∃ f : X → Y, ∃ g : Y → X,
      Function.LeftInverse g f ∧ Function.RightInverse g f ∧ Continuous f ∧ Continuous g := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e, e.symm, e.symm_apply_apply, e.apply_symm_apply, e.continuous, e.symm.continuous⟩
  · rintro ⟨f, g, h, k, hf, hg⟩
    exact ⟨⟨⟨f, g, h, k⟩, hf, hg⟩⟩

abbrev HomeomorphismData := definition_1_2_maps

section
variable {A : Type*} (X : A → Type*) [∀ i, TopologicalSpace (X i)]

theorem p010_l15 : Equivalence (fun i j => definition_1_2 (X i) (X j)) := by
  refine ⟨fun _ => ⟨Homeomorph.refl _⟩, ?_, ?_⟩
  · rintro i j ⟨f⟩
    exact ⟨f.symm⟩
  · rintro i j k ⟨f⟩ ⟨g⟩
    exact ⟨f.trans g⟩

abbrev HomeomorphismEquivalence := @p010_l15

def p011_l04 (P : A → Prop) := ∀ i j, (X i ≃ₜ X j) → (P i ↔ P j)
abbrev TopologicalProperty := @p011_l04

theorem p011_l05 {P Q R : A → Prop} (hp : p011_l04 X P) (hq : p011_l04 X Q)
    (hr : p011_l04 X R) {a b c : A} (e : X a ≃ₜ X b)
    (ha : P a ∧ Q a ∧ R a) (hc : ¬ P c) :
    (P b ∧ Q b ∧ R b) ∧ ¬ definition_1_2 (X c) (X a) ∧ ¬ definition_1_2 (X c) (X b) := by
  have hb := (hp _ _ e).mp ha.1
  exact ⟨⟨hb, (hq _ _ e).mp ha.2.1, (hr _ _ e).mp ha.2.2⟩,
    fun ⟨f⟩ => hc ((hp _ _ f).mpr ha.1), fun ⟨g⟩ => hc ((hp _ _ g).mpr hb)⟩

abbrev TransportAndObstruction := @p011_l05

theorem p011_l14 : p011_l04 X (fun i => ConnectedSpace (X i)) :=
  fun _ _ e => e.connectedSpace_iff

abbrev ConnectednessInvariant := @p011_l14

end

theorem p010_l18 (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace X] (hy : ¬ ConnectedSpace Y) (f : X → Y) (g : Y → X)
    (h : Function.Surjective f) : ¬ Continuous f ∧ ¬ IsHomeomorph g := by
  refine ⟨fun hf => hy (h.connectedSpace hf), fun hg => ?_⟩
  exact hy ((hg.homeomorph g).connectedSpace_iff.mpr inferInstance)

abbrev CutAndPasteObstruction := p010_l18

end Kinsey.TopologyOfSurfaces.Chapter01
