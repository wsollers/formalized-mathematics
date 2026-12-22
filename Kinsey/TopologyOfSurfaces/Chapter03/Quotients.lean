import Kinsey.TopologyOfSurfaces.Chapter03.Products
import Mathlib.Topology.ContinuousMap.Basic

namespace Kinsey.TopologyOfSurfaces.Chapter03
open Set TopologicalSpace Topology Function Metric Filter
noncomputable section

variable {X Y : Type*} [t : TopologicalSpace X]

def definition_3_33 (f : X → Y) (_ : Surjective f) := coinduced f t
abbrev QuotientTopology := @definition_3_33

theorem p057_l08 (f : X → Y) (h : Surjective f) (U : Set Y) :
    IsOpen[definition_3_33 f h] U ↔ IsOpen (f ⁻¹' U) := Iff.rfl
abbrev QuotientOpenPreimage := @p057_l08

theorem exercise_3_31 (f : X → Y) (h : Surjective f) :
    let q := definition_3_33 f h
    (IsOpen[q] (univ : Set Y) ∧ IsOpen[q] (∅ : Set Y)) ∧
    (∀ {ι : Type*} (U : ι → Set Y), (∀ i, IsOpen[q] (U i)) → IsOpen[q] (⋃ i, U i)) ∧
    (∀ {ι : Type*} [Finite ι] (U : ι → Set Y), (∀ i, IsOpen[q] (U i)) →
      IsOpen[q] (⋂ i, U i)) := by
  letI : TopologicalSpace Y := definition_3_33 f h
  exact ⟨theorem_3_5_1 Y, fun _ hu => theorem_3_5_2 hu, fun _ hu => theorem_3_5_3 hu⟩
abbrev QuotientTopologyLaws := @exercise_3_31

theorem exercise_3_32 (f : X → Y) (h : Surjective f) :
    Continuous[t, definition_3_33 f h] f := continuous_coinduced_rng
abbrev DefiningMapContinuous := @exercise_3_32

theorem p058_l10 {r : X → X → Prop} : Equivalence r ↔
    (∀ x, r x x) ∧ (∀ {x y}, r x y → r y x) ∧ (∀ {x y z}, r x y → r y z → r x z) :=
  ⟨fun e => ⟨e.refl,e.symm,e.trans⟩, fun h => ⟨h.1,h.2.1,h.2.2⟩⟩
abbrev RulesForGluing := @p058_l10

def definition_3_34_class (s : Setoid X) (x : X) : Set X := {y | s.r y x}
abbrev GluingClass := @definition_3_34_class

abbrev definition_3_34_space (s : Setoid X) := Quotient s
abbrev IdentificationSpace := @definition_3_34_space

def p060_l02 (s : Setoid X) := Quotient.mk s
abbrev ClassProjection := @p060_l02

theorem p058_l21 (s : Setoid X) (x y : X) :
    p060_l02 s y = p060_l02 s x ↔ y ∈ definition_3_34_class s x :=
  ⟨Quotient.exact,Quotient.sound⟩
abbrev GluingIdentifiesExactlyRelatedPoints := @p058_l21

theorem p060_l05 (s : Setoid X) : IsQuotientMap (p060_l02 s) :=
  isQuotientMap_quotient_mk'
abbrev IdentificationTopology := @p060_l05

theorem p060_l07 (s : Setoid X) (x : X) (U : Set (Quotient s))
    {B : Set (Set X)} (hb : IsTopologicalBasis B) :
    IsOpen U ∧ p060_l02 s x ∈ U ↔
      (∃ C ⊆ B, p060_l02 s ⁻¹' U = ⋃₀ C) ∧ definition_3_34_class s x ⊆ p060_l02 s ⁻¹' U := by
  rw [← (p060_l05 s).isCoinducing.isOpen_preimage, theorem_3_6 hb]
  apply and_congr_right
  intro _
  exact ⟨fun hx y hy => show p060_l02 s y ∈ U from ((p058_l21 s x y).mpr hy).symm ▸ hx,
    fun h => h (s.refl x)⟩
abbrev OpenNeighborhoodOfClass := @p060_l07

theorem exercise_3_35 [PreconnectedSpace X] (s : Setoid X) : PreconnectedSpace (Quotient s) :=
  theorem_3_15 (p060_l05 s).continuous (p060_l05 s).surjective
abbrev ConnectedIdentification := @exercise_3_35

theorem exercise_3_36 [CompactSpace X] (s : Setoid X) : CompactSpace (Quotient s) :=
  theorem_3_19 (p060_l05 s).continuous (p060_l05 s).surjective
abbrev CompactIdentification := @exercise_3_36

section Models
def quotientModel [TopologicalSpace Y] {f : X → Y} (quotientMap : IsQuotientMap f) :
    Quotient (Setoid.ker f) ≃ₜ Y :=
  IsQuotientMap.homeomorph (f := (⟨f, quotientMap.continuous⟩ : ContinuousMap X Y)) quotientMap

variable {A Z : Type*} [MetricSpace A] [CompactSpace A] [TopologicalSpace Z] [T2Space Z]
  {f : A → Z}

def compactModel (hf : Continuous f) (hs : Surjective f) : Quotient (Setoid.ker f) ≃ₜ Z :=
  quotientModel (IsQuotientMap.of_surjective_continuous hs hf)

/-- Pull back to all representatives. Closedness of the model map is
essential in passing from separate local neighborhoods to one neighborhood. -/
theorem model_nhds (hf : Continuous f) (hs : Surjective f) (a : A) (U : Set Z) :
    U ∈ 𝓝 (f a) ↔ ∀ b, f b = f a → ∃ r > 0, ball b r ⊆ f ⁻¹' U := by
  constructor
  · intro hu b hb
    exact Metric.mem_nhds_iff.mp ((hf.tendsto b) (show U ∈ 𝓝 (f b) by rwa [hb]))
  · intro h
    have he := hf.isClosedMap.eventually_nhds_fiber (p := fun x => f x ∈ U)
      (f a) (fun b hb => Metric.mem_nhds_iff.mpr (h b hb))
    apply Filter.mem_of_superset he
    intro z hz
    obtain ⟨b,rfl⟩ := hs z
    exact hz b rfl
end Models
end
end Kinsey.TopologyOfSurfaces.Chapter03
