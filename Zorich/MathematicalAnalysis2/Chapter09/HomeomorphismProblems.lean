import Zorich.MathematicalAnalysis2.Chapter09.GlobalContinuity

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

-- A second copy keeps the two different topologies on the pair explicit.
def IndiscretePair := Bool

instance : TopologicalSpace IndiscretePair := ⊤
instance : Nontrivial IndiscretePair := inferInstanceAs (Nontrivial Bool)

def forgetDiscrete (b : Bool) : IndiscretePair := b

-- PDF 50:54–55. Give the target two-point set the indiscrete topology.
-- The source singleton is both open and closed. Its image is neither.
theorem exercise_9_6_1_a :
    ∃ (f : Bool → IndiscretePair) (U : Set Bool), Continuous f ∧
      IsOpen U ∧ IsClosed U ∧ ¬ IsOpen (f '' U) ∧ ¬ IsClosed (f '' U) := by
  refine ⟨forgetDiscrete, {true}, continuous_of_discreteTopology, isOpen_discrete _,
    isClosed_singleton, ?_, ?_⟩
  · rw [image_singleton]
    intro opened
    rcases (isOpen_top_iff _).mp opened with empty | full
    · exact (singleton_nonempty _).ne_empty empty
    have member : forgetDiscrete false ∈ ({forgetDiscrete true} : Set IndiscretePair) :=
      full.symm ▸ mem_univ _
    exact Bool.false_ne_true member
  rw [image_singleton]
  exact fun closed => p029_l17 (forgetDiscrete true) closed.isOpen_compl

-- PDF 50:56–57. The constant surjection between discrete spaces is open
-- and has open preimages but identifies the two source points.
theorem exercise_9_6_1_b :
    ∃ f : Bool → Unit, Function.Surjective f ∧ IsOpenMap f ∧
      (∀ V, IsOpen V → IsOpen (f ⁻¹' V)) ∧ ¬ ∃ h : Bool ≃ₜ Unit, ⇑h = f := by
  refine ⟨fun _ => (), fun _ => ⟨false, rfl⟩, fun _ _ => isOpen_discrete _,
    fun _ _ => isOpen_discrete _, ?_⟩
  rintro ⟨h, same⟩
  exact Bool.false_ne_true (h.injective (show h false = h true by rw [same]))

-- PDF 50:58–59. The bijective identity from the discrete pair to
-- the indiscrete pair admits no homeomorphism with that forward map.
theorem exercise_9_6_1_c :
    ∃ f : Bool → IndiscretePair, Continuous f ∧ Function.Bijective f ∧
      ¬ ∃ h : Bool ≃ₜ IndiscretePair, ⇑h = f := by
  refine ⟨forgetDiscrete, continuous_of_discreteTopology, Function.bijective_id, ?_⟩
  rintro ⟨h, _⟩
  have opened := (theorem_9_6_1 h.symm).1.mp h.symm.continuous ({true}ᶜ)
    (isOpen_discrete _)
  rw [preimage_compl, ← h.image_eq_preimage_symm, image_singleton] at opened
  exact p029_l17 (h true) opened

-- PDF 50:60. Images under a bijection are preimages under its inverse.
theorem exercise_9_6_1_d {f : X → Y} (bijective : Function.Bijective f)
    (continuous : Continuous f) (openMap : IsOpenMap f) :
    ∃ h : X ≃ₜ Y, ⇑h = f := by
  let e := Equiv.ofBijective f bijective
  have backward : Continuous e.symm := by
    apply (theorem_9_6_1 _).1.mpr
    intro U opened
    rw [← e.image_eq_preimage_symm]
    exact openMap U opened
  exact ⟨⟨e, continuous, backward⟩, rfl⟩

-- PDF 50:62–63. A closed subset of a compact domain is compact.
-- Its image is compact and hence closed in the Hausdorff target.
theorem exercise_9_6_2_a [T2Space Y] {f : X → Y} (compact : IsCompact (univ : Set X))
    (continuous : Continuous f) (bijective : Function.Bijective f) :
    ∃ h : X ≃ₜ Y, ⇑h = f := by
  let e := Equiv.ofBijective f bijective
  have backward : Continuous e.symm := by
    apply (theorem_9_6_1 _).2.mpr
    intro F closed
    rw [← e.image_eq_preimage_symm]
    have compactPart := lemma_9_3_3 compact (subset_univ F)
      (closed.preimage continuous_subtype_val)
    exact lemma_9_3_1 (theorem_9_6_2 compactPart continuous.continuousOn)
  exact ⟨⟨e, continuous, backward⟩, rfl⟩

-- PDF 50:64–65. The source of the example in 1(c) is finite,
-- and the target fails the separation axiom.
theorem exercise_9_6_2_b :
    IsCompact (univ : Set Bool) ∧ ¬ T2Space IndiscretePair ∧
      ∃ f : Bool → IndiscretePair, Continuous f ∧ Function.Bijective f ∧
        ¬ ∃ h : Bool ≃ₜ IndiscretePair, ⇑h = f :=
  ⟨(finite_univ : (univ : Set Bool).Finite).isCompact, p029_l15 IndiscretePair, exercise_9_6_1_c⟩

abbrev ContinuousImageNeitherOpenNorClosed := exercise_9_6_1_a
abbrev OpenContinuousSurjectionNeedNotBeHomeomorphism := exercise_9_6_1_b
abbrev ContinuousBijectionNeedNotBeHomeomorphism := exercise_9_6_1_c
abbrev ContinuousOpenBijectionIsHomeomorphism := @exercise_9_6_1_d
abbrev CompactHausdorffBijection := @exercise_9_6_2_a
abbrev NonHausdorffCompactBijection := exercise_9_6_2_b

end
end Zorich.MathematicalAnalysis2.Chapter09
