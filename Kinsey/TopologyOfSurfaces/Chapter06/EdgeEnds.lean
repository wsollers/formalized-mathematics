import Kinsey.TopologyOfSurfaces.Chapter04.Cells
import Kinsey.TopologyOfSurfaces.Chapter04.Diagrams
import Kinsey.TopologyOfSurfaces.Chapter06.Boundary

namespace Kinsey.TopologyOfSurfaces.Chapter06
open Chapter03 Chapter04 Function Topology

-- Printed p. 117. There are two parameter ends even when the attaching
-- map identifies them, as in the one-vertex picture of the torus.
theorem p123_l25_counterexample :
    IsQuotientMap loopMap ∧ loopMap 0 = loopMap 1 ∧
      (∀ s t, loopMap s = loopMap t ↔ Chapter03.ends s t) ∧
      ¬ Nonempty (Circle ≃ₜ unitInterval) :=
  ⟨IsQuotientMap.of_surjective_continuous loop_surj loop_cont,
    (loop_ker 0 1).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩)),loop_ker,figure_4_2_left⟩
abbrev LoopEdgeIsNotAnInterval := p123_l25_counterexample

-- `f 0 ≠ f 1` added because of Errata Kinsey-018
theorem p123_l25_corrected {X : Type} [TopologicalSpace X] [T2Space X]
    (f : unitInterval → X) (continuous : Continuous f) (onto : Surjective f)
    (onlyEnds : ∀ s t, f s = f t → Chapter03.ends s t) :
    (Nonempty (X ≃ₜ unitInterval) ↔ f 0 ≠ f 1) ∧
    (f 0 = f 1 → Nonempty (X ≃ₜ Circle)) ∧
    (atom (f (unitInterval.symm 1)) - atom (f (unitInterval.symm 0)) =
      -(atom (f 1) - atom (f 0))) := by
  have quotient := IsQuotientMap.of_surjective_continuous onto continuous
  have loop (joined : f 0 = f 1) : Nonempty (X ≃ₜ Circle) := by
    apply p078_l02 quotient p123_l25_counterexample.1
    intro s t
    rw [loop_ker]
    refine ⟨onlyEnds s t,?_⟩
    rintro (rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    exacts [rfl,joined,joined.symm]
  refine ⟨⟨?_,?_⟩,loop,by rw [unitInterval.symm_one,unitInterval.symm_zero,neg_sub]⟩
  · rintro ⟨e⟩ joined
    obtain ⟨c⟩ := loop joined
    exact figure_4_2_left ⟨c.symm.trans e⟩
  · intro distinct
    have inj : Injective f := by
      intro s t same
      rcases onlyEnds s t same with eq | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact eq
      · exact (distinct same).elim
      · exact (distinct same.symm).elim
    exact ⟨((isHomeomorph_iff_isQuotientMap_injective.mpr ⟨quotient,inj⟩).homeomorph f).symm⟩
abbrev EdgeShapeAndReversedBoundary := @p123_l25_corrected

end Kinsey.TopologyOfSurfaces.Chapter06
