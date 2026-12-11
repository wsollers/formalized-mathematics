import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Order.Filter.Cofinite

namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix3
open Set Filter Topology TopologicalSpace

theorem countabilityPropertiesDistinct :
    (∃ t : TopologicalSpace ℝ, @SeparableSpace ℝ t ∧ ¬ @LindelofSpace ℝ t) ∧
    (SeparableSpace (CofiniteTopology ℝ) ∧ LindelofSpace (CofiniteTopology ℝ) ∧
      ¬ SecondCountableTopology (CofiniteTopology ℝ)) := by
  classical
  constructor
  · let t : TopologicalSpace ℝ :=
      { IsOpen := fun U => U = ∅ ∨ 0 ∈ U
        isOpen_univ := Or.inr (mem_univ _)
        isOpen_inter := by
          intro U V hU hV
          rcases hU with rfl | hU
          · simp
          rcases hV with rfl | hV
          · simp
          exact Or.inr ⟨hU,hV⟩
        isOpen_sUnion := by
          intro S hS
          by_cases he : ⋃₀ S = ∅
          · exact Or.inl he
          obtain ⟨x,U,hUS,hxU⟩ := Set.nonempty_iff_ne_empty.mpr he
          exact Or.inr ⟨U,hUS,(hS U hUS).resolve_left
            (Set.nonempty_iff_ne_empty.mp ⟨x,hxU⟩)⟩ }
    letI : TopologicalSpace ℝ := t
    have hsep : SeparableSpace ℝ := by
      refine ⟨⟨{0},countable_singleton _,?_⟩⟩
      rw [dense_iff_inter_open]
      intro U hU hne
      exact ⟨0,(hU.resolve_left hne.ne_empty),rfl⟩
    refine ⟨t,hsep,?_⟩
    intro hL
    letI := hL
    obtain ⟨S,hSc,hS⟩ := isLindelof_univ.elim_countable_subcover
      (fun x : ℝ => ({0,x} : Set ℝ)) (fun _ => Or.inr (by simp))
      (by intro x _; exact mem_iUnion.mpr ⟨x,by simp⟩)
    have hu : (univ : Set ℝ).Countable :=
      (countable_singleton (0:ℝ) |>.union hSc).mono (by
        intro x hx
        obtain ⟨i,hiS,hxi⟩ := mem_iUnion₂.mp (hS hx)
        rcases (show x = 0 ∨ x = i from by simpa using hxi) with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hiS)
    exact not_countable (Set.countable_univ_iff.mp hu)
  · have hsep : SeparableSpace (CofiniteTopology ℝ) :=
      CofiniteTopology.of.surjective.denseRange.separableSpace CofiniteTopology.continuous_of
    refine ⟨hsep,inferInstance,?_⟩
    intro hsc
    letI := hsc
    let x : CofiniteTopology ℝ := CofiniteTopology.of 0
    have hc := Filter.countable_compl_ker (l := 𝓝 x)
      (show cofinite ≤ 𝓝 x by rw [CofiniteTopology.nhds_eq]; exact le_sup_right)
    have hu : (univ : Set (CofiniteTopology ℝ)).Countable := by
      have hc' : ({x}ᶜ : Set (CofiniteTopology ℝ)).Countable := by simpa using hc
      simpa only [compl_union_self] using hc'.union (countable_singleton x)
    have hr : (univ : Set ℝ).Countable := by
      simpa using hu.image (CofiniteTopology.of (X := ℝ)).symm
    exact not_countable (Set.countable_univ_iff.mp hr)
abbrev CountabilityPropertiesDistinct := countabilityPropertiesDistinct
end Kaplansky.SetTheoryAndMetricSpaces.Appendix3

