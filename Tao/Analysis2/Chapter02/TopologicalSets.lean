import Tao.Analysis2.Chapter02.Hausdorff

/-! Exercise 2.5.10. Topological open and closed sets (PDF 52). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Set Filter
open scoped Classical

variable {X ι : Type*} [TopologicalSpace X]

theorem exercise_2_5_10_open (E : Set X) : IsOpen E ↔ ∀ x ∈ E, x ∈ TopologicalInterior E := by
  constructor
  · exact fun h x hx => ⟨E, ⟨h,hx⟩, Subset.rfl⟩
  · intro h
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨V, ⟨ho,hm⟩, hs⟩ := h x hx
    exact mem_of_superset (ho.mem_nhds hm) hs

abbrev OpenByInteriorPoints := @exercise_2_5_10_open

theorem exercise_2_5_10_closed (E : Set X) :
    TopologicallyClosed E ↔ TopologicalClosure E ⊆ E := by
  constructor
  · intro hc x hx
    by_contra hn
    obtain ⟨t, ht, he⟩ := hx Eᶜ ⟨hc,hn⟩
    exact ht he
  · intro h
    apply (exercise_2_5_10_open Eᶜ).mpr
    intro x hx
    have hn : x ∉ TopologicalClosure E := fun ht => hx (h ht)
    unfold TopologicalClosure definition_2_5_6 at hn
    simp only [mem_setOf_eq, not_forall, not_nonempty_iff_eq_empty, exists_prop] at hn
    obtain ⟨V,hv,he⟩ := hn
    exact ⟨V,hv,fun t ht he' => Set.notMem_empty _ (he ▸ (show t ∈ V ∩ E from ⟨ht,he'⟩))⟩

abbrev ClosedByAdherentPoints := @exercise_2_5_10_closed

theorem exercise_2_5_10_d (hh : Hausdorff X) (x : X) : TopologicallyClosed {x} := by
  apply (exercise_2_5_10_open _).mpr
  intro y hy
  obtain ⟨V, W, hv, hw, he⟩ := hh y x hy
  exact ⟨V, hv, fun z hz h => disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr he) hz
    ((mem_singleton_iff.mp h).symm ▸ hw.2)⟩

abbrev HausdorffSingletonClosed := @exercise_2_5_10_d

theorem exercise_2_5_10_e (E : Set X) : IsOpen E ↔ TopologicallyClosed Eᶜ := by
  change IsOpen E ↔ IsOpen Eᶜᶜ
  rw [compl_compl]

abbrev TopologicalComplement := @exercise_2_5_10_e

theorem exercise_2_5_10_f [Finite ι] :
    (∀ V : ι → Set X, (∀ i, IsOpen (V i)) → IsOpen (⋂ i, V i)) ∧
    (∀ K : ι → Set X, (∀ i, TopologicallyClosed (K i)) → TopologicallyClosed (⋃ i, K i)) := by
  refine ⟨fun _ h => isOpen_iInter_of_finite h, fun K h => ?_⟩
  change IsOpen (⋃ i, K i)ᶜ
  rw [compl_iUnion]
  exact isOpen_iInter_of_finite h

abbrev TopologicalFiniteOperations := @exercise_2_5_10_f

theorem exercise_2_5_10_g :
    (∀ V : ι → Set X, (∀ i, IsOpen (V i)) → IsOpen (⋃ i, V i)) ∧
    (∀ K : ι → Set X, (∀ i, TopologicallyClosed (K i)) → TopologicallyClosed (⋂ i, K i)) := by
  refine ⟨fun _ h => isOpen_iUnion h, fun K h => ?_⟩
  change IsOpen (⋂ i, K i)ᶜ
  rw [compl_iInter]
  exact isOpen_iUnion h

abbrev TopologicalArbitraryOperations := @exercise_2_5_10_g

theorem exercise_2_5_10_h (E : Set X) :
    (IsOpen (TopologicalInterior E) ∧ TopologicalInterior E ⊆ E ∧
      ∀ V, IsOpen V → V ⊆ E → V ⊆ TopologicalInterior E) ∧
    (TopologicallyClosed (TopologicalClosure E) ∧ E ⊆ TopologicalClosure E ∧
      ∀ K, TopologicallyClosed K → E ⊆ K → TopologicalClosure E ⊆ K) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · apply (exercise_2_5_10_open _).mpr
    rintro x ⟨V,hv,hs⟩
    exact ⟨V,hv,fun y hy => ⟨V,⟨hv.1,hy⟩,hs⟩⟩
  · rintro x ⟨_,hm,hs⟩
    exact hs hm.2
  · exact fun V ho hs x hx => ⟨V, ⟨ho,hx⟩,hs⟩
  · apply (exercise_2_5_10_closed _).mpr
    intro x hx V hv
    obtain ⟨z,hz,he⟩ := hx V hv
    exact he V ⟨hv.1,hz⟩
  · exact fun x hx V hv => ⟨x,hv.2,hx⟩
  · intro K hc he x hx
    apply (exercise_2_5_10_closed _).mp hc
    intro V hv
    obtain ⟨t,ht,hm⟩ := hx V hv
    exact ⟨t,ht,he hm⟩

abbrev TopologicalExtremalSets := @exercise_2_5_10_h
abbrev p049_l41 := @exercise_2_5_10_h
abbrev InteriorClosureExtremality := @p049_l41

end

end Tao.Analysis2.Chapter02
