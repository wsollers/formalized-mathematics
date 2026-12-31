import Wilansky.TopologyForAnalysis.Chapter10.Metrization
import Wilansky.TopologyForAnalysis.Chapter10.Refinements

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter10
variable {X ι : Type*} [TopologicalSpace X]

namespace MooreLayers

private def layer (adj : ι → ι → Prop) (i : ι) : ℕ → Set ι
  | 0 => {i}
  | n + 1 => ⋃ j ∈ layer adj i n, {k | adj j k}

private theorem prepend {adj : ι → ι → Prop} {i j : ι} (edge : adj i j) (n : ℕ) :
    layer adj j n ⊆ layer adj i (n+1) := by
  induction n with
  | zero =>
    exact singleton_subset_iff.mpr (mem_iUnion₂.mpr ⟨i,rfl,edge⟩)
  | succ n ih =>
    intro a ha
    obtain ⟨b,prior,last⟩ := mem_iUnion₂.mp ha
    exact mem_iUnion₂.mpr ⟨b,ih prior,last⟩

-- Each finite path stays in a countable union of countable neighbor sets.
-- Use one numbering per component, not a different numbering at each point.
private theorem number (adj : ι → ι → Prop) (swap : ∀ i j, adj i j → adj j i)
    (few : ∀ i, {j | adj i j}.Countable) :
    ∃ tag : ι → ℕ, ∀ k i j, adj k i → adj k j → tag i = tag j → i = j := by
  have small (i : ι) : (⋃ n, layer adj i n).Countable := by
    apply countable_iUnion
    intro n
    induction n with
    | zero => exact countable_singleton i
    | succ _ ih => exact ih.biUnion fun j _ => few j
  let component (i : ι) : {S : Set ι // S.Countable} := ⟨⋃ n, layer adj i n,small i⟩
  have start (i : ι) : i ∈ (component i).val := mem_iUnion.mpr ⟨0,rfl⟩
  have extend (i j : ι) (edge : adj i j) : (component j).val ⊆ (component i).val := by
    intro k member
    obtain ⟨n,hit⟩ := mem_iUnion.mp member
    exact mem_iUnion.mpr ⟨n+1,prepend edge n hit⟩
  have same (i j : ι) (edge : adj i j) : component j = component i :=
    Subtype.ext (Subset.antisymm (extend i j edge) (extend j i (swap i j edge)))
  choose code unique using fun C : {S : Set ι // S.Countable} =>
    Set.countable_iff_exists_injOn.mp C.property
  refine ⟨fun i => code (component i) i,fun k i j left right equal => ?_⟩
  change code (component i) i = code (component j) j at equal
  rw [same k i left,same k j right] at equal
  exact unique (component k) (extend k i left (start i)) (extend k j right (start j)) equal

private theorem sparseBasis {B : Set (Set X)} (basis : IsTopologicalBasis B)
    (few : ∀ U : B, {V : B | (U.val ∩ V.val).Nonempty}.Countable) :
    SigmaLocallyFinite B := by
  obtain ⟨tag,separate⟩ := number (fun U V : B => (U.val ∩ V.val).Nonempty)
    (fun _ _ ⟨x,hx,hy⟩ => ⟨x,hy,hx⟩) few
  let layer (n : ℕ) := {S : Set X | ∃ h : S ∈ B, tag ⟨S,h⟩ = n}
  refine ⟨layer,Subset.antisymm (fun S h => mem_iUnion.mpr ⟨_,h,rfl⟩) ?_,?_⟩
  · intro S h
    obtain ⟨_,member,_⟩ := mem_iUnion.mp h
    exact member
  · intro n x
    obtain ⟨N,member,hit,_⟩ := basis.mem_nhds_iff.mp (univ_mem : (univ : Set X) ∈ 𝓝 x)
    refine ⟨N,(basis.isOpen member).mem_nhds hit,Set.Subsingleton.finite ?_⟩
    rintro U ⟨y,hy,yN⟩ V ⟨z,hz,zN⟩
    obtain ⟨hu,first⟩ := U.property
    obtain ⟨hv,second⟩ := V.property
    have same := separate ⟨N,member⟩ ⟨U.val,hu⟩ ⟨V.val,hv⟩
      ⟨y,yN,hy⟩ ⟨z,zN,hz⟩ (first.trans second.symm)
    exact Subtype.ext (congrArg (fun A : B => A.val) same)

end MooreLayers

theorem p369_l58 [T3Space X]
    (metacompact : ∀ U : Set (Set X), (∀ A ∈ U, IsOpen A) → ⋃₀ U = univ →
      ∃ V : Set (Set X), RefinesCover V U ∧ (∀ A ∈ V, IsOpen A) ∧
        ∀ x : X, {A : V | x ∈ A.val}.Finite)
    (charts : ∀ x : X, ∃ U ∈ 𝓝 x, SeparableSpace U) (covers : ℕ → Set (Set X))
    (opened : ∀ n, ∀ U ∈ covers n, IsOpen U) (full : ∀ n, ⋃₀ covers n = univ)
    (develops : ∀ x : X, ∀ N ∈ 𝓝 x, ∃ n, ∀ U ∈ covers n, x ∈ U → U ⊆ N) :
    MetrizableSpace X := by
  choose G near separable using charts
  choose W belongs hit using fun n (x : X) =>
    mem_sUnion.mp (show x ∈ ⋃₀ covers n by rw [full]; trivial)
  let patch (n : ℕ) (x : X) := W n x ∩ interior (G x)
  have openPatch (n : ℕ) : ∀ A ∈ range (patch n), IsOpen A := by
    rintro _ ⟨x,rfl⟩
    exact (opened n _ (belongs n x)).inter isOpen_interior
  have allPatch (n : ℕ) : ⋃₀ range (patch n) = univ := by
    rw [sUnion_range]
    exact iUnion_eq_univ_iff.mpr fun x =>
      ⟨x,hit n x,mem_interior_iff_mem_nhds.mpr (near x)⟩
  choose V refines openV finite using fun n => metacompact _ (openPatch n) (allPatch n)
  let B := ⋃ n, V n
  have basis : IsTopologicalBasis B := by
    apply isTopologicalBasis_of_isOpen_of_nhds
    · intro U member
      obtain ⟨n,h⟩ := mem_iUnion.mp member
      exact openV n U h
    · intro x N inside openN
      obtain ⟨n,small⟩ := develops x N (openN.mem_nhds inside)
      obtain ⟨U,member,hx⟩ := mem_sUnion.mp (show x ∈ ⋃₀ V n by rw [(refines n).1]; trivial)
      obtain ⟨_,⟨y,rfl⟩,sub⟩ := (refines n).2.2 U member
      exact ⟨U,mem_iUnion.mpr ⟨n,member⟩,hx,fun z hz =>
        small _ (belongs n y) (sub hx).1 (sub hz).1⟩
  have pointwise (x : X) : {U : B | x ∈ U.val}.Countable := by
    have few : (⋃ n, Subtype.val '' {U : V n | x ∈ U.val}).Countable :=
      countable_iUnion fun n => ((finite n x).image _).countable
    have counted : (Subtype.val ⁻¹' (⋃ n, Subtype.val '' {U : V n | x ∈ U.val}) : Set B).Countable :=
      few.preimage Subtype.val_injective
    apply counted.mono
    intro U hitU
    obtain ⟨n,member⟩ := mem_iUnion.mp U.property
    exact mem_iUnion.mpr ⟨n,⟨U.val,member⟩,hitU,rfl⟩
  haveI : PseudoMetrizableSpace X := by
    refine theorem_10_3_1.mpr ⟨inferInstance,B,basis,MooreLayers.sparseBasis basis ?_⟩
    intro U
    obtain ⟨n,member⟩ := mem_iUnion.mp U.property
    obtain ⟨_,⟨x,rfl⟩,sub⟩ := (refines n).2.2 _ member
    haveI := separable x
    obtain ⟨sample,few,dense⟩ := exists_countable_dense (G x)
    apply (few.biUnion fun p _ => pointwise p.val).mono
    rintro A ⟨y,inU,inA⟩
    obtain ⟨p,hitA,chosen⟩ := dense_iff_inter_open.mp dense _
      ((basis.isOpen A.property).preimage continuous_subtype_val)
      ⟨⟨y,interior_subset (sub inU).2⟩,inA⟩
    exact mem_iUnion₂.mpr ⟨p,chosen,hitA⟩
  infer_instance
abbrev MetacompactLocallySeparableMooreMetrizable := @p369_l58

end Wilansky.TopologyForAnalysis.Appendix
