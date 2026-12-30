import Wilansky.TopologyForAnalysis.Appendix.CompactTests
import Mathlib.Order.Zorn

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology Filter
variable {X : Type*} [TopologicalSpace X] {x : X}

-- A failed closedness test in B ∪ {x} can only fail at x.
private theorem compactWitnessAt (hereditary : ∀ S : Set X, CompactlyCoherentSpace S)
    {B : Set X} (near : x ∈ closure B) (outside : x ∉ B) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ insert x B ∧ x ∈ closure (K ∩ B) := by
  let S := insert x B
  haveI := hereditary S
  let trace := (Subtype.val : S → X) ⁻¹' B
  have fails : ¬ IsClosed trace := by
    intro closed
    obtain ⟨F,sealed,same⟩ := isClosed_induced_iff.mp closed
    have inside : B ⊆ F := by
      intro b hit
      change (⟨b,Or.inr hit⟩ : S) ∈ Subtype.val ⁻¹' F
      rw [same]
      exact hit
    apply outside
    change (⟨x,mem_insert x B⟩ : S) ∈ trace
    rw [← same]
    exact closure_minimal inside sealed near
  rw [CompactlyCoherentSpace.isClosed_iff trace] at fails
  obtain ⟨L,failure⟩ := not_forall.mp fails
  obtain ⟨compact,notClosed⟩ := Classical.not_imp.mp failure
  let K := (Subtype.val : S → X) '' L
  refine ⟨K,compact.image continuous_subtype_val,?_,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact z.property
  by_contra missing
  let f : L → X := fun z => z.val.val
  have regular : Continuous f := continuous_subtype_val.comp continuous_subtype_val
  have same : (Subtype.val : L → S) ⁻¹' trace = f ⁻¹' closure (K ∩ B) := by
    ext z
    change z.val.val ∈ B ↔ z.val.val ∈ closure (K ∩ B)
    constructor
    · exact fun hit => subset_closure ⟨mem_image_of_mem _ z.property,hit⟩
    · intro hit
      rcases mem_insert_iff.mp z.val.property with eq | member
      · rw [eq] at hit
        exact (missing hit).elim
      exact member
  apply notClosed
  rw [same]
  exact isClosed_closure.preimage regular

private def separateTraces (A : Set X) (x : X) (F : Set (Set X)) : Prop :=
  (∀ U ∈ F, IsOpen U ∧ x ∉ closure U) ∧
    F.Pairwise (fun U V => Disjoint (A ∩ U) (A ∩ V))

private theorem disjointPatches [T2Space X] {A : Set X}
    (near : x ∈ closure A) (outside : x ∉ A) :
    ∃ F, separateTraces A x F ∧ x ∈ closure (A ∩ ⋃₀ F) := by
  have upper (C : Set (Set (Set X))) (inside : C ⊆ {F | separateTraces A x F})
      (chain : IsChain (· ⊆ ·) C) :
      ∃ F ∈ {F | separateTraces A x F}, ∀ G ∈ C, G ⊆ F := by
    refine ⟨⋃₀ C,⟨?_,?_⟩,fun _ member => subset_sUnion_of_mem member⟩
    · rintro U ⟨G,member,hit⟩
      exact (show separateTraces A x G from inside member).1 U hit
    · rintro U ⟨G,left,first⟩ V ⟨H,right,second⟩ ne
      obtain ⟨K,member,g,h⟩ := chain.directedOn _ left _ right
      exact (show separateTraces A x K from inside member).2 (g first) (h second) ne
  obtain ⟨F,maximal⟩ := zorn_subset {F | separateTraces A x F} upper
  have valid : separateTraces A x F := maximal.1
  refine ⟨F,valid,mem_closure_iff.mpr ?_⟩
  intro W opened contains
  obtain ⟨a,inW,inA⟩ := mem_closure_iff.mp near W opened contains
  obtain ⟨U,V,left,right,first,second,apart⟩ :=
    t2_separation (show x ≠ a from fun eq => outside (eq.symm ▸ inA))
  by_contra missed
  have away : x ∉ closure (W ∩ V) := by
    intro hit
    obtain ⟨_,u,_,v⟩ := mem_closure_iff.mp hit U left first
    exact disjoint_left.mp apart u v
  have fresh (P : Set X) (member : P ∈ F) : Disjoint (A ∩ (W ∩ V)) (A ∩ P) :=
    disjoint_left.mpr fun y h k => missed ⟨y,h.2.1,h.1,mem_sUnion.mpr ⟨P,member,k.2⟩⟩
  have larger : separateTraces A x (insert (W ∩ V) F) := by
    refine ⟨?_,valid.2.insert fun P member _ => ⟨fresh P member,(fresh P member).symm⟩⟩
    rintro P (rfl | member)
    · exact ⟨opened.inter right,away⟩
    exact valid.1 P member
  have member : W ∩ V ∈ F := maximal.2 larger (subset_insert _ _) (mem_insert _ _)
  exact missed ⟨a,inW,inA,mem_sUnion.mpr ⟨_,member,inW,second⟩⟩

-- Supplied proof of Note 41: first thin A, then apply the compact test.
theorem p388_l05_a [T2Space X] (hereditary : ∀ S : Set X, CompactlyCoherentSpace S) :
    FrechetUrysohnSpace X := by
  constructor
  intro A x near
  by_cases member : x ∈ A
  · exact ⟨fun _ => x,fun _ => member,tendsto_const_nhds⟩
  obtain ⟨F,valid,stillNear⟩ := disjointPatches near member
  obtain ⟨K,compact,inside,adherent⟩ := compactWitnessAt hereditary stillNear
    (fun h => member h.1)
  let active := {U ∈ F | ∃ y ∈ K, y ∈ A ∩ U}
  have many : active.Infinite := by
    intro few
    have cover : K ∩ (A ∩ ⋃₀ F) ⊆ ⋃ U ∈ active, closure U := by
      rintro y ⟨inK,inA,U,inF,hit⟩
      exact mem_iUnion₂.mpr ⟨U,⟨inF,y,inK,inA,hit⟩,subset_closure hit⟩
    obtain ⟨U,used,hit⟩ := mem_iUnion₂.mp (closure_minimal cover
      (few.isClosed_biUnion (f := closure) fun _ _ => isClosed_closure) adherent)
    exact (valid.1 U used.1).2 hit
  let select := Set.Infinite.natEmbedding active many
  let patch := fun n => (select n).val
  have distinct : Function.Injective patch := Subtype.val_injective.comp select.injective
  choose y inK hit using fun n =>
    (show ∃ y ∈ K, y ∈ A ∩ patch n from (select n).property.2)
  refine ⟨y,fun n => (hit n).1,tendsto_nhds.mpr ?_⟩
  intro V opened contains
  have cover : K ∩ Vᶜ ⊆ ⋃ U ∈ F, U := by
    rintro z ⟨inK,away⟩
    obtain ⟨U,inF,belongs⟩ := mem_sUnion.mp
      ((mem_insert_iff.mp (inside inK)).resolve_left (fun eq => away (eq.symm ▸ contains))).2
    exact mem_iUnion₂.mpr ⟨U,inF,belongs⟩
  obtain ⟨T,chosen,few,covers⟩ := (compact.inter_right opened.isClosed_compl).elim_finite_subcover_image
    (b := F) (c := id) (fun U h => (valid.1 U h).1) cover
  have avoid := (distinct.tendsto_cofinite.mono_left atTop_le_cofinite).eventually
    (show ∀ᶠ U in cofinite, U ∉ T from few.compl_mem_cofinite)
  filter_upwards [avoid] with n fresh
  by_contra outside
  obtain ⟨U,used,belongs⟩ := mem_iUnion₂.mp (covers ⟨inK n,outside⟩)
  have ne : patch n ≠ U := fun eq => fresh (eq.symm ▸ used)
  exact disjoint_left.mp (valid.2 (select n).property.1 (chosen used) ne)
    (hit n) ⟨(hit n).1,belongs⟩
abbrev HereditaryHausdorffKSpacesAreFrechet := @p388_l05_a

end Wilansky.TopologyForAnalysis.Appendix
