import Wilansky.TopologyForAnalysis.Chapter14.Remainder
import Mathlib.Topology.NatEmbedding

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace Chapter05 Chapter08 Chapter14
variable {X : Type*} [TopologicalSpace X]

theorem p361_l27 [T2Space X] (charts : ∀ x : X, ∃ S ∈ 𝓝 x, ExtremallyDisconnected S) :
    ExtremallyDisconnected X := by
  apply theorem_14_1_1.mpr
  intro U V left right apart
  apply disjoint_left.mpr
  intro x first second
  obtain ⟨S,near,property⟩ := charts x
  let z : S := ⟨x,mem_of_mem_nhds near⟩
  let j := (Subtype.val : S → X)
  have lift {A : Set X} (adherent : x ∈ closure A) : z ∈ closure (j ⁻¹' A) := by
    rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
    change x ∈ closure (j '' (j ⁻¹' A))
    apply mem_closure_iff_nhds.mpr
    intro N around
    obtain ⟨y,⟨hit,inside⟩,member⟩ :=
      mem_closure_iff_nhds.mp adherent _ (inter_mem around near)
    exact ⟨y,hit,⟨y,inside⟩,member,rfl⟩
  have separated := theorem_14_1_1.mp property _ _ (left.preimage continuous_subtype_val)
    (right.preimage continuous_subtype_val) (apart.preimage j)
  exact disjoint_left.mp separated (lift first) (lift second)
abbrev LocallyExtremallyDisconnectedHausdorff := @p361_l27

private theorem denseOpenTest (extend : ∀ S : Set X, IsOpen S → Dense S →
    CStarEmbedded (Subtype.val : S → X)) : ExtremallyDisconnected X := by
  constructor
  intro U opened
  -- The frontier is precisely where a two-valued test might fail to be continuous.
  let D := U ∪ (closure U)ᶜ
  have dense : Dense D := by
    intro x
    by_cases hit : x ∈ closure U
    · exact closure_mono (show U ⊆ D from subset_union_left) hit
    exact subset_closure (show x ∈ D from Or.inr hit)
  let j := (Subtype.val : D → X)
  have both : IsClopen (j ⁻¹' U) := by
    refine ⟨?_,opened.preimage continuous_subtype_val⟩
    have same : j ⁻¹' U = j ⁻¹' closure U := by
      exact Subset.antisymm (preimage_mono subset_closure)
        (fun z hit => z.property.resolve_right fun outside => outside hit)
    rw [same]
    exact isClosed_closure.preimage continuous_subtype_val
  obtain ⟨f,zero,one,bounds⟩ := clopenSeparates both (Subset.rfl) (Subset.rfl)
  obtain ⟨F,agrees⟩ := extend D (opened.union isClosed_closure.isOpen_compl) dense f
    ⟨⟨1,by rintro _ ⟨z,rfl⟩; exact (bounds z).2⟩,
      ⟨0,by rintro _ ⟨z,rfl⟩; exact (bounds z).1⟩⟩
  have vanishes : EqOn F (fun _ => (0 : ℝ)) U := by
    intro x hit
    let z : D := ⟨x,Or.inl hit⟩
    exact (show F x = f z from congrFun agrees z).trans (zero (show z ∈ j ⁻¹' U from hit))
  have same : closure U = F ⁻¹' ({1}ᶜ : Set ℝ) := by
    ext x
    change x ∈ closure U ↔ F x ≠ 1
    constructor
    · intro hit equal
      have value : F x = 0 := vanishes.closure F.continuous continuous_const hit
      exact zero_ne_one (value.symm.trans equal)
    intro different
    by_contra outside
    let z : D := ⟨x,Or.inr outside⟩
    exact different ((show F x = f z from congrFun agrees z).trans
      (one (show z ∈ (j ⁻¹' U)ᶜ from fun hit => outside (subset_closure hit))))
  rw [same]
  exact isOpen_compl_singleton.preimage F.continuous

theorem p361_l38 [T35Space X] (extend : ∀ S : Set X, IsOpen S →
    CStarEmbedded (Subtype.val : S → X)) : ExtremallyDisconnected X :=
  denseOpenTest fun S opened _ => extend S opened
abbrev OpenBoundedRealExtensionForcesOpenClosures := @p361_l38

theorem p361_l42 [T35Space X] (extend : ∀ S : Set X, Dense S →
    CStarEmbedded (Subtype.val : S → X)) : ExtremallyDisconnected X :=
  denseOpenTest fun S _ dense => extend S dense
abbrev DenseBoundedRealExtensionForcesOpenClosures := @p361_l42

private theorem embedBetaNaturals [CompactSpace X] [T2Space X] [Infinite X]
    [ExtremallyDisconnected X] : ∃ F : C(Beta ℕ,X), IsEmbedding F := by
  obtain ⟨U,many,opened,apart⟩ := exists_seq_infinite_isOpen_pairwise_disjoint X
  choose x inside using fun n => (many n).nonempty
  obtain ⟨F,agrees⟩ := lemma_8_3_2 (⟨x,continuous_of_discreteTopology⟩ : C(ℕ,X))
  let region := fun A : Set (Beta ℕ) => ⋃ n : ℕ, ⋃ (_ : eta n ∈ A), U n
  have openRegion (A) : IsOpen (region A) := isOpen_iUnion fun n => isOpen_iUnion fun _ => opened n
  have maps {A : Set (Beta ℕ)} (openA : IsOpen A) {z : Beta ℕ} (hit : z ∈ A) :
      F z ∈ closure (region A) := by
    have alternative : z ∉ A ∨ F z ∈ closure (region A) :=
      etaDense.induction_on z (openA.isClosed_compl.union (isClosed_closure.preimage F.continuous))
        (fun n => or_iff_not_imp_left.mpr fun present => by
          change F (eta n) ∈ closure (region A)
          rw [show F (eta n) = x n from congrFun agrees n]
          exact subset_closure (mem_iUnion₂.mpr ⟨n,not_not.mp present,inside n⟩))
    exact alternative.resolve_left (not_not.mpr hit)
  refine ⟨F,theorem_5_4_9 F.continuous ?_⟩
  intro z w equal
  by_contra different
  obtain ⟨A,B,openA,openB,hz,hw,separate⟩ := t2_separation different
  have disjoint : Disjoint (region A) (region B) := by
    apply disjoint_iUnion_left.mpr
    intro i
    apply disjoint_iUnion_left.mpr
    intro hi
    apply disjoint_iUnion_right.mpr
    intro j
    apply disjoint_iUnion_right.mpr
    intro hj
    exact apart (show i ≠ j from fun same => disjoint_left.mp separate hi (same.symm ▸ hj))
  have closedApart := theorem_14_1_1.mp (inferInstanceAs (ExtremallyDisconnected X))
    _ _ (openRegion A) (openRegion B) disjoint
  exact disjoint_left.mp closedApart (maps openA hz) (equal.symm ▸ maps openB hw)

theorem p361_l52 [CompactSpace X] [T2Space X]
    (hereditary : ∀ S : Set X, ExtremallyDisconnected S) : Finite X := by
  by_contra! infinite
  haveI := hereditary univ
  haveI : ExtremallyDisconnected X := extremallyDisconnected_of_homeo (Homeomorph.Set.univ X)
  obtain ⟨F,embedding⟩ := embedBetaNaturals (X := X)
  -- Heredity applies to the image of the remainder, not just to the whole compactification.
  let j := F ∘ (Subtype.val : naturalBoundary → Beta ℕ)
  have copy : IsEmbedding j := embedding.comp IsEmbedding.subtypeVal
  haveI := hereditary (range j)
  exact problem_14_1_203_a (extremallyDisconnected_of_homeo copy.toHomeomorph.symm)
abbrev CompactHausdorffHereditarilyExtremallyDisconnectedFinite := @p361_l52

theorem p360_l62 [CompactSpace X] [T2Space X]
    (hereditary : ∀ S : Set X, ExtremallyDisconnected S) : DiscreteTopology X := by
  haveI := p361_l52 hereditary
  infer_instance
abbrev CompactHausdorffHereditarilyExtremallyDisconnectedDiscrete := @p360_l62

end Wilansky.TopologyForAnalysis.Appendix
