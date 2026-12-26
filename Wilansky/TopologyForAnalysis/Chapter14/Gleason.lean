import Wilansky.TopologyForAnalysis.Chapter14.Minimal
import Wilansky.TopologyForAnalysis.Chapter14.Punctures

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Set Topology TopologicalSpace Function Chapter08
universe u
variable {X D : Type u} [TopologicalSpace X] [TopologicalSpace D]

theorem overIdentity [T2Space D] {u : D → X} (minimal : MinimalMap u)
    (v : C(D,D)) (over : ∀ x, u (v x) = u x) : ∀ x, v x = x := by
  intro x
  by_contra moved
  obtain ⟨U,V,left,right,hv,hx,apart⟩ := t2_separation moved
  let A := V ∩ v ⁻¹' U
  have full : range u ⊆ u '' Aᶜ := by
    rintro _ ⟨y,rfl⟩
    by_cases hit : y ∈ A
    · exact ⟨v y,fun again => disjoint_left.mp apart hit.2 again.1,over y⟩
    exact ⟨y,hit,rfl⟩
  have all := minimal.2 _ (right.inter (left.preimage v.continuous)).isClosed_compl full
  exact (show x ∈ Aᶜ by rw [all]; trivial) ⟨hx,hv⟩

theorem p325_l16 [CompactSpace X] [T2Space X] [DiscreteTopology D] (i : D → X)
    (dense : DenseRange i) :
    ∃ F : Set (Beta D), IsClosed F ∧ ∃ u : C(↥F,X), Surjective u ∧ MinimalMap u ∧
      ∃ r : C(Beta D,↥F), LeftInverse r Subtype.val := by
  let f := extendCompact (⟨i,continuous_of_discreteTopology⟩ : C(D,X))
  have onto : range f = univ := eq_univ_of_forall fun x =>
    closure_minimal (by rintro _ ⟨d,rfl⟩; exact ⟨eta d,extendCompact_eta _ d⟩)
      (isCompact_range f.continuous).isClosed (dense x)
  obtain ⟨F,closed,minimal,full⟩ := theorem_14_2_1 f.continuous
  haveI := isCompact_iff_compactSpace.mp closed.isCompact
  let u : C(↥F,X) := ⟨F.restrict f,minimal.1⟩
  have covers : Surjective u := by
    intro x
    obtain ⟨y,hit,rfl⟩ := (show x ∈ f '' F by rw [full,onto]; trivial)
    exact ⟨⟨y,hit⟩,rfl⟩
  choose sectionMap right using covers
  let r := extendCompact (⟨sectionMap ∘ i,continuous_of_discreteTopology⟩ : C(D,↥F))
  have agrees : u ∘ r = f :=
    etaDense.equalizer (u.continuous.comp r.continuous) f.continuous
      (funext fun d => by simp [f,r,right])
  exact ⟨F,closed,u,fun x => ⟨sectionMap x,right x⟩,minimal,r,overIdentity minimal
    ⟨r ∘ Subtype.val,r.continuous.comp continuous_subtype_val⟩
      fun x => congrFun agrees x.val⟩
abbrev MinimalBetaRetract := @p325_l16 -- 325:16-59 | Extend a discretized dense map, minimize its closed support, and extend a section to obtain a retraction.

abbrev Discretization (X : Type u) := WithTopology X ⊥
instance discretizedSpace (X : Type u) : DiscreteTopology (Discretization X) :=
  discreteTopology_iff_isOpen_singleton.mpr fun _ => trivial

theorem theorem_14_2_2 (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    ∃ (F : Type u) (_ : TopologicalSpace F), CompactSpace F ∧ T2Space F ∧
      ExtremallyDisconnected F ∧ ∃ u : F → X, MinimalMap u ∧ Surjective u := by
  let i : Discretization X ≃ X := WithTopology.equiv X ⊥
  obtain ⟨F,closed,u,onto,minimal,r,fixes⟩ := p325_l16 i i.surjective.denseRange
  haveI := (example_14_1_1 (X := Discretization X)).1
  exact ⟨F,inferInstance,isCompact_iff_compactSpace.mp closed.isCompact,inferInstance,
    theorem_14_1_3_iii continuous_subtype_val r.continuous fixes,u,minimal,onto⟩
abbrev GleasonCover := theorem_14_2_2 -- 325:24-59 | Every compact Hausdorff space has a minimal cover by a compact Hausdorff space with open closures.

theorem p327_l13 [CompactSpace D] [T2Space D] [ExtremallyDisconnected D]
    [CompactSpace X] [T2Space X] [ExtremallyDisconnected X]
    {u : D → X} (minimal : MinimalMap u) (onto : Surjective u) : IsHomeomorph u :=
  theorem_14_2_5 minimal onto
abbrev GleasonOverStonean := @p327_l13 -- 327:13-15 | A Gleason cover over a Stonean space is a homeomorphism.

theorem problem_14_1_204 :
    ∃ (F : Type) (_ : TopologicalSpace F), Nonempty F ∧ CompactSpace F ∧ T2Space F ∧
      ExtremallyDisconnected F ∧ ∀ x : F, ¬ IsOpen ({x} : Set F) := by
  obtain ⟨F,t,compact,hausdorff,property,u,minimal,onto⟩ := theorem_14_2_2 unitInterval
  refine ⟨F,t,⟨(onto 0).choose⟩,compact,hausdorff,property,fun x opened => ?_⟩
  have closed := minimal.1.isClosedMap _ opened.isClosed_compl
  have missing := mt (minimal.2 _ opened.isClosed_compl) (compl_ne_univ.mpr (singleton_nonempty x))
  have equal : (u '' {x}ᶜ)ᶜ = {u x} := by
    have small : (u '' {x}ᶜ)ᶜ ⊆ {u x} := by
      intro y outside
      obtain ⟨z,rfl⟩ := onto y
      by_cases same : z = x
      · rw [same]; rfl
      exact (outside ⟨z,same,rfl⟩).elim
    obtain ⟨y,_,miss⟩ := not_subset.mp missing
    have same : y = u x := small miss
    subst y
    exact Subset.antisymm small (singleton_subset_iff.mpr miss)
  have clopen : IsClopen ({u x} : Set unitInterval) :=
    ⟨isClosed_singleton,equal ▸ closed.isOpen_compl⟩
  have full := (preconnectedSpace_iff_clopen.mp inferInstance _ clopen).resolve_left
    (singleton_nonempty _).ne_empty
  have unique (y : unitInterval) : y = u x := show y ∈ {u x} by rw [full]; trivial
  exact zero_ne_one ((unique 0).trans (unique 1).symm)
abbrev PerfectStoneanCoverOfInterval := problem_14_1_204 -- 324:20-23 | An isolated point in a minimal cover of the interval would isolate its image.

theorem embedByDense [CompactSpace X] [T2Space X] [ExtremallyDisconnected X]
    [DiscreteTopology D] (i : D → X) (dense : DenseRange i) :
    ∃ e : X → Beta D, IsEmbedding e := by
  obtain ⟨F,closed,u,onto,minimal,_⟩ := p325_l16 i dense
  haveI := isCompact_iff_compactSpace.mp closed.isCompact
  obtain ⟨h,_⟩ := isHomeomorph_iff_exists_homeomorph.mp (theorem_14_2_5 minimal onto)
  exact ⟨_,IsEmbedding.subtypeVal.comp h.symm.isEmbedding⟩

theorem problem_14_2_102 [CompactSpace X] [T2Space X] [ExtremallyDisconnected X] :
    ∃ e : X → Beta (Discretization X), IsEmbedding e :=
  embedByDense (WithTopology.equiv X ⊥) (WithTopology.equiv X ⊥).surjective.denseRange
abbrev StoneanEmbedsInDiscreteBeta := @problem_14_2_102 -- 327:31-38 | Embed by the discrete copy of the entire carrier.
theorem problem_14_2_103 [CompactSpace X] [T2Space X] [ExtremallyDisconnected X]
    {S : Set X} (dense : Dense S) : ∃ e : X → Beta (Discretization S), IsEmbedding e :=
  embedByDense (Subtype.val ∘ WithTopology.equiv S ⊥)
    (by rw [DenseRange,range_comp,(WithTopology.equiv S ⊥).surjective.range_eq,
      image_univ,Subtype.range_val]; exact dense)
abbrev StoneanDenseCardinalEmbedding := @problem_14_2_103 -- 327:39-40 | It suffices to discretize the dense subset.
theorem problem_14_2_104_a [T35Space X] [ExtremallyDisconnected X] [DiscreteTopology D]
    (i : D → X) (dense : DenseRange i) : ∃ e : X → Beta D, IsEmbedding e := by
  haveI := lemma_14_1_1 (X := X)
  obtain ⟨e,emb⟩ := embedByDense _ (etaDense.comp dense etaContinuous)
  exact ⟨e ∘ eta,emb.comp etaEmbedding⟩
abbrev DenseCardinalEmbeddingViaBeta := @problem_14_2_104_a -- 327:41-46 | The same dense-cardinal bound holds for Tychonoff sources via beta.
theorem problem_14_2_104_b {Z : Type} [TopologicalSpace Z] [SeparableSpace Z]
    [T35Space Z] [ExtremallyDisconnected Z] : ∃ e : Z → Beta ℕ, IsEmbedding e := by
  cases isEmpty_or_nonempty Z with
  | inl empty => exact ⟨isEmptyElim,⟨⟨Subsingleton.elim _ _⟩,fun z => isEmptyElim z⟩⟩
  | inr inhabited => exact problem_14_2_104_a _ (denseRange_denseSeq Z)
abbrev SeparableEmbedsInBetaNaturals := @problem_14_2_104_b -- 327:43-46 | Separable spaces in this class embed in beta naturals.
theorem problem_14_2_105 :
    ∃ (F : Type) (_ : TopologicalSpace F), CompactSpace F ∧ T2Space F ∧ ExtremallyDisconnected F ∧
      ∀ (D : Type) [TopologicalSpace D] [DiscreteTopology D], ¬ Nonempty (F ≃ₜ Beta D) := by
  obtain ⟨F,t,inhabited,compact,hausdorff,property,perfect⟩ := problem_14_1_204
  refine ⟨F,t,compact,hausdorff,property,?_⟩
  rintro D _ _ ⟨h⟩
  obtain ⟨_,_,x,rfl⟩ := mem_closure_iff.mp (etaDense (h inhabited.some)) univ isOpen_univ trivial
  have opened : IsOpen ({eta x} : Set (Beta D)) := by simpa using etaOpen {x} (isOpen_discrete _)
  exact perfect (h.symm (eta x)) (by simpa using h.symm.isOpenMap _ opened)
abbrev StoneanNeedNotBeDiscreteBeta := problem_14_2_105 -- 327:47-49 | A perfect nonempty cover cannot be any discrete beta.

end Wilansky.TopologyForAnalysis.Chapter14
