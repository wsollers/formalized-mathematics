import Wilansky.TopologyForAnalysis.Chapter08.Beta
import Wilansky.TopologyForAnalysis.Chapter08.OnePoint
import Wilansky.TopologyForAnalysis.Chapter04.DenseRestrictions

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology OnePoint Chapter05
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {e : X → Y} {j : X → Z}

def definition_8_4_1 (e : X → Y) := CompactSpace Y ∧ IsEmbedding e ∧ DenseRange e
abbrev Compactification := @definition_8_4_1
def p172_l04 (e : X → Y) := Compactification e ∧ T2Space Y
abbrev HausdorffCompactification := @p172_l04

theorem p172_l05 [CompactSpace Y] {D : Set Y} (dense : Dense D) :
    Compactification (Subtype.val : D → Y) :=
  ⟨inferInstance,IsEmbedding.subtypeVal,by rwa [DenseRange,Subtype.range_coe]⟩
abbrev DenseInCompactGivesCompactification := @p172_l05

theorem p172_l08 [NoncompactSpace X] : Compactification ((↑) : X → OnePoint X) :=
  ⟨inferInstance,isOpenEmbedding_coe.isEmbedding,denseRange_coe⟩
abbrev NoncompactSourceOnePointCompactification := @p172_l08

theorem p172_l10 [T35Space X] : HausdorffCompactification (eta (X := X)) :=
  ⟨⟨inferInstance,etaEmbedding,etaDense⟩,inferInstance⟩
abbrev CanonicalBetaCompactification := @p172_l10

theorem theorem_8_4_1 [LocallyCompactSpace X] [T2Space X]
    (ambient : HausdorffCompactification e) : IsOpen (range e) := by
  obtain ⟨⟨_,embedding,dense⟩,separated⟩ := ambient
  haveI : LocallyCompactSpace (range e) :=
    embedding.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  exact theorem_5_4_13 dense
abbrev LocallyCompactCopyOpen := @theorem_8_4_1

def p172_l29 (e : X → Y) (j : X → Z) :=
  ∃ h : C(Y,Z), Function.Surjective h ∧ h ∘ e = j
abbrev Dominates := @p172_l29

theorem p172_l27_refl (e : X → Y) : Dominates e e :=
  ⟨ContinuousMap.id Y,Function.surjective_id,rfl⟩
abbrev CompactificationDominatesItself := @p172_l27_refl

theorem p172_l27_trans {W : Type*} [TopologicalSpace W] {k : X → W}
    (first : Dominates e j) (second : Dominates j k) : Dominates e k := by
  obtain ⟨f,ontoF,agreesF⟩ := first
  obtain ⟨g,ontoG,agreesG⟩ := second
  exact ⟨g.comp f,ontoG.comp ontoF,funext fun x =>
    (congrArg g (congrFun agreesF x)).trans (congrFun agreesG x)⟩
abbrev CompactificationDominationTransitive := @p172_l27_trans

def p173_l39 (e : X → Y) (j : X → Z) := ∃ h : Y ≃ₜ Z, h ∘ e = j
abbrev EquivalentOver := @p173_l39

theorem ontoOfDense [CompactSpace Y] [T2Space Z] (h : C(Y,Z))
    (dense : DenseRange j) (agrees : h ∘ e = j) : Function.Surjective h := by
  subst j
  exact fun z => closure_minimal (range_comp_subset_range _ _)
    (isCompact_range h.continuous).isClosed (dense z)

theorem p172_l39 (source : Compactification e) (target : Compactification j)
    (h : C(Y,Z)) (agrees : h ∘ e = j) :
    IsEmbedding ((range e).restrict h) ∧ h '' range e = range j := by
  have equality : (range e).restrict h = j ∘ source.2.1.toHomeomorph.symm := by
    funext y
    obtain ⟨x,rfl⟩ := source.2.1.toHomeomorph.surjective y
    rw [Function.comp_apply,Homeomorph.symm_apply_apply]
    exact congrFun agrees x
  rw [equality,← range_comp,agrees]
  exact ⟨target.2.1.comp (Homeomorph.isEmbedding _),rfl⟩
abbrev ComparisonIdentifiesTheTwoCopies := @p172_l39

theorem p172_l43 [T2Space Y] (source : Compactification e) (target : Compactification j)
    (h : C(Y,Z)) (onto : Function.Surjective h) (agrees : h ∘ e = j) :
    h '' (range e)ᶜ = (range j)ᶜ := by
  have restricted := (p172_l39 source target h agrees).1
  have apart := Chapter04.lemma_4_3_1 source.2.2 h.continuous restricted
  rw [← range_comp,agrees] at apart
  refine Subset.antisymm (disjoint_left.mp apart) ?_
  intro z outside
  obtain ⟨y,rfl⟩ := onto z
  refine ⟨y,?_,rfl⟩
  rintro ⟨x,rfl⟩
  exact outside ⟨x,(congrFun agrees x).symm⟩
abbrev ComparisonMapsRemainderOntoRemainder := @p172_l43

theorem p172_l43_counterexample :
    letI : TopologicalSpace Bool := ⊤
    let e : Unit → Bool := fun _ => true
    let h : C(Bool,Unit) := ContinuousMap.const _ ()
    Compactification e ∧ Compactification (id : Unit → Unit) ∧
      Function.Surjective h ∧ h ∘ e = id ∧
      h '' (range e)ᶜ ≠ (range (id : Unit → Unit))ᶜ := by
  letI : TopologicalSpace Bool := ⊤
  let e : Unit → Bool := fun _ => true
  have dense : DenseRange e := by
    intro y
    apply mem_closure_iff.mpr
    intro U opened hit
    rcases (TopologicalSpace.isOpen_top_iff _).mp opened with empty | whole
    · exact (show False by simpa [empty] using hit).elim
    · exact ⟨true,by simp [whole],mem_range_self ()⟩
  have embedding : IsEmbedding e := ⟨⟨Subsingleton.elim _ _⟩,fun _ _ _ => Subsingleton.elim _ _⟩
  refine ⟨⟨inferInstance,embedding,dense⟩,⟨inferInstance,IsEmbedding.id,denseRange_id⟩,
    fun _ => ⟨false,Subsingleton.elim _ _⟩,funext fun _ => Subsingleton.elim _ _,?_⟩
  intro equal
  have hit : () ∈ (range (id : Unit → Unit))ᶜ := by
    rw [← equal]; exact ⟨false,by simp [e],rfl⟩
  exact hit (mem_range_self ())
abbrev IndiscreteComparisonLosesRemainder := p172_l43_counterexample

theorem theorem_8_4_2_a [LocallyCompactSpace X] [T2Space X] [NoncompactSpace X]
    (ambient : HausdorffCompactification e) : Dominates e ((↑) : X → OnePoint X) := by
  classical
  have opened := theorem_8_4_1 ambient
  obtain ⟨⟨compact,embedding,dense⟩,separated⟩ := ambient
  let collapse : Y → OnePoint X := fun y =>
    if member : y ∈ range e then ↑(embedding.toHomeomorph.symm ⟨y,member⟩) else ∞
  have agrees (x : X) : collapse (e x) = ↑x := by
    simp only [collapse,dif_pos (mem_range_self x)]
    exact congrArg ((↑) : X → OnePoint X) (embedding.toHomeomorph.symm_apply_apply x)
  have outside (y : Y) (member : y ∉ range e) : collapse y = ∞ := dif_neg member
  have regular : Continuous collapse := by
    apply continuous_def.mpr
    intro U openSet
    obtain ⟨openTrace,compactTrace⟩ := (p158_l09 U).mp openSet
    by_cases contains : ∞ ∈ U
    · have equality : (collapse ⁻¹' U)ᶜ = e '' (((↑) : X → OnePoint X) ⁻¹' U)ᶜ := by
        ext y
        by_cases member : y ∈ range e
        · obtain ⟨x,rfl⟩ := member
          rw [embedding.injective.mem_set_image]
          simp [agrees]
        · exact iff_of_false (by simp [outside y member,contains]) (fun hit =>
            member (image_subset_range _ _ hit))
      exact isClosed_compl_iff.mp (equality.symm ▸
        ((compactTrace contains).image embedding.continuous).isClosed)
    · have equality : collapse ⁻¹' U = e '' (((↑) : X → OnePoint X) ⁻¹' U) := by
        ext y
        by_cases member : y ∈ range e
        · obtain ⟨x,rfl⟩ := member
          rw [embedding.injective.mem_set_image]
          simp [agrees]
        · exact iff_of_false (by simp [outside y member,contains]) (fun hit =>
            member (image_subset_range _ _ hit))
      rw [equality]
      exact (show IsOpenEmbedding e from ⟨embedding,opened⟩).isOpenMap _ openTrace
  exact ⟨⟨collapse,regular⟩,ontoOfDense _ denseRange_coe (funext agrees),funext agrees⟩
abbrev CollapseToLeastCompactification := @theorem_8_4_2_a

theorem theorem_8_4_2_b [T35Space X] (ambient : HausdorffCompactification e) :
    Dominates eta e := by
  obtain ⟨⟨compact,embedding,dense⟩,separated⟩ := ambient
  obtain ⟨h,agrees⟩ := lemma_8_3_2 (⟨e,embedding.continuous⟩ : C(X,Y))
  exact ⟨h,ontoOfDense h dense agrees,agrees⟩
abbrev BetaGreatestCompactification := @theorem_8_4_2_b

theorem equivalentFromDense [T2Space Y] [T2Space Z] (left : DenseRange e)
    (right : DenseRange j) (forward : C(Y,Z)) (back : C(Z,Y))
    (agrees : forward ∘ e = j) (returns : back ∘ j = e) : EquivalentOver e j := by
  have inverse : back ∘ forward = id := left.equalizer
    (back.continuous.comp forward.continuous) continuous_id (by rw [Function.comp_assoc,agrees,returns]; rfl)
  have reverse : forward ∘ back = id := right.equalizer
    (forward.continuous.comp back.continuous) continuous_id (by rw [Function.comp_assoc,returns,agrees]; rfl)
  exact ⟨⟨⟨forward,back,congrFun inverse,congrFun reverse⟩,forward.continuous,back.continuous⟩,agrees⟩

theorem theorem_8_4_3 (first : HausdorffCompactification e)
    (second : HausdorffCompactification j) (forward : Dominates e j) (back : Dominates j e) :
    EquivalentOver e j := by
  obtain ⟨⟨_,_,left⟩,separatedLeft⟩ := first
  obtain ⟨⟨_,_,right⟩,separatedRight⟩ := second
  obtain ⟨h,_,agrees⟩ := forward
  obtain ⟨k,_,returns⟩ := back
  exact equivalentFromDense left right h k agrees returns
abbrev MutualDominationGivesEquivalence := @theorem_8_4_3

def p174_l09 (e : X → Y) (n : ℕ) :=
  Compactification e ∧ Nonempty (↥((range e)ᶜ) ≃ Fin n)
abbrev FinitePointCompactification := @p174_l09

def p174_l10 (e : X → Y) := Compactification e ∧ (range e)ᶜ.Infinite
abbrev InfinitePointCompactification := @p174_l10

def p174_l11 (e : X → Y) := Compactification e ∧ (range e)ᶜ.Countable
abbrev CountablePointCompactification := @p174_l11

theorem problem_8_4_1 [CompactSpace Y] (D : Set Y) :
    Compactification (Set.inclusion (subset_closure : D ⊆ closure D)) := by
  refine ⟨isCompact_iff_compactSpace.mp isClosed_closure.isCompact,
    IsEmbedding.subtypeVal.codRestrict _ _,fun z => ?_⟩
  rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,← range_comp]
  change z.val ∈ closure (range (Subtype.val : D → Y))
  rw [Subtype.range_coe]; exact z.property
abbrev ClosureCompactifiesSubspace := @problem_8_4_1

theorem problem_8_4_3 (first : HausdorffCompactification e)
    (second : HausdorffCompactification j) (a : Y) (b : Z)
    (left : range e = {a}ᶜ) (right : range j = {b}ᶜ) : EquivalentOver e j := by
  obtain ⟨⟨_,embedLeft,_⟩,separateLeft⟩ := first
  obtain ⟨⟨_,embedRight,_⟩,separateRight⟩ := second
  let l := equivOfIsEmbeddingOfRangeEq a e embedLeft left
  let r := equivOfIsEmbeddingOfRangeEq b j embedRight right
  exact ⟨l.symm.trans r,funext fun x => congrArg r (l.symm_apply_apply (x : OnePoint X))⟩
abbrev UniqueOnePointHausdorffCompactification := @problem_8_4_3

theorem problem_8_4_4 [CompactSpace X] [T2Space X] (ambient : HausdorffCompactification e) :
    EquivalentOver (id : X → X) e := by
  obtain ⟨⟨_,embedding,dense⟩,separated⟩ := ambient
  have onto : Function.Surjective e := fun y =>
    (isCompact_range embedding.continuous).isClosed.closure_subset (dense y)
  exact ⟨(isHomeomorph_iff_isEmbedding_surjective.mpr ⟨embedding,onto⟩).homeomorph e,rfl⟩
abbrev CompactHasOnlyTrivialHausdorffCompactification := @problem_8_4_4

end Wilansky.TopologyForAnalysis.Chapter08
