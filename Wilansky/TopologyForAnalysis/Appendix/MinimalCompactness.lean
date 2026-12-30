import Wilansky.TopologyForAnalysis.Chapter05.LocalCompactness
import Wilansky.TopologyForAnalysis.Chapter08.OnePoint
import Wilansky.TopologyForAnalysis.Chapter08.Remainders

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Topology Chapter04 Chapter05 Chapter08
variable {X K : Type*} [t : TopologicalSpace X] [TopologicalSpace K]

-- Identify the extra point z with p. An open set containing p must also
-- contain the trace of a neighborhood of z in the compactification.
private def attachPoint (e : X → K) (p : X) (z : K) : TopologicalSpace X where
  IsOpen U := IsOpen U ∧ (p ∈ U → z ∉ closure (e '' Uᶜ))
  isOpen_univ := ⟨isOpen_univ,by simp⟩
  isOpen_inter U V left right := by
    refine ⟨left.1.inter right.1,fun hit => ?_⟩
    rw [compl_inter,image_union,closure_union]
    exact fun h => h.elim (left.2 hit.1) (right.2 hit.2)
  isOpen_sUnion family opened := by
    refine ⟨isOpen_sUnion (fun U member => (opened U member).1),?_⟩
    rintro ⟨U,member,hit⟩
    exact fun h => (opened U member).2 hit (closure_mono
      (image_mono (compl_subset_compl.mpr (subset_sUnion_of_mem member))) h)

variable {e : X → K} {p : X} {z : K} {A B : Set X}

private theorem attachedClosed (closed : IsClosed[attachPoint e p z] A) :
    IsClosed A ∧ (p ∉ A → z ∉ closure (e '' A)) := by
  have opened := (@isOpen_compl_iff X A (attachPoint e p z)).mpr closed
  exact ⟨isOpen_compl_iff.mp opened.1,fun miss => by
    simpa only [compl_compl] using opened.2 miss⟩

private theorem attachedPoints [T1Space X] [T1Space K] (p : X) (outside : z ∉ range e) :
    @T1Space X (attachPoint e p z) := by
  refine @T1Space.mk X (attachPoint e p z) fun y =>
    (@isOpen_compl_iff X {y} (attachPoint e p z)).mp ⟨isOpen_compl_singleton,fun _ => ?_⟩
  rw [compl_compl,image_singleton,closure_singleton]
  exact fun same => outside ⟨y,(mem_singleton_iff.mp same).symm⟩

private theorem missesPair (embedding : IsEmbedding e)
    (closed : IsClosed[attachPoint e p z] A) (miss : p ∉ A) :
    Disjoint ({e p,z} : Set K) (closure (e '' A)) := by
  obtain ⟨original,away⟩ := attachedClosed closed
  apply disjoint_left.mpr
  rintro _ (rfl | rfl) hit
  · exact miss (original.closure_subset (by
      rw [embedding.closure_eq_preimage_closure_image]; exact hit))
  · exact away miss hit

-- Place both representatives on the same side before applying Urysohn.
private theorem attachedSeparation [T4Space K] (embedding : IsEmbedding e)
    (left : IsClosed[attachPoint e p z] A) (right : IsClosed[attachPoint e p z] B)
    (apart : Disjoint (closure (e '' A)) (closure (e '' B))) :
    @CompletelySeparated X (attachPoint e p z) A B := by
  have pair : IsClosed ({e p,z} : Set K) := ((finite_singleton z).insert (e p)).isClosed
  have enlarge : ∃ F G : Set K, IsClosed F ∧ IsClosed G ∧ Disjoint F G ∧
      e '' A ⊆ F ∧ e '' B ⊆ G ∧ ((e p ∈ F ∧ z ∈ F) ∨ (e p ∈ G ∧ z ∈ G)) := by
    by_cases hit : p ∈ A
    · have miss : p ∉ B := fun other => disjoint_left.mp apart
        (subset_closure (mem_image_of_mem e hit)) (subset_closure (mem_image_of_mem e other))
      exact ⟨closure (e '' A) ∪ {e p,z},closure (e '' B),isClosed_closure.union pair,isClosed_closure,
        disjoint_union_left.mpr ⟨apart,missesPair embedding right miss⟩,
        subset_closure.trans subset_union_left,subset_closure,
        .inl ⟨.inr (.inl rfl),.inr (.inr rfl)⟩⟩
    · exact ⟨closure (e '' A),closure (e '' B) ∪ {e p,z},isClosed_closure,isClosed_closure.union pair,
        disjoint_union_right.mpr ⟨apart,(missesPair embedding left hit).symm⟩,
        subset_closure,subset_closure.trans subset_union_left,
        .inr ⟨.inr (.inl rfl),.inr (.inr rfl)⟩⟩
  obtain ⟨F,G,first,second,separated,inF,inG,together⟩ := enlarge
  obtain ⟨f,zero,one,bounds⟩ := theorem_4_2_11 first second separated
  have same : f z = f (e p) := by
    rcases together with ⟨a,b⟩ | ⟨a,b⟩
    · exact (zero b).trans (zero a).symm
    · exact (one b).trans (one a).symm
  have regular : Continuous[attachPoint e p z,inferInstance] (f ∘ e) := by
    apply (@continuous_def X ℝ (attachPoint e p z) _ (f ∘ e)).mpr
    intro U opened
    refine ⟨opened.preimage (f.continuous.comp embedding.continuous),fun hit near => ?_⟩
    have away : z ∈ (f ⁻¹' U)ᶜ := closure_minimal (s := e '' ((f ∘ e) ⁻¹' U)ᶜ)
      (by rintro _ ⟨y,miss,rfl⟩; exact miss) (opened.preimage f.continuous).isClosed_compl near
    exact away (show f z ∈ U by rw [same]; exact hit)
  exact ⟨@ContinuousMap.mk X ℝ (attachPoint e p z) _ (f ∘ e) regular,
    fun _ h => zero (inF (mem_image_of_mem _ h)),
    fun _ h => one (inG (mem_image_of_mem _ h)),fun _ => bounds _⟩

private theorem attachedTychonoff [T1Space X] [T4Space K] (embedding : IsEmbedding e)
    (p : X) (outside : z ∉ range e) : @T35Space X (attachPoint e p z) := by
  have points := attachedPoints p outside
  refine (@p081_l13 X (attachPoint e p z)).mpr ⟨?_,points⟩
  apply (@p081_l10 X (attachPoint e p z)).mpr
  intro y F closed miss
  apply attachedSeparation embedding (points.t1 y) closed
  rw [image_singleton,closure_singleton,disjoint_singleton_left]
  intro near
  exact miss ((attachedClosed closed).1.closure_subset (by
    rw [embedding.closure_eq_preimage_closure_image]; exact near))

private theorem attachedNormal [T4Space X] (p : X) {z : Beta X} (outside : z ∉ range eta) :
    @T4Space X (attachPoint eta p z) := by
  refine (@p069_l04 X (attachPoint eta p z)).mpr
    ⟨@NormalSpace.mk X (attachPoint eta p z) ?_,attachedPoints p outside⟩
  intro A B left right apart
  apply @separatedOutside X (attachPoint eta p z) A B
  apply attachedSeparation etaEmbedding left right
  obtain ⟨f,zero,one,bounds⟩ := theorem_4_2_11 (attachedClosed left).1
    (attachedClosed right).1 apart
  obtain ⟨F,agrees⟩ := problem_8_3_1 f ⟨⟨1,by rintro _ ⟨a,rfl⟩; exact (bounds a).2⟩,
    ⟨0,by rintro _ ⟨a,rfl⟩; exact (bounds a).1⟩⟩
  apply disjoint_left.mpr
  intro w first second
  have atZero : F w = 0 := by
    refine closure_minimal (s := eta '' A) ?_ (isClosed_eq F.continuous
      (continuous_const (y := (0 : ℝ)))) first
    rintro _ ⟨a,h,rfl⟩; exact (congrFun agrees a).trans (zero h)
  have atOne : F w = 1 := by
    refine closure_minimal (s := eta '' B) ?_ (isClosed_eq F.continuous
      (continuous_const (y := (1 : ℝ)))) second
    rintro _ ⟨b,h,rfl⟩; exact (congrFun agrees b).trans (one h)
  exact zero_ne_one (atZero.symm.trans atOne)

private theorem noExtraPoint [T35Space X]
    (unchanged : ∀ p : X, ∀ z : Beta X, z ∉ range eta → attachPoint eta p z = t) :
    CompactSpace X := by
  apply compactOfEtaOnto
  intro z
  by_contra outside
  obtain ⟨p,_⟩ := (etaDense (X := X)).exists_mem_open isOpen_univ ⟨z,trivial⟩
  obtain ⟨U,V,openU,openV,first,second,apart⟩ :=
    t2_separation (show eta p ≠ z from fun same => outside ⟨p,same⟩)
  have opened : IsOpen[attachPoint eta p z] (eta ⁻¹' U) := by
    rw [unchanged p z outside]
    exact openU.preimage etaContinuous
  apply opened.2 first
  apply mem_closure_iff.mpr
  intro W openW hit
  obtain ⟨y,inW,inV⟩ := etaDense.exists_mem_open (openW.inter openV) ⟨z,hit,second⟩
  exact ⟨eta y,inW,y,fun inside => disjoint_left.mp apart inside inV,rfl⟩

theorem p355_l29_a [T35Space X]
    (minimal : ∀ s : TopologicalSpace X, t ≤ s → @T35Space X s → s = t) : CompactSpace X :=
  noExtraPoint fun p z outside => minimal (attachPoint eta p z) (fun _ opened => opened.1)
    (attachedTychonoff etaEmbedding p outside)
abbrev MinimalTychonoffCompact := @p355_l29_a

theorem p355_l29_b [T4Space X]
    (minimal : ∀ s : TopologicalSpace X, t ≤ s → @T4Space X s → s = t) : CompactSpace X :=
  noExtraPoint fun p z outside => minimal (attachPoint eta p z) (fun _ opened => opened.1)
    (attachedNormal p outside)
abbrev MinimalTFourCompact := @p355_l29_b

open OnePoint in
theorem p355_l29_c [LocallyCompactSpace X] [T2Space X]
    (minimal : ∀ s : TopologicalSpace X, t ≤ s → @LocallyCompactSpace X s →
      @T2Space X s → s = t) : CompactSpace X := by
  classical
  cases isEmpty_or_nonempty X with
  | inl empty => exact isCompact_univ_iff.mp (Set.toFinite _).isCompact
  | inr points =>
    obtain ⟨p⟩ := points
    let e : X → OnePoint X := (↑)
    have separated : @T35Space X (attachPoint e p ∞) :=
      attachedTychonoff isOpenEmbedding_coe.isEmbedding p infty_notMem_range_coe
    have hausdorff := (@p066_l07 X (attachPoint e p ∞)).2.2.1
      ((@p066_l07 X (attachPoint e p ∞)).2.1 separated)
    have compact : @CompactSpace X (attachPoint e p ∞) := by
      apply (@p100_l50 X (attachPoint e p ∞)).mpr
      intro ι U opened cover
      obtain ⟨i,hit⟩ := mem_iUnion.mp (cover (mem_univ p))
      obtain ⟨L,⟨_,small⟩,inside⟩ := hasBasis_nhds_infty.mem_iff.mp
        (isClosed_closure.isOpen_compl.mem_nhds ((opened i).2 hit))
      obtain ⟨J,rest⟩ := small.elim_finite_subcover U (fun j => (opened j).1)
        ((subset_univ _).trans cover)
      refine ⟨insert i J,fun y _ => ?_⟩
      by_cases member : y ∈ L
      · obtain ⟨j,chosen,contains⟩ := mem_iUnion₂.mp (rest member)
        exact mem_iUnion₂.mpr ⟨j,Finset.mem_insert_of_mem chosen,contains⟩
      · refine mem_iUnion₂.mpr ⟨i,Finset.mem_insert_self _ _,?_⟩
        by_contra missing
        exact inside (.inl (mem_image_of_mem e member)) (subset_closure (mem_image_of_mem e missing))
    have same := minimal (attachPoint e p ∞) (fun _ opened => opened.1)
      (@theorem_5_4_11_b X (attachPoint e p ∞) compact hausdorff) hausdorff
    rwa [same] at compact
abbrev MinimalLocallyCompactHausdorffCompact := @p355_l29_c

theorem p355_l33 [T3Space X] [CompletelyRegularSpace X]
    (minimal : ∀ s : TopologicalSpace X, t ≤ s → @T3Space X s → s = t) : CompactSpace X := by
  haveI : T35Space X := p081_l13.mpr ⟨inferInstance,inferInstance⟩
  exact p355_l29_a fun s weaker separated => minimal s weaker ((@p066_l07 X s).2.1 separated)
abbrev MinimalTThreeCompletelyRegularCompact := @p355_l33

end Wilansky.TopologyForAnalysis.Appendix
