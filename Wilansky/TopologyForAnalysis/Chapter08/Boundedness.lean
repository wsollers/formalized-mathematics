import Wilansky.TopologyForAnalysis.Chapter08.Recovery
import Wilansky.TopologyForAnalysis.Chapter05.CountableCovers

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology TopologicalSpace OnePoint Chapter02 Chapter04 Chapter05 Chapter07
universe u
variable {X : Type u} [TopologicalSpace X]

theorem problem_8_6_7 : @Realcompact ℝ RightHalfOpenTopology := by
  letI : TopologicalSpace ℝ := RightHalfOpenTopology
  haveI : T4Space ℝ := example_5_3_2.1
  haveI : LindelofSpace ℝ := example_5_3_2.2
  exact theorem_8_6_3
abbrev RightHalfOpenLineRealcompact := problem_8_6_7

theorem problem_8_3_114 [T35Space X] (bounded : Pseudocompact X) (f : C(X,ℝ))
    (F : C(Beta X,ℝ)) (agrees : F ∘ eta = f) : range F = range f := by
  refine Subset.antisymm ?_ (by rw [← agrees]; exact range_comp_subset_range _ _)
  rintro _ ⟨z,rfl⟩
  let difference : C(Beta X,ℝ) := ⟨fun y => F y - F z,F.continuous.sub continuous_const⟩
  obtain ⟨x,same⟩ := problem_8_5_9 etaEmbedding etaDense (problem_8_5_101.mpr bounded)
    (F := difference) (y := z) (sub_self _)
  exact ⟨x,(congrFun agrees x).symm.trans (sub_eq_zero.mp same)⟩
abbrev PseudocompactExtensionsPreserveRange := @problem_8_3_114

theorem remainderZero [T35Space X] {z : Beta X} (outside : z ∉ Upsilon X) :
    ∃ F : C(Beta X,ℝ), F z = 0 ∧ ∀ x, F (eta x) ≠ 0 := by
  change ¬ ∀ f : C(X,ℝ), ExtendedRealTest f z ≠ ∞ at outside
  push Not at outside
  obtain ⟨f,escapes⟩ := outside
  obtain ⟨g,zeros⟩ := (problem_4_3_5 (∞ : OnePoint ℝ)).mpr
    (problem_8_1_113_c.mp inferInstance)
  refine ⟨g.comp (ExtendedRealTest f),(Set.ext_iff.mp zeros _).mp escapes,fun x root => ?_⟩
  exact coe_ne_infty _ ((testAtOriginal f x).symm.trans ((Set.ext_iff.mp zeros _).mpr root))

theorem problem_8_3_115 [T35Space X] : Pseudocompact X ↔
    ∀ f : C(X,ℝ), f ∈ BoundedContinuousFunctions X → (∀ x, f x ≠ 0) →
      ∀ F : C(Beta X,ℝ), F ∘ eta = f → ∀ z, F z ≠ 0 := by
  constructor
  · intro bounded f _ nowhere F agrees z zero
    obtain ⟨x,hit⟩ := problem_8_5_9 etaEmbedding etaDense (problem_8_5_101.mpr bounded) zero
    exact nowhere x ((congrFun agrees x).symm.trans hit)
  · intro noNewZeros
    apply problem_8_6_1.mp
    apply eq_univ_of_forall
    intro z
    by_contra outside
    obtain ⟨F,root,nowhere⟩ := remainderZero outside
    let f : C(X,ℝ) := ⟨F ∘ eta,F.continuous.comp etaContinuous⟩
    have sub : range f ⊆ range F := range_comp_subset_range eta F
    exact noNewZeros f ⟨(compactBounds F).1.mono sub,(compactBounds F).2.mono sub⟩
      nowhere F rfl z root
abbrev PseudocompactIffNoNewZeros := @problem_8_3_115

theorem problem_8_6_121_a [T35Space X] : Realcompact X ↔
    (range (eta (X := X)))ᶜ = ⋃₀ {A : Set (Beta X) | A ⊆ (range eta)ᶜ ∧ IsContinuousZeroSet A} := by
  constructor
  · intro real
    apply Subset.antisymm _ (sUnion_subset fun _ member => member.1)
    intro z outside
    obtain ⟨F,root,nowhere⟩ := remainderZero (z := z) (by
      rw [show Upsilon X = range eta from real]; exact outside)
    refine mem_sUnion.mpr ⟨{y | F y = 0},⟨?_,F,rfl⟩,root⟩
    rintro _ zero ⟨x,rfl⟩; exact nowhere x zero
  · intro coverage
    refine Subset.antisymm (fun z finite => ?_) p180_l43
    by_contra outside
    obtain ⟨_,⟨apart,F,rfl⟩,zero⟩ := mem_sUnion.mp (coverage ▸
      (show z ∈ (range eta)ᶜ from outside))
    let restriction : C(↥(Upsilon X),ℝ) := ⟨fun p => F p, F.continuous.comp continuous_subtype_val⟩
    obtain ⟨x,hit⟩ := problem_8_5_9 upsilonEmbedding upsilonDense upsilonExtends
      (F := restriction) (y := ⟨z,finite⟩) zero
    exact apart hit (mem_range_self x)
abbrev RealcompactIffZeroSetsCoverBetaRemainder := @problem_8_6_121_a

-- Only nonempty zero-sets are excluded because of Errata Wilansky-047.
theorem problem_8_6_121_b [T35Space X] : Pseudocompact X ↔
    ∀ A : Set (Beta X), A ⊆ (range eta)ᶜ → IsContinuousZeroSet A → A = ∅ := by
  constructor
  · rintro bounded _ apart ⟨F,rfl⟩
    apply eq_empty_iff_forall_notMem.mpr
    intro z root
    obtain ⟨x,hit⟩ := problem_8_5_9 etaEmbedding etaDense (problem_8_5_101.mpr bounded)
      (F := F) (y := z) root
    exact apart hit (mem_range_self x)
  · intro absence
    apply problem_8_3_115.mpr
    intro f _ nowhere F agrees z zero
    have empty := absence {y | F y = 0} (by
      rintro _ root ⟨x,rfl⟩; exact nowhere x ((congrFun agrees x).symm.trans root)) ⟨F,rfl⟩
    exact (eq_empty_iff_forall_notMem.mp empty z) zero
abbrev PseudocompactIffNoNonemptyRemainderZeroSet := @problem_8_6_121_b

theorem problem_8_6_121_empty :
    Pseudocompact Unit ∧ (∅ : Set (Beta Unit)) ⊆ (range eta)ᶜ ∧
      IsContinuousZeroSet (∅ : Set (Beta Unit)) :=
  ⟨fun f => compactBounds f,empty_subset _,ContinuousMap.const _ 1,by ext; simp⟩
abbrev EmptyAmbientZeroSetAlwaysLiesInRemainder := problem_8_6_121_empty

def problem_8_6_112_def (A : Set X) :=
  ∀ f : C(X,ℝ), BddAbove (f '' A) ∧ BddBelow (f '' A)
abbrev Pseudobounded := @problem_8_6_112_def

theorem problem_8_6_112_a (bounded : Pseudocompact X) (A : Set X) : Pseudobounded A :=
  fun f => ⟨(bounded f).1.mono (image_subset_range _ _),(bounded f).2.mono (image_subset_range _ _)⟩
abbrev PseudocompactSubsetsPseudobounded := @problem_8_6_112_a

theorem problem_8_6_112_b [NormalSpace X] {A : Set X} (closed : IsClosed A)
    (bounded : Pseudobounded A) : Pseudocompact A := by
  intro f
  obtain ⟨F,agrees⟩ := theorem_8_5_3 closed f
  change BddAbove (range f) ∧ BddBelow (range f)
  rw [← agrees,range_comp,Subtype.range_coe]; exact bounded F
abbrev NormalClosedPseudoboundedPseudocompact := @problem_8_6_112_b

theorem compactFromClosedPseudo [T1Space X]
    (hereditary : ∀ A : Set X, IsClosed A → Pseudocompact A) : CountablyCompactSpace X := by
  by_contra failure
  obtain ⟨A,small,infinite,closed,discrete⟩ := problem_7_1_116_hint failure
  haveI := small.to_subtype
  haveI := infinite.to_subtype
  haveI : CompactSpace A := problem_8_6_1_pseudo theorem_8_6_3 (hereditary A closed)
  exact problem_5_4_13 (X := A) inferInstance

-- `[T1Space X]` added because of Errata Wilansky-043.
theorem problem_8_5_103_corrected [NormalSpace X] [T1Space X] :
    Pseudocompact X ↔ CountablyCompactSpace X :=
  ⟨fun bounded => compactFromClosedPseudo fun A closed =>
    problem_8_6_112_b closed (problem_8_6_112_a bounded A),fun _ => problem_7_1_114⟩
abbrev HausdorffNormalPseudocompactIffCountablyCompact := @problem_8_5_103_corrected

theorem problem_8_6_113 [T35Space X] (bounded : Pseudocompact X) :
    (∀ A : Set X, IsClosed A → Pseudobounded A → Pseudocompact A) ↔ CountablyCompactSpace X := by
  refine ⟨fun property => compactFromClosedPseudo fun A closed =>
    property A closed (problem_8_6_112_a bounded A),fun countable A closed _ => ?_⟩
  haveI := isCountablyCompact_iff_countablyCompactSpace.mp closed.isCountablyCompact
  exact problem_7_1_114
abbrev PseudocompactClosedSubsetCriterion := @problem_8_6_113

theorem problem_8_6_114 [T35Space X] (A : Set X) :
    Pseudobounded A ↔ closure (eta '' A) ⊆ Upsilon X := by
  constructor
  · intro bounded z adherent f
    obtain ⟨⟨b,upper⟩,⟨a,lower⟩⟩ := bounded f
    have inside : eta '' A ⊆ ExtendedRealTest f ⁻¹' (((↑) : ℝ → OnePoint ℝ) '' Icc a b) := by
      rintro _ ⟨x,member,rfl⟩
      exact ⟨f x,⟨lower (mem_image_of_mem _ member),upper (mem_image_of_mem _ member)⟩,
        (testAtOriginal _ _).symm⟩
    obtain ⟨r,_,hit⟩ := closure_minimal inside
      ((isCompact_Icc.image continuous_coe).isClosed.preimage (ExtendedRealTest f).continuous) adherent
    exact fun infinity => coe_ne_infty r (hit.trans infinity)
  · intro inside f
    let D := closure (eta '' A)
    haveI : CompactSpace D := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
    obtain ⟨F,agrees⟩ := upsilonExtends f
    let restriction : C(D,ℝ) := ⟨F ∘ Set.inclusion inside,F.continuous.comp
      (continuous_subtype_val.subtype_mk _)⟩
    have sub : f '' A ⊆ range restriction := by
      rintro _ ⟨x,member,rfl⟩
      exact ⟨⟨eta x,subset_closure (mem_image_of_mem _ member)⟩,congrFun agrees x⟩
    exact ⟨(compactBounds restriction).1.mono sub,(compactBounds restriction).2.mono sub⟩
abbrev PseudoboundedIffClosureInsideRealcompactification := @problem_8_6_114

def problem_8_6_115_def (X : Type*) [TopologicalSpace X] :=
  T35Space X ∧ ∀ A : Set X, IsClosed A → Pseudobounded A → IsCompact A
abbrev NSSpace := problem_8_6_115_def

theorem problem_8_6_115_a [T35Space X] (real : Realcompact X) : NSSpace X := by
  refine ⟨inferInstance,fun A closed bounded => etaEmbedding.isCompact_iff.mpr ?_⟩
  apply IsClosed.isCompact
  apply isClosed_of_closure_subset
  intro z adherent
  have inside := (problem_8_6_114 A).mp bounded adherent
  rw [show Upsilon X = range eta from real] at inside
  obtain ⟨x,rfl⟩ := inside
  exact mem_image_of_mem _ (closed.closure_subset (show x ∈ closure A by
    rw [etaEmbedding.closure_eq_preimage_closure_image]; exact adherent))
abbrev RealcompactSpacesAreNS := @problem_8_6_115_a

theorem problem_8_6_115_b (ns : NSSpace X) (bounded : Pseudocompact X) : CompactSpace X :=
  isCompact_univ_iff.mp (ns.2 univ isClosed_univ (problem_8_6_112_a bounded _))
abbrev PseudocompactNSCompact := @problem_8_6_115_b

theorem problem_8_6_116 (M : Type*) [MetricSpace M] : NSSpace M := by
  refine ⟨inferInstance,fun A closed bounded => isCompact_iff_compactSpace.mpr ?_⟩
  haveI := problem_8_5_103_corrected.mp (problem_8_6_112_b closed bounded)
  exact compactSpace_iff_seqCompactSpace.mpr inferInstance
abbrev MetricSpacesAreNS := problem_8_6_116

end Wilansky.TopologyForAnalysis.Chapter08
