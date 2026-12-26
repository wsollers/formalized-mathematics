import Wilansky.TopologyForAnalysis.Chapter08.Zeros

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology OnePoint Chapter04 Chapter05
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def p180_l33 (f : C(X,ℝ)) : C(Beta X,OnePoint ℝ) :=
  extendCompact ⟨fun x => ↑(f x),continuous_coe.comp f.continuous⟩
abbrev ExtendedRealTest := @p180_l33

@[simp] theorem testAtOriginal (f : C(X,ℝ)) (x : X) :
    ExtendedRealTest f (eta x) = ↑(f x) := extendCompact_eta _ _

def p180_l41 (X : Type*) [TopologicalSpace X] : Set (Beta X) :=
  {z | ∀ f : C(X,ℝ), ExtendedRealTest f z ≠ ∞}
abbrev Upsilon := p180_l41
theorem p180_l43 : range eta ⊆ Upsilon X := by
  rintro _ ⟨x,rfl⟩ f
  rw [testAtOriginal]; exact coe_ne_infty _
abbrev OriginalPointsAreFinite := @p180_l43

def p180_l52 (X : Type*) [TopologicalSpace X] := Upsilon X = range eta
abbrev Realcompact := p180_l52

def upsilonMap (x : X) : Upsilon X := liftTo p180_l43 x
theorem upsilonContinuous : Continuous (upsilonMap (X := X)) := etaContinuous.subtype_mk _
theorem upsilonDense : DenseRange (upsilonMap (X := X)) := liftDense p180_l43 etaDense
theorem upsilonEmbedding [T35Space X] : IsEmbedding (upsilonMap (X := X)) :=
  etaEmbedding.codRestrict _ _

theorem liftThrough {e : X → Y} (embedding : IsEmbedding e) (f : C(Z,Y))
    (inside : ∀ z, f z ∈ range e) : ∃ g : C(Z,X), ∀ z, e (g z) = f z := by
  choose g agrees using inside
  exact ⟨⟨g,embedding.continuous_iff.mpr (by rw [show e ∘ g = f from funext agrees]
                                             exact f.continuous)⟩,agrees⟩

theorem finiteExtension {D : Set (Beta X)} (inside : range eta ⊆ D) (f : C(X,ℝ)) :
    (∃ F : C(D,ℝ), F ∘ liftTo inside = f) ↔ ∀ z ∈ D, ExtendedRealTest f z ≠ ∞ := by
  constructor
  · rintro ⟨F,agrees⟩
    have equality : ExtendedRealTest f ∘ (Subtype.val : D → Beta X) =
        ((↑) : ℝ → OnePoint ℝ) ∘ F := by
      apply (liftDense inside etaDense).equalizer
        ((ExtendedRealTest f).continuous.comp continuous_subtype_val)
        (continuous_coe.comp F.continuous)
      exact funext fun x => (testAtOriginal f x).trans (congrArg _ (congrFun agrees x).symm)
    intro z member escapes
    exact coe_ne_infty (F ⟨z,member⟩) ((congrFun equality ⟨z,member⟩).symm.trans escapes)
  · intro finite
    let restriction : C(D,OnePoint ℝ) := ⟨fun z => ExtendedRealTest f z.val,
      (ExtendedRealTest f).continuous.comp continuous_subtype_val⟩
    obtain ⟨F,agrees⟩ := liftThrough isOpenEmbedding_coe.isEmbedding restriction
      (fun z => ne_infty_iff_exists.mp (finite z z.property))
    exact ⟨F,funext fun x => coe_injective ((agrees _).trans (testAtOriginal f x))⟩

theorem p180_l36 [T35Space X] (z : Beta X) (f : C(X,ℝ)) :
    (∃ F : C(↥(insert z (range eta)),ℝ),
      F ∘ liftTo (subset_insert z (range (eta (X := X)))) = f) ↔ ExtendedRealTest f z ≠ ∞ := by
  rw [finiteExtension]
  refine ⟨fun finite => finite z (mem_insert _ _),fun finite point member => ?_⟩
  rcases member with rfl | old
  · exact finite
  · exact p180_l43 old f
abbrev AdjoinPointExactlyWhenTestIsFinite := @p180_l36

theorem equation_8_6_1 [T35Space X] {D : Set (Beta X)} (inside : range eta ⊆ D) :
    CEmbedded (liftTo inside) ↔ D ⊆ Upsilon X := by
  exact ⟨fun real z member f => (finiteExtension inside f).mp (real f) z member,
    fun sub f => (finiteExtension inside f).mpr fun z member => sub member f⟩
abbrev LargestRealExtensionSubspace := @equation_8_6_1

theorem upsilonExtends [T35Space X] : CEmbedded (upsilonMap (X := X)) :=
  (equation_8_6_1 p180_l43).mpr (Subset.refl _)

theorem p180_l53 [T2Space X] [CompactSpace X] : Realcompact X := by
  refine Subset.antisymm (fun z _ => ?_) p180_l43
  exact (isCompact_range etaContinuous).isClosed.closure_subset (etaDense z)
abbrev CompactHausdorffRealcompact := @p180_l53

theorem p181_l03 [T35Space X] : Realcompact X ↔
    ∀ z : Beta X, z ∉ range eta → ∃ f : C(X,ℝ), ExtendedRealTest f z = ∞ := by
  constructor
  · intro real z outside
    by_contra! none
    exact outside (real ▸ (show z ∈ Upsilon X from none))
  · intro witness
    refine Subset.antisymm (fun z finite => ?_) p180_l43
    by_contra outside
    obtain ⟨f,escapes⟩ := witness z outside
    exact finite f escapes
abbrev DivergenceCharacterizesRealcompactness := @p181_l03

theorem theorem_8_6_1 [T35Space X] : Realcompact (↥(Upsilon X)) := by
  obtain ⟨_,_,change,agrees⟩ := example_8_5_3 (p180_l43 (X := X))
  refine Subset.antisymm (fun z finite => ?_) p180_l43
  have original : change.symm z ∈ Upsilon X := by
    intro f
    obtain ⟨F,extension⟩ := upsilonExtends f
    have equality : ExtendedRealTest f = ExtendedRealTest F ∘ change := by
      apply etaDense.equalizer (ExtendedRealTest f).continuous
        ((ExtendedRealTest F).continuous.comp change.continuous)
      funext x
      have matchPoint : change (eta x) = eta (upsilonMap x) := congrFun agrees (upsilonMap x)
      simp only [Function.comp_apply,matchPoint,testAtOriginal]
      exact congrArg _ (congrFun extension x).symm
    rw [equality,Function.comp_apply,change.apply_symm_apply]; exact finite F
  exact ⟨⟨change.symm z,original⟩,(congrFun agrees ⟨_,original⟩).symm.trans (change.apply_symm_apply z)⟩
abbrev RealcompactificationIsRealcompact := @theorem_8_6_1

theorem theorem_8_6_2 [T35Space X] (f : C(X,ℝ)) {z : Beta X} (finite : z ∈ Upsilon X)
    (zero : ExtendedRealTest f z = ↑(0 : ℝ)) : ∃ x, f x = 0 := by
  obtain ⟨F,agrees⟩ := upsilonExtends f
  have equality : ExtendedRealTest f ∘ (Subtype.val : Upsilon X → Beta X) =
      ((↑) : ℝ → OnePoint ℝ) ∘ F := upsilonDense.equalizer
    ((ExtendedRealTest f).continuous.comp continuous_subtype_val)
    (continuous_coe.comp F.continuous)
    (funext fun x => (testAtOriginal f x).trans (congrArg _ (congrFun agrees x).symm))
  have root : F ⟨z,finite⟩ = 0 := coe_injective ((congrFun equality ⟨z,finite⟩).symm.trans zero)
  obtain ⟨x,hit⟩ := problem_8_5_9 upsilonEmbedding upsilonDense upsilonExtends root
  exact ⟨x,(congrFun agrees x).symm.trans hit⟩
abbrev FiniteLocusReflectsZeros := @theorem_8_6_2

theorem problem_8_6_3 [T35Space Y] {e : X → Y} (embedding : IsEmbedding e)
    (dense : DenseRange e) (real : CEmbedded e) {z : Y} (outside : z ∉ range e) :
    ¬ IsGδ ({z} : Set Y) := by
  intro delta
  obtain ⟨F,fiber⟩ := (problem_4_3_5 z).mpr delta
  have zero : F z = 0 := show z ∈ {x | F x = 0} by rw [← fiber]; exact mem_singleton _
  obtain ⟨x,hit⟩ := problem_8_5_9 embedding dense real zero
  exact outside ⟨x,show e x ∈ ({z} : Set Y) by rw [fiber]; exact hit⟩
abbrev ExteriorPointNotGDeltaForDenseRealExtension := @problem_8_6_3

theorem corollary_8_6_1 [T35Space X] {z : Upsilon X} (outside : z ∉ range upsilonMap) :
    ¬ IsGδ ({z} : Set (Upsilon X)) :=
  problem_8_6_3 upsilonEmbedding upsilonDense upsilonExtends outside
abbrev NewRealcompactificationPointsNotGDelta := @corollary_8_6_1

theorem problem_8_6_1 [T35Space X] : Upsilon X = univ ↔ Pseudocompact X := by
  rw [← problem_8_5_101]
  constructor
  · intro full f
    obtain ⟨F,agrees⟩ := upsilonExtends f
    have belongs (z : Beta X) : z ∈ Upsilon X := by rw [full]; exact mem_univ _
    exact ⟨⟨fun z => F ⟨z,belongs z⟩,F.continuous.comp (continuous_id.subtype_mk belongs)⟩,agrees⟩
  · intro real
    apply eq_univ_of_forall
    intro z f
    obtain ⟨F,agrees⟩ := real f
    have equality : ExtendedRealTest f = ((↑) : ℝ → OnePoint ℝ) ∘ F :=
      etaDense.equalizer (ExtendedRealTest f).continuous (continuous_coe.comp F.continuous)
        (funext fun x => (testAtOriginal f x).trans (congrArg _ (congrFun agrees x).symm))
    rw [equality]; exact coe_ne_infty _
abbrev EntireBetaFiniteIffPseudocompact := @problem_8_6_1

theorem problem_8_6_1_pseudo [T35Space X] (real : Realcompact X) (bounded : Pseudocompact X) :
    CompactSpace X := compactOfEtaOnto (fun z => show z ∈ range eta by
      rw [← show Upsilon X = range eta from real,problem_8_6_1.mpr bounded]; trivial)
abbrev PseudocompactRealcompactIsCompact := @problem_8_6_1_pseudo

theorem problem_8_6_1_countable [T35Space X] [CountablyCompactSpace X] (real : Realcompact X) :
    CompactSpace X := problem_8_6_1_pseudo real Chapter07.problem_7_1_114
abbrev CountablyCompactRealcompactIsCompact := @problem_8_6_1_countable

end Wilansky.TopologyForAnalysis.Chapter08
