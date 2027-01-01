import Wilansky.TopologyForAnalysis.Chapter09.Nested
import Wilansky.TopologyForAnalysis.Chapter09.Absolute
import Wilansky.TopologyForAnalysis.Chapter05.SeparatedSets
import Mathlib.Topology.Baire.BaireMeasurable

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Topology TopologicalSpace Filter Chapter08
variable {X : Type*} [TopologicalSpace X] {S T : Set X}

abbrev p199_l30 (S : Set X) := IsNowhereDense S
abbrev NowhereDenseInAmbient := @p199_l30

abbrev p199_l39 (S : Set X) := IsMeagre S
abbrev FirstCategory := @p199_l39

def p199_l46 (S : Set X) := ¬ IsMeagre S
abbrev SecondCategory := @p199_l46

def p199_l49 (X : Type*) [TopologicalSpace X] := IsEmpty X ∨ SecondCategory (univ : Set X)
abbrev SecondInItself := p199_l49

theorem p199_l51 : SecondInItself Empty ∧ IsNowhereDense (∅ : Set X) :=
  ⟨Or.inl inferInstance, isNowhereDense_empty⟩
abbrev EmptySpaceConvention := @p199_l51

theorem theorem_9_3_3 : BaireSpace X ↔ ∀ U : Set X, IsOpen U → U.Nonempty → SecondCategory U := by
  constructor
  · intro baire U opened inhabited
    exact not_isMeagre_of_isOpen opened inhabited
  · intro large
    constructor
    intro G opened dense
    apply dense_iff_inter_open.mpr
    intro U openU inhabited
    by_contra missed
    apply large U openU inhabited
    have small : IsMeagre (⋃ n, (G n)ᶜ) := isMeagre_iUnion fun n => by
      have nowhere := isClosed_isNowhereDense_iff_compl.mpr
        (show IsOpen ((G n)ᶜ)ᶜ ∧ Dense ((G n)ᶜ)ᶜ by
          simpa only [compl_compl] using And.intro (opened n) (dense n))
      exact nowhere.2.isMeagre
    apply small.mono
    intro x member
    by_contra outside
    exact missed ⟨x, member, mem_iInter.mpr fun n =>
      Classical.byContradiction fun absent => outside (mem_iUnion.mpr ⟨n, absent⟩)⟩
abbrev BaireExactlyLargeOpenSets := @theorem_9_3_3

theorem theorem_9_3_4 [BaireSpace X] : SecondInItself X := by
  cases isEmpty_or_nonempty X with
  | inl empty => exact Or.inl empty
  | inr inhabited => exact Or.inr (not_isMeagre_of_isOpen isOpen_univ univ_nonempty)
abbrev BaireSecondCategoryIncludingEmpty := @theorem_9_3_4

theorem theorem_9_3_5 {M : Type*} [PseudoMetricSpace M] [CompleteSpace M] :
    SecondInItself M := theorem_9_3_4
abbrev CompleteSecondCategoryIncludingEmpty := @theorem_9_3_5

theorem p199_l15 : BaireSpace (↥(Ioo (0:ℝ) 1)) := isOpen_Ioo.baireSpace
abbrev OpenIntervalBaire := p199_l15

theorem countableSmall [T1Space X] (small : S.Countable)
    (noIsolated : ∀ x ∈ S, ¬ IsOpen ({x} : Set X)) : IsMeagre S := by
  rw [← biUnion_of_singleton S]
  exact isMeagre_biUnion small fun x member => (isClosed_isNowhereDense_iff_compl.mpr
    ⟨isClosed_singleton.isOpen_compl, dense_compl_singleton_iff_not_open.mpr
      (noIsolated x member)⟩).2.isMeagre

theorem p199_l41 : IsMeagre (range ((↑) : ℚ → ℝ)) :=
  countableSmall (countable_range _) fun x _ =>
    dense_compl_singleton_iff_not_open.mp (dense_compl_singleton x)
abbrev RationalsMeagreInLine := p199_l41

theorem rationalSmall : IsMeagre (univ : Set ℚ) :=
  countableSmall countable_univ fun x _ =>
    dense_compl_singleton_iff_not_open.mp (dense_compl_singleton x)

theorem example_9_3_1_rationals : ¬ BaireSpace ℚ :=
  fun baire => not_isMeagre_of_isOpen isOpen_univ univ_nonempty rationalSmall
abbrev RationalLineNotBaire := example_9_3_1_rationals

theorem example_9_3_1_irrationals : BaireSpace (↥((range ((↑) : ℚ → ℝ))ᶜ : Set ℝ)) :=
  problem_9_1_205_complement.baireSpace_of_dense dense_irrational
abbrev IrrationalLineBaire := example_9_3_1_irrationals

theorem problem_9_3_6_first (small : IsMeagre (univ : Set S)) : IsMeagre S := by
  simpa only [image_univ, Subtype.range_coe] using
    IsInducing.subtypeVal.isMeagre_image small
abbrev IntrinsicMeagrenessAscends := @problem_9_3_6_first

theorem problem_9_3_6_second :
    SecondInItself (↥({0} : Set ℝ)) ∧ IsMeagre ({0} : Set ℝ) :=
  ⟨theorem_9_3_4, countableSmall (countable_singleton _) fun x _ =>
    dense_compl_singleton_iff_not_open.mp (dense_compl_singleton x)⟩
abbrev IntrinsicSecondCategoryDoesNotAscend := problem_9_3_6_second

theorem problem_9_3_7 (opened : IsOpen S) (A : Set S) :
    IsMeagre A ↔ IsMeagre (Subtype.val '' A : Set X) := by
  refine ⟨fun small => IsInducing.subtypeVal.isMeagre_image small, fun small => ?_⟩
  simpa only [preimage_image_eq _ Subtype.val_injective] using
    small.preimage_of_isOpenMap continuous_subtype_val opened.isOpenMap_subtype_val
abbrev OpenSubspaceMeagreness := @problem_9_3_7

theorem problem_9_3_8 (dense : Dense S) (A : Set S) :
    IsMeagre A ↔ IsMeagre (Subtype.val '' A : Set X) := by
  refine ⟨fun small => IsInducing.subtypeVal.isMeagre_image small, fun small => ?_⟩
  obtain ⟨family, nowhere, countable, cover⟩ := isMeagre_iff_countable_union_isNowhereDense.mp small
  have traces (U : Set X) (member : U ∈ family) :
      IsMeagre ((Subtype.val : S → X) ⁻¹' U) := by
    have clean := isClosed_isNowhereDense_iff_compl.mp
      ⟨isClosed_closure, (nowhere U member).closure⟩
    have large : Dense ((Subtype.val : S → X) ⁻¹' (closure U)ᶜ) := by
      rw [← dense.isDenseInducing_val.dense_image, image_preimage_eq_inter_range,
        Subtype.range_coe]
      exact clean.2.inter_of_isOpen_left dense clean.1
    exact (isClosed_isNowhereDense_iff_compl.mpr
      ⟨(isClosed_closure.preimage continuous_subtype_val).isOpen_compl, large⟩).2.isMeagre.mono
        (preimage_mono subset_closure)
  apply (isMeagre_biUnion countable traces).mono
  intro point member
  obtain ⟨U, belongs, contains⟩ := cover (mem_image_of_mem _ member)
  exact mem_iUnion₂.mpr ⟨U, belongs, contains⟩
abbrev DenseSubspaceMeagreness := @problem_9_3_8

theorem problem_9_3_9 :
    let point := ({0} : Set ℝ)
    ¬ IsOpen point ∧ ¬ IsMeagre (univ : Set point) ∧ IsMeagre point :=
  ⟨dense_compl_singleton_iff_not_open.mp (dense_compl_singleton _),
    not_isMeagre_of_isOpen isOpen_univ univ_nonempty, problem_9_3_6_second.2⟩
abbrev PointTraceChangesMeagreness := problem_9_3_9

abbrev problem_9_3_10_def (S : Set X) := S ∈ residual X
abbrev ResidualSet := @problem_9_3_10_def

theorem problem_9_3_10 (dense : Dense S) (delta : IsGδ S) : ResidualSet S :=
  residual_of_dense_Gδ delta dense
abbrev DenseGDeltaResidual := @problem_9_3_10

theorem problem_9_3_11 : ¬ IsGδ (range ((↑) : ℚ → ℝ)) :=
  fun delta => not_isMeagre_of_mem_residual (problem_9_3_10 Rat.denseRange_cast delta) p199_l41
abbrev RationalLineNotGDelta := problem_9_3_11

theorem problem_9_3_13_open [BaireSpace X] (opened : IsOpen S) : BaireSpace S :=
  opened.baireSpace
abbrev OpenSubspaceBaire := @problem_9_3_13_open

theorem problem_9_3_14 [Finite X] : BaireSpace X := baire_of_finite
abbrev FiniteSpacesBaire := @problem_9_3_14

-- `[Nontrivial X]` added because of Errata Wilansky-058.
theorem problem_9_3_104_corrected [Countable X] [PreconnectedSpace X] [T1Space X]
    [Nontrivial X] : IsMeagre (univ : Set X) :=
  countableSmall countable_univ fun x _ =>
    dense_compl_singleton_iff_not_open.mp (Chapter05.problem_5_2_9_a x)
abbrev NontrivialCountableConnectedTOneMeagre := @problem_9_3_104_corrected

theorem problem_9_3_104_counterexample : ConnectedSpace Unit ∧ T1Space Unit ∧
    Countable Unit ∧ ¬ IsMeagre (univ : Set Unit) :=
  ⟨inferInstance, inferInstance, inferInstance, not_isMeagre_of_isOpen isOpen_univ univ_nonempty⟩
abbrev SingletonConnectedNotMeagre := problem_9_3_104_counterexample

end Wilansky.TopologyForAnalysis.Chapter09
