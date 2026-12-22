import OSearcoid.MetricSpaces.Chapter03.Components
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Connected.TotallyDisconnected

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter11

open Set Metric Chapter02 Chapter03

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

def p207_l17 (X : Type*) [MetricSpace X] :=
  ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ U ∪ V = univ ∧ U.Nonempty ∧ V.Nonempty ∧ Disjoint U V
abbrev AdmitsAnOpenSeparation (X : Type*) [MetricSpace X] := p207_l17 X

theorem theorem_11_1_1_i (X : Type*) [MetricSpace X] :
    PreconnectedSpace X ↔ ∀ S : Set X, S.Nonempty → S ≠ univ → (frontier S).Nonempty := by
  rw [← p056_l26]
  constructor
  · intro criterion S inhabited proper
    exact nonempty_iff_ne_empty.mpr fun empty =>
      (criterion S empty).elim inhabited.ne_empty proper
  intro boundary S empty
  by_cases vacant : S = ∅
  · exact .inl vacant
  exact .inr (Classical.byContradiction fun proper =>
    (boundary S (nonempty_iff_ne_empty.mpr vacant) proper).ne_empty empty)
abbrev ConnectedExactlyWhenEveryNontrivialSubsetHasBoundary := theorem_11_1_1_i

theorem theorem_11_1_1_ii (X : Type*) [MetricSpace X] :
    PreconnectedSpace X ↔ ∀ S : Set X, IsClopen S → S = ∅ ∨ S = univ :=
  preconnectedSpace_iff_clopen
abbrev OnlyTrivialClopenSetsCharacterizeConnectedness := theorem_11_1_1_ii

private theorem noPartition (property : Set X → Prop) :
    (∀ U V : Set X, property U → property V → (univ : Set X) ⊆ U ∪ V →
      (univ ∩ U).Nonempty → (univ ∩ V).Nonempty → (univ ∩ (U ∩ V)).Nonempty) ↔
    ¬∃ U V : Set X, property U ∧ property V ∧ U ∪ V = univ ∧
      U.Nonempty ∧ V.Nonempty ∧ Disjoint U V := by
  simp only [univ_inter, univ_subset_iff, not_exists, not_and,
    ← not_disjoint_iff_nonempty_inter]

theorem theorem_11_1_1_iii (X : Type*) [MetricSpace X] :
    PreconnectedSpace X ↔ ¬ AdmitsAnOpenSeparation X :=
  preconnectedSpace_iff_univ.trans (noPartition IsOpen)
abbrev ConnectedExactlyWhenOpenSeparationIsImpossible := theorem_11_1_1_iii

theorem theorem_11_1_1_iv (X : Type*) [MetricSpace X] :
    PreconnectedSpace X ↔ ¬∃ U V : Set X, IsClosed U ∧ IsClosed V ∧ U ∪ V = univ ∧
      U.Nonempty ∧ V.Nonempty ∧ Disjoint U V :=
  preconnectedSpace_iff_univ.trans (isPreconnected_closed_iff.trans (noPartition IsClosed))
abbrev ConnectedExactlyWhenClosedSeparationIsImpossible := theorem_11_1_1_iv

theorem theorem_11_1_1_v (X : Type*) [MetricSpace X] :
    PreconnectedSpace X ↔ IsEmpty X ∨
      ∀ f : X → Bool, Continuous f → f = (fun _ => false) ∨ f = (fun _ => true) := by
  constructor
  · intro connected
    rcases isEmpty_or_nonempty X with empty | inhabited
    · exact .inl empty
    let base := inhabited.some
    right
    intro f continuous
    have fixed : f = fun _ => f base := funext fun _ => connected.constant continuous
    cases value : f base
    · exact .inl (by simpa only [value] using fixed)
    · exact .inr (by simpa only [value] using fixed)
  intro test
  apply preconnectedSpace_of_forall_constant
  intro f continuous x y
  rcases test with empty | constant
  · exact (empty.false x).elim
  rcases constant f continuous with rfl | rfl <;> rfl
abbrev ContinuousBinaryTestsRecognizeConnectedness := theorem_11_1_1_v

def definition_11_1_2 (X : Type*) [MetricSpace X] := ¬ AdmitsAnOpenSeparation X
abbrev ConnectedMetricSpace (X : Type*) [MetricSpace X] := definition_11_1_2 X

theorem p208_l23 {A : Set X} (empty : frontier A = ∅) : Continuous A.boolIndicator :=
  (continuous_boolIndicator_iff_isClopen A).mpr (isClopen_iff_frontier_eq_empty.mpr empty)
abbrev ASetWithoutBoundaryHasAContinuousBinaryIndicator := @p208_l23

theorem example_11_1_3 : ConnectedMetricSpace ℝ :=
  (theorem_11_1_1_iii ℝ).mp inferInstance
abbrev TheUsualRealLineIsConnected := example_11_1_3

theorem p208_l36 {U : Set ℝ} {a : ℝ} (outside : a ∉ U) (right : (Ioi a ∩ U).Nonempty) :
    let b := sInf (Ioi a ∩ U)
    (b = a ∨ Ico a b ⊆ Uᶜ) ∧ b ∈ frontier U := by
  intro b
  have bounded : a ∈ lowerBounds (Ioi a ∩ U) := fun _ member => member.1.le
  have lower : a ≤ b := le_csInf right bounded
  have clear : Ico a b ⊆ Uᶜ := by
    intro x hx hit
    exact hx.2.not_ge (csInf_le ⟨a, bounded⟩
      (show x ∈ Ioi a ∩ U from ⟨lt_of_le_of_ne hx.1 (fun equal => outside (equal.symm ▸ hit)), hit⟩))
  refine ⟨.inr clear, ?_⟩
  rw [frontier_eq_closure_inter_closure]
  refine ⟨closure_mono inter_subset_right (csInf_mem_closure right ⟨a, bounded⟩), ?_⟩
  rcases lower.eq_or_lt with equal | less
  · rw [← equal]; exact subset_closure outside
  apply closure_mono clear
  rw [closure_Ico less.ne]; exact ⟨lower, le_rfl⟩
abbrev FirstRightHandContactWithARealSetIsOnItsBoundary := @p208_l36

theorem definition_11_2_1 (S : Set X) : IsPreconnected S ↔ ConnectedMetricSpace S :=
  isPreconnected_iff_preconnectedSpace.trans (theorem_11_1_1_iii S)
abbrev ConnectedSubsetUsesTheInheritedMetric := @definition_11_2_1

theorem theorem_11_2_2 {S Z : Set X} (inside : S ⊆ Z) :
    IsPreconnected S ↔ IsPreconnected (Subtype.val ⁻¹' S : Set Z) := by
  have image : Subtype.val '' (Subtype.val ⁻¹' S : Set Z) = S := by
    exact Subset.antisymm (image_preimage_subset _ _) (fun x hx => ⟨⟨x, inside hx⟩, hx, rfl⟩)
  simpa only [image] using (Topology.IsInducing.subtypeVal.isPreconnected_image
    (s := (Subtype.val ⁻¹' S : Set Z)))
abbrev ConnectednessDoesNotDependOnTheAmbientSubspace := @theorem_11_2_2

theorem theorem_11_2_3 {S A : Set X} (connected : IsPreconnected S)
    (contains : S ⊆ A) (inside : A ⊆ closure S) : IsPreconnected A :=
  connected.subset_closure contains inside
abbrev AdjoiningAnyLimitPointsPreservesConnectedness := @theorem_11_2_3

theorem p209_l11 {S : Set X} (connected : IsPreconnected S) : IsPreconnected (closure S) :=
  connected.closure
abbrev ClosurePreservesConnectedness := @p209_l11

theorem p210_l04 (X : Type*) [MetricSpace X] :
    (∀ x : X, IsPreconnected ({x} : Set X)) ∧ IsPreconnected (∅ : Set X) :=
  ⟨fun _ => isPreconnected_singleton, isPreconnected_empty⟩
abbrev SingletonAndEmptySetAreConnected := @p210_l04

theorem p210_l07 : @PreconnectedSpace ℕ ⊤ := by
  letI : TopologicalSpace ℕ := ⊤
  exact preconnectedSpace_iff_clopen.mpr fun U clopen =>
    (TopologicalSpace.isOpen_top_iff U).mp clopen.2
abbrev IndiscreteNaturalsAreAnInfiniteCountableConnectedSpace := p210_l07

theorem p210_l11 [Countable X] {a b : X} (distinct : a ≠ b) :
    ∃ r ∈ Ioo 0 (dist a b), (∀ x, dist x a ≠ r) ∧ ball a r = closedBall a r ∧
      IsClopen (ball a r) ∧ a ∈ ball a r ∧ b ∉ ball a r := by
  have gap : ¬ Ioo 0 (dist a b) ⊆ range (fun x => dist x a) := fun cover =>
    (dist_pos.mpr distinct).not_ge
      (Cardinal.Real.Ioo_countable_iff.mp ((countable_range _).mono cover))
  obtain ⟨r, between, missed⟩ := not_subset.mp gap
  have avoids (x : X) : dist x a ≠ r := fun hit => missed ⟨x, hit⟩
  have balls : ball a r = closedBall a r :=
    Set.ext fun x => lt_iff_le_and_ne.trans (and_iff_left (avoids x))
  exact ⟨r, between, avoids, balls, ⟨by rw [balls]; exact isClosed_closedBall, isOpen_ball⟩,
    mem_ball_self between.1, by rw [mem_ball, dist_comm]; exact not_lt.mpr between.2.le⟩
abbrev MissingRadiusGivesAClopenSeparatingBall := @p210_l11

theorem question_11_2_4 {S : Set X} (small : S.Countable) :
    IsPreconnected S ↔ S.Subsingleton := by
  refine ⟨fun connected x hx y hy => ?_, Set.Subsingleton.isPreconnected⟩
  letI := small.to_subtype
  by_contra different
  obtain ⟨r, _, _, _, clopen, center, outside⟩ :=
    p210_l11 (a := (⟨x, hx⟩ : S)) (b := ⟨y, hy⟩) (fun equal => different (congrArg Subtype.val equal))
  rcases preconnectedSpace_iff_clopen.mp (Subtype.preconnectedSpace connected) _ clopen with
    empty | full
  · rw [empty] at center; exact center
  · rw [full] at outside; exact outside trivial
abbrev CountableConnectedMetricSubsetsHaveAtMostOnePoint := @question_11_2_4

theorem p210_l05 {S : Set X} (finite : S.Finite) : IsPreconnected S ↔ S.Subsingleton :=
  question_11_2_4 finite.countable
abbrev FiniteConnectedMetricSubsetsHaveAtMostOnePoint := @p210_l05

theorem theorem_11_3_1 [PreconnectedSpace X] {f : X → Y} (continuous : Continuous f) :
    IsPreconnected (range f) := isPreconnected_range continuous
abbrev ContinuousImagesOfConnectedSpacesAreConnected := @theorem_11_3_1

theorem corollary_11_3_2 {S : Set ℝ} (inhabited : S.Nonempty) :
    IsPreconnected S ↔ S.Nonempty ∧ S.OrdConnected :=
  isPreconnected_iff_ordConnected.trans (and_iff_right inhabited).symm
abbrev NonemptyConnectedRealSetsAreExactlyIntervals := @corollary_11_3_2

theorem corollary_11_3_3 [PreconnectedSpace X] {f : X → ℝ} (continuous : Continuous f)
    {value : ℝ} (between : (value : EReal) ∈ Ioo (lowerEnd (range f)) (upperEnd (range f))) :
    ∃ x, f x = value := by
  obtain ⟨low, below⟩ := iInf_lt_iff.mp between.1
  obtain ⟨memberLow, below⟩ := iInf_lt_iff.mp below
  obtain ⟨high, above⟩ := lt_iSup_iff.mp between.2
  obtain ⟨memberHigh, above⟩ := lt_iSup_iff.mp above
  exact (theorem_11_3_1 continuous).ordConnected.out memberLow memberHigh
    ⟨(EReal.coe_lt_coe_iff.mp below).le, (EReal.coe_lt_coe_iff.mp above).le⟩
abbrev ContinuousFunctionsTakeAllValuesStrictlyBetweenExtendedBounds := @corollary_11_3_3

theorem p210_l25 {f : unitInterval → ℝ} (continuous : Continuous f) :
    range f = Icc (sInf (range f)) (sSup (range f)) := by
  have compact := isCompact_range continuous
  have inhabited := range_nonempty f
  exact Subset.antisymm (fun _ member =>
    ⟨csInf_le compact.bddBelow member, le_csSup compact.bddAbove member⟩)
    ((isPreconnected_range continuous).ordConnected.out
      (compact.isClosed.csInf_mem inhabited compact.bddBelow)
      (compact.isClosed.csSup_mem inhabited compact.bddAbove))
abbrev RealPathRangeIsTheWholeClosedIntervalOfExtrema := @p210_l25

theorem exercise_11_2 (X : Type*) [MetricSpace X] :
    ¬ PreconnectedSpace X ↔ ∃ S : Set X, S.Nonempty ∧ S ≠ univ ∧
      closure S ∩ closure Sᶜ = ∅ := by
  rw [theorem_11_1_1_i]
  constructor
  · intro failure
    push Not at failure
    obtain ⟨S, nonempty, proper, empty⟩ := failure
    refine ⟨S, nonempty, proper, ?_⟩
    rw [← frontier_eq_closure_inter_closure]
    simpa using empty
  rintro ⟨S, nonempty, proper, empty⟩ boundary
  exact (boundary S nonempty proper).ne_empty ((frontier_eq_closure_inter_closure).trans empty)
abbrev DisconnectionIsSeparationByDisjointComplementaryClosures := exercise_11_2

end OSearcoid.MetricSpaces.Chapter11
