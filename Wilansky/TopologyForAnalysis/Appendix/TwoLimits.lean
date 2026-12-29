import Wilansky.TopologyForAnalysis.Appendix.SequencesAndClosure
import Mathlib.Topology.Metrizable.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Filter Set Topology TopologicalSpace Chapter02 Chapter03 Chapter04 Chapter05 Chapter08

theorem p386_l10 {B : Type*} [TopologicalSpace B] [IndiscreteTopology B]
    {a b : B} (different : a ≠ b) :
    let terms := range (fun n => (reciprocal n, a))
    IsCompact (insert (0, a) terms) ∧ IsCompact (insert (0, b) terms) ∧
      ¬ IsCompact (insert (0, a) terms ∩ insert (0, b) terms) := by
  intro terms
  have limit (y : B) : Tendsto (fun n => (reciprocal n, a)) atTop (𝓝 (0, y)) := by
    apply reciprocalLimit.prodMk_nhds
    rw [IndiscreteTopology.nhds_eq]
    exact tendsto_top
  refine ⟨(limit a).isCompact_insert_range, (limit b).isCompact_insert_range, ?_⟩
  intro compact
  have closed := (compact.image continuous_fst).isClosed
  have adherent := closed.mem_of_tendsto reciprocalLimit (Eventually.of_forall fun n =>
    ⟨(reciprocal n, a), ⟨.inr (mem_range_self n), .inr (mem_range_self n)⟩, rfl⟩)
  obtain ⟨⟨x,y⟩, ⟨first,second⟩, zero⟩ := adherent
  have outside : (x,y) ∉ terms := by
    rintro ⟨n,equal⟩
    exact (reciprocalPositive n).ne' ((congrArg Prod.fst equal).trans zero)
  have firstTip : (x,y) = (0,a) := Or.resolve_right first outside
  have secondTip : (x,y) = (0,b) := Or.resolve_right second outside
  exact different (congrArg Prod.snd (firstTip.symm.trans secondTip))
abbrev IndiscreteFiberGivesTwoCompactConvergentSequences := @p386_l10

theorem p354_l108 :
    ∃ (X : Type) (_ : TopologicalSpace X), RegularSpace X ∧ NormalSpace X ∧
      ∃ S T : Set X, IsCompact S ∧ IsCompact T ∧ ¬ IsCompact (S ∩ T) := by
  let B := ULift.{0} ℝ
  letI : TopologicalSpace B := ⊤
  letI : IndiscreteTopology B := ⟨rfl⟩
  let a : B := ⟨0⟩
  let b : B := ⟨1⟩
  have different : a ≠ b := fun equal => zero_ne_one (congrArg ULift.down equal)
  letI := pseudoMetrizableSpacePseudoMetric (ℝ × B)
  exact ⟨ℝ × B, inferInstance, inferInstance, inferInstance, _, _, p386_l10 different⟩
abbrev TwoCompactSetsCanMeetNoncompactlyEvenInRegularNormalSpaces := p354_l108

theorem p360_l60 : TotallyDisconnectedSpace ℚ ∧ SeparableSpace ℚ ∧ ¬ DiscreteTopology ℚ :=
  ⟨inferInstance, inferInstance, fun _ => not_isOpen_singleton (0 : ℚ) (isOpen_discrete _)⟩
abbrev RationalPointsNotDiscreteDespiteTotalDisconnection := p360_l60

theorem p381_l71 :
    Countable (OnePoint RationalCopy) ∧ CompactSpace (OnePoint RationalCopy) ∧
    FrechetUrysohnSpace (OnePoint RationalCopy) ∧ UniqueSequences (OnePoint RationalCopy) ∧
    ¬ T2Space (OnePoint RationalCopy) :=
  ⟨p381_l49.1, inferInstance, problem_8_1_209,
    problem_5_4_106_a problem_8_1_205.1, problem_8_1_205.2.2⟩
abbrev CountableCompactFrechetUniqueLimitsWithoutHausdorff := p381_l71

theorem p381_l74 :
    Countable (OnePoint RationalCopy) ∧ CompactSpace (OnePoint RationalCopy) ∧
    SequentialSpace (OnePoint RationalCopy) ∧ UniqueSequences (OnePoint RationalCopy) ∧
    ¬ T2Space (OnePoint RationalCopy) := by
  obtain ⟨small, compact, frechet, unique, failure⟩ := p381_l71
  exact ⟨small, compact, inferInstance, unique, failure⟩
abbrev CountableCompactSequentialUniqueLimitsWithoutHausdorff := p381_l74

theorem p380_l61 {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    [∀ i, T0Space (X i)] : T0Space (∀ i, X i) := inferInstance
abbrev KolmogorovProducts := @p380_l61

theorem p381_l14 {ι : Type*} (X : ι → Type*) [∀ i, TopologicalSpace (X i)]
    [∀ i, T1Space (X i)] : T1Space (∀ i, X i) := inferInstance
abbrev ClosedPointsInProducts := @p381_l14

theorem p362_l60 :
    Countable (OnePoint RationalCopy) ∧ CompactSpace (OnePoint RationalCopy) ∧
    CompactSetsClosed (OnePoint RationalCopy) ∧ (∀ x : OnePoint RationalCopy, IsGδ {x}) ∧
    ¬ FirstCountableTopology (OnePoint RationalCopy) := by
  haveI := p362_l50.1
  exact ⟨p362_l50.1, inferInstance, problem_8_1_205.1,
    fun x => by simpa using (Set.to_countable ({x}ᶜ : Set (OnePoint RationalCopy))).isGδ_compl,
    p362_l50.2.2.2.2⟩
abbrev CountableCompactKCWithGDeltaPointsNeedNotBeFirstCountable := p362_l60

theorem p377_l21_counterexample : CompactSpace (OnePoint RationalCopy) ∧
    IsGδ (diagonal (OnePoint RationalCopy)) ∧ ¬ SecondCountableTopology (OnePoint RationalCopy) := by
  haveI := p362_l60.1
  refine ⟨inferInstance,?_,fun _ => p362_l60.2.2.2.2 inferInstance⟩
  simpa only [compl_compl] using (Set.to_countable ((diagonal (OnePoint RationalCopy))ᶜ)).isGδ_compl
abbrev CompactGDeltaDiagonalWithoutCountableBasis := p377_l21_counterexample

end Wilansky.TopologyForAnalysis.Appendix
