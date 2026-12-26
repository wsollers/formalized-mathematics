import Wilansky.TopologyForAnalysis.Chapter14.FineCompleteness
import Wilansky.TopologyForAnalysis.Chapter14.Sequences
import Wilansky.TopologyForAnalysis.Chapter10.Orders
import Wilansky.TopologyForAnalysis.Chapter08.CountableUnions
import Mathlib.SetTheory.Ordinal.Topology
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.Order.T5
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Order.WellQuasiOrder

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Set Filter Topology TopologicalSpace Order Ordinal Cardinal OnePoint Chapter07 Chapter08

abbrev p339_l31 := ↥(Iio (ω₁ : Ordinal.{0}))
abbrev CountableOrdinals := p339_l31 -- 339:29-32 | All ordinals strictly below the initial uncountable ordinal. | Ordinal
abbrev p339_l32 := ↥(Iic (ω₁ : Ordinal.{0}))
abbrev ClosedOrdinalInterval := p339_l32 -- 339:32-35 | The order interval including its endpoint. | Ordinal,OrderTopology

local notation "W" => CountableOrdinals
local notation "W₊" => ClosedOrdinalInterval
def endpoint : W₊ := ⟨ω₁,mem_Iic.mpr le_rfl⟩
def includeOrdinal (x : W) : W₊ := ⟨x.val,mem_Iic.mpr (mem_Iio.mp x.property).le⟩
def ordinalZero : W := ⟨0,(Cardinal.isSuccLimit_omega 1).pos⟩
def nextOrdinal (x : W) : W := ⟨succ x.val,(Cardinal.isSuccLimit_omega 1).succ_lt x.property⟩
theorem belowNext (x : W) : x < nextOrdinal x := by
  change x.val < succ x.val
  exact lt_succ _
theorem p339_l34 (x : W) : IsLeast (Ioi (includeOrdinal x)) (includeOrdinal (nextOrdinal x)) := by
  constructor
  · change x.val < succ x.val
    exact lt_succ _
  intro y greater
  change x.val < y.val at greater
  change succ x.val ≤ y.val
  exact succ_le_of_lt greater
abbrev OrdinalNextIsFirstLarger := p339_l34 -- 339:34-35 | The ordinal successor is the first point above a countable ordinal.
theorem includeOrdinalEmbedding : IsEmbedding includeOrdinal :=
  (IsEmbedding.subtypeVal (p := fun a => a ∈ Iio (ω₁ : Ordinal.{0}))).codRestrict (Iic ω₁)
    (fun x : W => mem_Iic.mpr (mem_Iio.mp x.property).le)
theorem includeOrdinalRange : range includeOrdinal = {endpoint}ᶜ := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩ same
    exact (mem_Iio.mp x.property).ne (congrArg Subtype.val (show includeOrdinal x = endpoint from same))
  intro miss
  have below : y.val < ω₁ := lt_of_le_of_ne (mem_Iic.mp y.property) fun eq => miss (Subtype.ext eq)
  exact ⟨⟨y.val,mem_Iio.mpr below⟩,Subtype.ext rfl⟩

theorem compactOrdinalSegment (a : Ordinal.{0}) : IsCompact (Iic a) := by
  have bounded : Iic a = Icc ⊥ a := by
    ext x
    exact ⟨fun hit => ⟨bot_le,hit⟩,fun hit => hit.2⟩
  rw [bounded]
  exact isCompact_Icc

theorem p339_l36 : CompactSpace W₊ ∧ T2Space W₊ :=
  ⟨isCompact_iff_compactSpace.mp (compactOrdinalSegment _),inferInstance⟩
abbrev ClosedOrdinalCompactHausdorff := p339_l36 -- 339:36-49 | Compactness of a closed bounded ordinal interval. | isCompact_Icc
local instance : CompactSpace W₊ := p339_l36.1
theorem problem_14_5_3 (x : W) : ∃ y : W, x < y := ⟨_,belowNext x⟩
abbrev NoLargestCountableOrdinal := problem_14_5_3 -- 341:35 | A successor still lies below the endpoint.
theorem problem_14_5_105 {K : Set W} (compact : IsCompact K) : ∃ a, K ⊆ Iic a := by
  rcases K.eq_empty_or_nonempty with empty | member
  · exact ⟨ordinalZero,by rw [empty]; exact empty_subset _⟩
  obtain ⟨a,_,greatest⟩ := compact.exists_isGreatest member
  exact ⟨a,greatest⟩
abbrev CompactOrdinalSetsBounded := @problem_14_5_105 -- 342:18-20 | Use the maximum of a nonempty compact ordered subset. | IsCompact.exists_isGreatest
theorem p339_l50 : LocallyCompactSpace W ∧ T2Space W ∧ ¬ CompactSpace W := by
  have opened : IsOpen (range includeOrdinal) := by
    rw [includeOrdinalRange]
    exact isOpen_compl_singleton
  refine ⟨includeOrdinalEmbedding.toHomeomorph.locallyCompactSpace_iff.mpr
    opened.locallyCompactSpace,inferInstance,fun compact => ?_⟩
  obtain ⟨a,upper⟩ := problem_14_5_105 (isCompact_univ (X := W))
  exact (belowNext a).not_ge (upper (mem_univ _))
abbrev OpenOrdinalLocallyCompactNotCompact := p339_l50 -- 339:50-340:4 | The open initial interval has no maximum and is locally compact.
local instance : LocallyCompactSpace W := p339_l50.1
local instance : NoncompactSpace W := not_compactSpace_iff.mp p339_l50.2.2
def p340_l05 : OnePoint W ≃ₜ W₊ :=
  equivOfIsEmbeddingOfRangeEq endpoint includeOrdinal includeOrdinalEmbedding includeOrdinalRange
abbrev OrdinalCompactification := p340_l05 -- 340:5-7 | Restore the endpoint to get the one-point compactification. | OnePoint.equivOfIsEmbeddingOfRangeEq
theorem p340_l03 : ¬ IsOpen ({endpoint} : Set W₊) := by
  intro opened
  have compact : IsCompact (range includeOrdinal) := by
    rw [includeOrdinalRange]; exact opened.isClosed_compl.isCompact
  exact p339_l50.2.2 (isCompact_univ_iff.mp
    (includeOrdinalEmbedding.isCompact_iff.mpr (by simpa using compact)))
abbrev EndpointNotIsolated := p340_l03 -- 339:52-340:4 | An isolated endpoint would leave a compact complement.

theorem lemma_14_5_1 (terms : ℕ → W) : ∃ a, IsLUB (range terms) a := by
  let values := fun n => (terms n).val
  refine ⟨⟨⨆ n, values n,Ordinal.iSup_lt_omega_one (fun n => (terms n).property)⟩,?_,?_⟩
  · rintro _ ⟨n,rfl⟩
    exact le_ciSup (Ordinal.bddAbove_range values) n
  intro upper bounds
  exact ciSup_le fun n => (show values n ≤ upper.val from bounds (mem_range_self n))
abbrev CountableOrdinalSupremum := lemma_14_5_1 -- 340:8-16 | The supremum of a sequence of countable ordinals is countable. | Ordinal.iSup_lt_omega_one

theorem problem_14_5_8_a (terms : ℕ → W) (increasing : Monotone terms) :
    ∃ a, Tendsto terms atTop (𝓝 a) := by
  obtain ⟨a,least⟩ := lemma_14_5_1 terms
  exact ⟨a,tendsto_atTop_isLUB increasing least⟩
abbrev IncreasingCountableOrdinalsConverge := problem_14_5_8_a -- 341:43-44 | Increasing sequences converge to their countable supremum. | tendsto_atTop_isLUB
theorem problem_14_5_8_b (terms : ℕ → W₊) (increasing : Monotone terms) :
    ∃ a, Tendsto terms atTop (𝓝 a) := by
  let values := fun n => (terms n).val
  have upperBound : (⨆ n, values n) ≤ ω₁ := ciSup_le fun n => mem_Iic.mp (terms n).property
  refine ⟨⟨⨆ n, values n,mem_Iic.mpr upperBound⟩,tendsto_atTop_isLUB increasing ⟨?_,?_⟩⟩
  · rintro _ ⟨n,rfl⟩
    exact le_ciSup (Ordinal.bddAbove_range values) n
  intro upper bounds
  exact ciSup_le fun n => (show values n ≤ upper.val from bounds (mem_range_self n))
abbrev IncreasingClosedOrdinalsConverge := problem_14_5_8_b -- 341:43-44 | In the closed interval use the endpoint as an upper bound.

theorem problem_14_5_8_c : ¬ TrivialConvergence W ∧ ¬ TrivialConvergence W₊ := by
  let terms : ℕ → W := Nat.rec ordinalZero fun _ => nextOrdinal
  have rises : StrictMono terms := strictMono_nat_of_lt_succ fun _ => belowNext _
  obtain ⟨a,limit⟩ := problem_14_5_8_a terms rises.monotone
  have varies : ¬ ∀ᶠ n in atTop, terms n = a := by
    intro stable
    obtain ⟨N,tail⟩ := eventually_atTop.mp stable
    exact (rises (Nat.lt_succ_self N)).ne ((tail N le_rfl).trans (tail _ (Nat.le_succ N)).symm)
  exact ⟨fun stable => varies (stable terms a limit),fun stable => varies
    ((stable _ _ ((includeOrdinalEmbedding.continuous.tendsto a).comp limit)).mono
      fun _ same => includeOrdinalEmbedding.injective same)⟩
abbrev NontrivialOrdinalSequenceLimits := problem_14_5_8_c -- 341:43-44 | The first successor sequence converges without ever stabilizing in either interval.

private theorem sequentialWellOrder {A : Type*} [LinearOrder A] [WellFoundedLT A]
    [TopologicalSpace A] (limits : ∀ terms : ℕ → A, Monotone terms → ∃ a, Tendsto terms atTop (𝓝 a)) :
    SeqCompactSpace A := by
  apply isSeqCompact_univ_iff.mp
  intro terms _
  obtain ⟨indices,increasing⟩ := wellQuasiOrdered_le.exists_monotone_subseq terms
  obtain ⟨a,limit⟩ := limits (terms ∘ indices) (fun i j le => increasing i j le)
  exact ⟨a,mem_univ _,indices,indices.strictMono,limit⟩
theorem problem_14_5_11_a : SeqCompactSpace W := sequentialWellOrder problem_14_5_8_a
abbrev CountableOrdinalsSequentiallyCompact := problem_14_5_11_a -- 341:47 | Extract a monotone subsequence in a well-order. | WellQuasiOrdered.exists_monotone_subseq
theorem problem_14_5_11_b : SeqCompactSpace W₊ := sequentialWellOrder problem_14_5_8_b
abbrev ClosedOrdinalsSequentiallyCompact := problem_14_5_11_b -- 341:47-49 | The same extraction works with the endpoint included.
theorem p340_l17 : CountablyCompactSpace W := by
  letI := problem_14_5_11_a
  infer_instance
abbrev OrdinalCountableCompactness := p340_l17 -- 340:17-23 | Sequential compactness implies countable compactness.
theorem p340_l26 : NormalSpace W := inferInstance
abbrev CountableOrdinalsNormal := p340_l26 -- 340:26-39 | Linear order topologies are completely normal. | OrderTopology.completelyNormalSpace
theorem p340_l25 : ¬ Realcompact W := by
  letI := p340_l17
  exact fun real => p339_l50.2.2 (problem_8_6_1_pseudo real problem_7_1_114)
abbrev CountableOrdinalsNotRealcompact := p340_l25 -- 340:24-25 | Realcompactness together with pseudocompactness would imply compactness.
theorem p341_l08 : ¬ Chapter10.RegularParacompact W := by
  letI := p340_l17
  exact fun para => p339_l50.2.2 (problem_14_4_3 problem_7_1_114 para)
abbrev CountableOrdinalsNotParacompact := p341_l08 -- 341:8-10 | Paracompactness would likewise imply compactness.

theorem problem_14_5_1 : ∃ X : Type, Uncountable X ∧ ∃ _order : LinearOrder X, WellFoundedLT X :=
  ⟨ℝ,inferInstance,Chapter10.theorem_10_2_1 ℝ⟩
abbrev UncountableWellOrderedCarrier := problem_14_5_1 -- 341:31-32 | Well-order an uncountable real carrier.
theorem problem_14_5_2 (x : W) : IsOpen ({nextOrdinal x} : Set W) := by
  have isolated : IsOpen ({succ x.val} : Set Ordinal) :=
    Ordinal.isOpen_singleton_iff.mpr (not_isSuccLimit_succ _)
  convert isolated.preimage (continuous_subtype_val (p := fun a => a ∈ Iio (ω₁ : Ordinal.{0}))) using 1
  ext y
  exact Subtype.ext_iff
abbrev SuccessorOrdinalIsolated := problem_14_5_2 -- 341:33-34 | Successors are isolated even in the ambient ordinal topology. | Ordinal.isOpen_singleton_iff

theorem problem_14_5_106 : ¬ SigmaCompactSpace W := by
  rintro ⟨K,compact,cover⟩
  choose bound inside using fun n => problem_14_5_105 (compact n)
  obtain ⟨a,upper,_⟩ := lemma_14_5_1 bound
  obtain ⟨n,hit⟩ := iUnion_eq_univ_iff.mp cover (nextOrdinal a)
  exact (belowNext a).not_ge ((inside n hit).trans (upper (mem_range_self n)))
abbrev CountableOrdinalsNotSigmaCompact := problem_14_5_106 -- 342:21-22 | Countably many compact sets remain bounded.
theorem problem_14_5_107 : ¬ LindelofSpace W := by
  intro small
  exact problem_14_5_106 problem_8_1_124
abbrev CountableOrdinalsNotLindelof := problem_14_5_107 -- 342:23-24 | A locally compact Lindelöf space would be sigma compact.
theorem problem_14_5_4_a : ¬ SecondCountableTopology W :=
  fun countable => problem_14_5_107 inferInstance
abbrev CountableOrdinalsNotSecondCountable := problem_14_5_4_a -- 341:36 | Second countability would imply the Lindelöf property.
theorem problem_14_5_4_b : ¬ SecondCountableTopology W₊ :=
  fun countable => problem_14_5_4_a includeOrdinalEmbedding.isInducing.secondCountableTopology
abbrev ClosedOrdinalsNotSecondCountable := problem_14_5_4_b -- 341:36 | The open subinterval already fails second countability.
theorem problem_14_5_5 : ¬ FirstCountableTopology W₊ := by
  intro first
  have adherent : endpoint ∈ closure (range includeOrdinal) := by
    rw [includeOrdinalRange,closure_compl]
    exact fun hit => p340_l03 (by
      have eq := Subset.antisymm interior_subset (singleton_subset_iff.mpr hit)
      rw [← eq]; exact isOpen_interior)
  obtain ⟨terms,hits,limit⟩ := mem_closure_iff_seq_limit.mp adherent
  choose values agrees using hits
  obtain ⟨a,upper,_⟩ := lemma_14_5_1 values
  have bound : endpoint ≤ includeOrdinal a := le_of_tendsto limit (Eventually.of_forall fun n => by
    rw [← agrees n]
    change values n ≤ a
    exact upper (mem_range_self n))
  change ω₁ ≤ a.val at bound
  exact (mem_Iio.mp a.property).not_ge bound
abbrev EndpointObstructsFirstCountability := problem_14_5_5 -- 341:37 | No sequence from below can approach the endpoint.

theorem problem_14_5_6 : FirstCountableTopology W := by
  constructor
  intro x
  have countable : (Iio (succ x.val)).Countable := by
    rw [Cardinal.countable_iff_lt_aleph_one,Cardinal.mk_Iio_ordinal,Cardinal.lift_lt_aleph_one]
    exact Cardinal.lt_omega_iff_card_lt.mp (nextOrdinal x).property
  letI := countable.to_subtype
  let y : Iio (succ x.val) := ⟨x.val,mem_Iio.mpr (lt_succ x.val)⟩
  have neighborhood : (𝓝 x.val).IsCountablyGenerated := by
    have eq := isOpen_Iio.isOpenEmbedding_subtypeVal.map_nhds_eq y
    change map Subtype.val (𝓝 y) = 𝓝 x.val at eq
    rw [← eq]; infer_instance
  rw [IsEmbedding.subtypeVal.isInducing.nhds_eq_comap]
  infer_instance
abbrev CountableOrdinalsFirstCountable := problem_14_5_6 -- 341:38-40 | Every point has a countable open initial interval with its order topology.

end Wilansky.TopologyForAnalysis.Chapter14
