import Wilansky.TopologyForAnalysis.Chapter14.OrdinalTails

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open Set Filter Topology TopologicalSpace Order Ordinal Cardinal OnePoint
local notation "W" => CountableOrdinals
local notation "W₊" => ClosedOrdinalInterval

def p341_l12 (A : Type) [LinearOrder A] [WellFoundedLT A] [Uncountable A]
    (small : ∀ x : A, (Iio x).Countable) : A ≃o W := by
  let r := fun x y : A => x < y
  have bounded (x : A) : typein r x < (ω₁ : Ordinal.{0}) := by
    rw [Cardinal.lt_omega_iff_card_lt,card_typein]
    exact (Cardinal.countable_iff_lt_aleph_one _).mp (small x)
  have large : (ω₁ : Ordinal.{0}) ≤ Ordinal.type r := by
    rw [← not_lt,Cardinal.lt_omega_iff_card_lt,card_type]
    exact not_lt.mpr (Cardinal.aleph_one_le_iff.mpr Cardinal.aleph0_lt_mk)
  let rank : A → W := fun x => ⟨typein r x,mem_Iio.mpr (bounded x)⟩
  have onto : Function.Surjective rank := by
    intro a
    obtain ⟨x,hit⟩ := typein_surj r ((mem_Iio.mp a.property).trans_le large)
    exact ⟨x,Subtype.ext hit⟩
  refine ⟨Equiv.ofBijective rank ⟨fun x y same => typein_injective r
    (congrArg Subtype.val same),onto⟩,?_⟩
  intro x y
  exact (typein_le_typein r).trans not_lt
abbrev OrdinalModelIndependentOfAmbientWellOrder := @p341_l12 -- 341:11-24 | Rank identifies each uncountable well-order with countable strict initial segments with the first uncountable ordinal. | Ordinal.typein_surj,Ordinal.card_typein
def p341_l24 (A B : Type) [LinearOrder A] [LinearOrder B] [WellFoundedLT A] [WellFoundedLT B]
    [Uncountable A] [Uncountable B] [TopologicalSpace A] [OrderTopology A]
    [TopologicalSpace B] [OrderTopology B] (first : ∀ x : A, (Iio x).Countable)
    (second : ∀ y : B, (Iio y).Countable) : A ≃ₜ B :=
  ((p341_l12 A first).trans (p341_l12 B second).symm).toHomeomorph
abbrev OrdinalModelsHomeomorphic := @p341_l24 -- 341:24-25 | The comparison is an order isomorphism, hence a homeomorphism. | OrderIso.toHomeomorph

theorem p340_l24_a : ¬ MetrizableSpace W := by
  intro metric
  letI := metrizableSpaceMetric W
  exact p341_l08 p338_l24
abbrev CountableOrdinalsNonmetrizable := p340_l24_a -- 340:24-25 | Any metric presentation would imply paracompactness.
theorem p340_l24_b : ¬ MetrizableSpace W₊ := fun metric => problem_14_5_5 inferInstance
abbrev ClosedOrdinalsNonmetrizable := p340_l24_b -- 340:24-25 | Metrizability contradicts failure of first countability.
theorem p341_l28 (a : Ordinal) : Iic a = Iio (succ a) := (Iio_succ_eq_Iic a).symm
abbrev OrdinalSuccessorInitialSegment := p341_l28 -- 341:25-29 | The strict initial segment of a successor includes the predecessor. | Set.Iio_succ_eq_Iic

theorem problem_14_5_104 (a : W) : ∃ b > a, ¬ IsOpen ({b} : Set W) := by
  let terms : ℕ → W := Nat.rec a fun _ => nextOrdinal
  have rises : StrictMono terms := strictMono_nat_of_lt_succ fun n => belowNext _
  obtain ⟨b,least⟩ := lemma_14_5_1 terms
  have less (n : ℕ) : terms n < b :=
    (rises (Nat.lt_succ_self n)).trans_le (least.1 (mem_range_self (n+1)))
  refine ⟨b,less 0,fun opened => ?_⟩
  obtain ⟨n,hit⟩ := ((tendsto_atTop_isLUB rises.monotone least).eventually
    (opened.mem_nhds (mem_singleton b))).exists
  exact (less n).ne hit
abbrev LimitOrdinalsCofinal := problem_14_5_104 -- 342:12-17 | Iterated successors tend to a strictly larger nonisolated point.
def problem_14_5_104_def (a : W₊) := ¬ IsOpen ({a} : Set W₊)
abbrev LimitOrdinalPoint := problem_14_5_104_def -- 342:12 | Nonisolated points of the closed interval.
theorem problem_14_5_9_a : ¬ ExtremallyDisconnected W := by
  intro ed
  letI := problem_14_5_6
  letI : DiscreteTopology W := theorem_14_1_5_b
  obtain ⟨b,_,notOpen⟩ := problem_14_5_104 ordinalZero
  exact notOpen (isOpen_discrete _)
abbrev OrdinalOpenClosuresFail := problem_14_5_9_a -- 341:45 | First countability and nonisolated countable limits obstruct open closures.
theorem problem_14_5_9_b : ¬ ExtremallyDisconnected W₊ := by
  intro ed
  exact problem_14_5_8_c.2 theorem_14_1_5_a
abbrev ClosedOrdinalOpenClosuresFail := problem_14_5_9_b -- 341:45 | The same strictly increasing sequence also converges in the closed interval.

theorem problem_14_5_7 : ∃ e : OnePoint ℕ → W, IsEmbedding e := by
  let terms : ℕ → W := Nat.rec ordinalZero fun _ => nextOrdinal
  have rises : StrictMono terms := strictMono_nat_of_lt_succ fun n => belowNext _
  obtain ⟨a,least⟩ := lemma_14_5_1 terms
  have less (n : ℕ) : terms n < a :=
    (rises (Nat.lt_succ_self n)).trans_le (least.1 (mem_range_self (n+1)))
  let extend : OnePoint ℕ → W := fun p => p.elim a terms
  have regular : Continuous extend := by
    apply continuous_iff_continuousAt.mpr
    intro point
    induction point using OnePoint.rec with
    | coe n => exact continuousAt_coe.mpr (continuous_of_discreteTopology.continuousAt)
    | infty =>
      apply continuousAt_infty.mpr
      intro S near
      obtain ⟨N,later⟩ := eventually_atTop.mp ((tendsto_atTop_isLUB rises.monotone least) near)
      exact ⟨Iio N,(finite_Iio N).isClosed,(finite_Iio N).isCompact,
        fun n hn => later n (le_of_not_gt hn)⟩
  refine ⟨extend,(regular.isClosedEmbedding ?_).isEmbedding⟩
  intro p q
  induction p using OnePoint.rec <;> induction q using OnePoint.rec
  · exact fun _ => rfl
  · exact fun eq => False.elim ((less _).ne' eq)
  · exact fun eq => False.elim ((less _).ne eq)
  · exact fun eq => congrArg ((↑) : ℕ → OnePoint ℕ) (rises.injective eq)
abbrev OrdinalContainsConvergentSequence := problem_14_5_7 -- 341:41-42 | Extend the first successor sequence by its limit to embed the compactified naturals.

theorem problem_14_5_101 (f : W → W₊) (limit : Tendsto f atTop (𝓝 endpoint)) :
    ∃ a, includeOrdinal a ≤ f a := ⟨ordinalZero,show 0 ≤ (f ordinalZero).val from bot_le⟩
abbrev OrdinalNetHasNondescendingValue := problem_14_5_101 -- 342:3-5 | The least argument itself suffices, irrespective of convergence.
theorem problem_14_5_102 {a b : W₊} (least : IsLUB (Iio a) b) :
    b = a ∨ succ b.val = a.val := by
  have below : b ≤ a := least.2 (fun _ hit => le_of_lt hit)
  rcases below.eq_or_lt with same | strict
  · exact Or.inl same
  right
  have bound : succ b.val ≤ a.val := succ_le_of_lt (show b.val < a.val from strict)
  refine bound.eq_or_lt.resolve_right fun gap => ?_
  let c : W₊ := ⟨succ b.val,mem_Iic.mpr (bound.trans (mem_Iic.mp a.property))⟩
  have between : c ∈ Iio a := by
    change succ b.val < a.val
    exact gap
  have impossible := least.1 between
  change succ b.val ≤ b.val at impossible
  exact (lt_succ b.val).not_ge impossible
abbrev PredecessorSupremumDichotomy := @problem_14_5_102 -- 342:6-9 | A gap after the supremum can only be a single successor step.
theorem problem_14_5_103_counterexample :
    ∃ a : W₊, IsOpen ({a} : Set W₊) ∧ ¬ ∃ b : W₊, succ b.val = a.val := by
  refine ⟨includeOrdinal ordinalZero,?_,?_⟩
  · have opened : IsOpen ({0} : Set Ordinal.{0}) :=
      Ordinal.isOpen_singleton_iff.mpr fun limit => limit.ne_zero rfl
    convert opened.preimage (continuous_subtype_val (p := fun a => a ∈ Iic (ω₁ : Ordinal.{0}))) using 1
    ext y; exact Subtype.ext_iff
  rintro ⟨b,same⟩
  exact (lt_succ b.val).not_ge (same.le.trans bot_le)
abbrev ZeroIsIsolatedButNotSuccessor := problem_14_5_103_counterexample -- 342:10-11 | Zero is a counterexample to the unqualified converse.
-- The first ordinal included because of Errata Wilansky-092.
theorem problem_14_5_103_corrected (a : W₊) :
    IsOpen ({a} : Set W₊) ↔ a.val = 0 ∨ ∃ b : W₊, succ b.val = a.val := by
  have initial : IsOpen (Iic (ω₁ : Ordinal.{0})) := by
    rw [← Iio_succ_eq_Iic]; exact isOpen_Iio
  constructor
  · intro openPoint
    have ambient := initial.isOpenEmbedding_subtypeVal.isOpenMap _ openPoint
    rw [image_singleton,Ordinal.isOpen_singleton_iff,not_isSuccLimit_iff] at ambient
    rcases ambient with first | successor
    · exact Or.inl (first bot_le |>.antisymm bot_le)
    obtain ⟨b,_,eq⟩ := not_isSuccPrelimit_iff_succ_eq.mp successor
    exact Or.inr ⟨⟨b,mem_Iic.mpr (((le_succ b).trans eq.le).trans (mem_Iic.mp a.property))⟩,eq⟩
  intro cases
  have opened : IsOpen ({a.val} : Set Ordinal) := by
    apply Ordinal.isOpen_singleton_iff.mpr
    rcases cases with zero | ⟨b,eq⟩
    · exact fun limit => limit.ne_zero zero
    exact fun limit => limit.succ_ne _ eq
  convert opened.preimage (continuous_subtype_val (p := fun x => x ∈ Iic (ω₁ : Ordinal.{0}))) using 1
  ext y; exact Subtype.ext_iff
abbrev IsolatedOrdinalZeroOrSuccessor := problem_14_5_103_corrected -- 342:10-11 | Include the least ordinal as the additional isolated point.

end Wilansky.TopologyForAnalysis.Chapter14
