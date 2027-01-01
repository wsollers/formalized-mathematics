import Copson.MetricSpaces.Chapter05.Criteria
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Order.UpperLower.Basic

open Set
namespace Copson.MetricSpaces.Chapter05

variable {a b : ℝ} {A : Set ℝ}

theorem p073_l14 (x y : ℝ) : dist x y = |x - y| := Real.dist_eq x y
abbrev RealLineDistance := p073_l14

abbrev p073_l15 (a b : ℝ) := Icc a b
abbrev ClosedInterval := p073_l15

theorem p073_l16 (a b : ℝ) : Bornology.IsBounded (Icc a b) ∧ IsClosed (Icc a b) :=
  ⟨Metric.isBounded_Icc a b, isClosed_Icc⟩
abbrev ClosedIntervalBoundedAndClosed := p073_l16

theorem p073_l17 (a : ℝ) : Icc a a = {a} := Icc_self a
abbrev CollapsedInterval := p073_l17

abbrev p073_l18 (a b : ℝ) := Ioo a b
abbrev OpenInterval := p073_l18

theorem p073_l19 (a b : ℝ) :
    Icc a b \ {a, b} = Ioo a b ∧ Bornology.IsBounded (Ioo a b) ∧ IsOpen (Ioo a b) := by
  refine ⟨?_, Metric.isBounded_Ioo _ _, isOpen_Ioo⟩
  ext x
  simp only [mem_sdiff, mem_Icc, mem_insert_iff, mem_singleton_iff, mem_Ioo]
  constructor
  · rintro ⟨⟨lower, upper⟩, missing⟩
    exact ⟨lower.lt_of_ne (fun same => missing (Or.inl same.symm)),
      upper.lt_of_ne (fun same => missing (Or.inr same))⟩
  · rintro ⟨lower, upper⟩
    exact ⟨⟨lower.le, upper.le⟩, fun endpoint => endpoint.elim lower.ne' upper.ne⟩
abbrev RemoveEndpointsOfClosedInterval := p073_l19

abbrev p073_l21 (a b : ℝ) := Ioc a b
abbrev LeftOpenInterval := p073_l21

abbrev p073_l22 (a b : ℝ) := Ico a b
abbrev RightOpenInterval := p073_l22

theorem p073_l20_counterexample (a : ℝ) : IsClopen (Ioc a a) ∧ IsClopen (Ico a a) := by
  simp only [Ioc_self, Ico_self]
  exact ⟨isClopen_empty, isClopen_empty⟩
abbrev CoincidentHalfOpenEndpointsGiveClopenSets := p073_l20_counterexample

-- `ordered` added because of Errata Copson-022.
theorem p073_l20_left (ordered : a < b) :
    Bornology.IsBounded (Ioc a b) ∧ ¬ IsOpen (Ioc a b) ∧ ¬ IsClosed (Ioc a b) := by
  refine ⟨Metric.isBounded_Ioc _ _, fun opened => ?_, fun closed => ?_⟩
  · have inside : b ∈ interior (Ioc a b) := opened.interior_eq.symm ▸
      (show b ∈ Ioc a b from ⟨ordered, le_rfl⟩)
    rw [interior_Ioc] at inside
    exact lt_irrefl _ inside.2
  · have inside : a ∈ closure (Ioc a b) := by rw [closure_Ioc ordered.ne]; exact ⟨le_rfl, ordered.le⟩
    rw [closed.closure_eq] at inside
    exact lt_irrefl _ inside.1
abbrev LeftOpenIntervalNeitherOpenNorClosed := @p073_l20_left

-- `ordered` added because of Errata Copson-022.
theorem p073_l20_right (ordered : a < b) :
    Bornology.IsBounded (Ico a b) ∧ ¬ IsOpen (Ico a b) ∧ ¬ IsClosed (Ico a b) := by
  refine ⟨Metric.isBounded_Ico _ _, fun opened => ?_, fun closed => ?_⟩
  · have inside : a ∈ interior (Ico a b) := by rw [opened.interior_eq]; exact ⟨le_rfl, ordered⟩
    rw [interior_Ico] at inside
    exact lt_irrefl _ inside.1
  · have inside : b ∈ closure (Ico a b) := by rw [closure_Ico ordered.ne]; exact ⟨ordered.le, le_rfl⟩
    rw [closed.closure_eq] at inside
    exact lt_irrefl _ inside.2
abbrev RightOpenIntervalNeitherOpenNorClosed := @p073_l20_right

theorem p073_l23 (x : ℝ) : (⊥ : EReal) < x ∧ (x : EReal) < ⊤ :=
  ⟨EReal.bot_lt_coe x, EReal.coe_lt_top x⟩
abbrev RealPointsExcludeInfinities := p073_l23

theorem p073_l24 (a : ℝ) : IsOpen (Ioi a) ∧ ¬ BddAbove (Ioi a) :=
  ⟨isOpen_Ioi, not_bddAbove_Ioi a⟩
abbrev OpenRightRayUnbounded := p073_l24

theorem p073_l26 (a : ℝ) : IsOpen (Iio a) ∧ ¬ BddBelow (Iio a) :=
  ⟨isOpen_Iio, not_bddBelow_Iio a⟩
abbrev OpenLeftRayUnbounded := p073_l26

theorem p073_l27 (a : ℝ) : IsClosed (Ici a) ∧ ¬ BddAbove (Ici a) ∧ (Ici a)ᶜ = Iio a :=
  ⟨isClosed_Ici, not_bddAbove_Ici a, compl_Ici⟩
abbrev ClosedRightRayUnbounded := p073_l27

theorem p073_l28 (a : ℝ) : IsClosed (Iic a) ∧ ¬ BddBelow (Iic a) ∧ (Iic a)ᶜ = Ioi a :=
  ⟨isClosed_Iic, not_bddBelow_Iic a, compl_Iic⟩
abbrev ClosedLeftRayUnbounded := p073_l28

theorem p074_l11 (nonempty : A.Nonempty) : IsConnected A ↔ A.OrdConnected :=
  ⟨fun connected => connected.2.ordConnected, fun interval => ⟨nonempty, interval.isPreconnected⟩⟩
abbrev NonemptyConnectedIffInterval := @p074_l11

theorem p074_l12 (a : ℝ) : IsConnected (Icc a a) := by
  rw [p073_l17]
  exact isConnected_singleton
abbrev SingletonIntervalConnected := p074_l12

theorem p074_l13 (interval : A.OrdConnected) : PreconnectedSpace A :=
  isPreconnected_iff_preconnectedSpace.mp interval.isPreconnected
abbrev IntervalAsConnectedSubspace := @p074_l13

theorem p074_l17 (connected : IsPreconnected A) :
    (¬ BddBelow A → sInf ((↑) '' A : Set EReal) = ⊥) ∧
    (¬ BddAbove A → sSup ((↑) '' A : Set EReal) = ⊤) ∧
    (¬ BddBelow A → ¬ BddAbove A → A = univ) := by
  refine ⟨fun unbounded => ?_, fun unbounded => ?_, connected.eq_univ_of_unbounded⟩
  · apply eq_bot_iff.mpr
    by_contra! above
    obtain ⟨y, _, right⟩ := EReal.exists_between_coe_real above
    obtain ⟨x, member, below⟩ := not_bddBelow_iff.mp unbounded y
    exact (not_lt_of_ge (sInf_le (mem_image_of_mem _ member)))
      ((EReal.coe_lt_coe below).trans right)
  · apply eq_top_iff.mpr
    by_contra! below
    obtain ⟨y, left, _⟩ := EReal.exists_between_coe_real below
    obtain ⟨x, member, above⟩ := not_bddAbove_iff.mp unbounded y
    exact (not_lt_of_ge (le_sSup (mem_image_of_mem _ member)))
      (left.trans (EReal.coe_lt_coe above))
abbrev ExtendedEndpointsOfUnboundedIntervals := @p074_l17

theorem p074_l19 {x : ℝ} (missing : x ∉ A) (left : (A ∩ Iio x).Nonempty)
    (right : (A ∩ Ioi x).Nonempty) : ¬ IsPreconnected A := by
  refine (p069_l32 _).mpr ⟨Iio x, Ioi x, isOpen_Iio, isOpen_Ioi,
    disjoint_left.mpr fun _ below above =>
      lt_asymm (mem_Iio.mp below) (mem_Ioi.mp above), ?_, left, right⟩
  intro y member
  have different : y ≠ x := fun equal => missing (equal ▸ member)
  rw [mem_union, mem_Iio, mem_Ioi]
  exact lt_or_gt_of_ne different
abbrev MissingInteriorPointDisconnects := @p074_l19

theorem p074_l24 (connected : IsPreconnected A) {x : ℝ}
    (above : sInf ((↑) '' A : Set EReal) < x) (below : (x : EReal) < sSup ((↑) '' A : Set EReal)) :
    x ∈ A := by
  obtain ⟨_, ⟨a, left, rfl⟩, lower⟩ := sInf_lt_iff.mp above
  obtain ⟨_, ⟨b, right, rfl⟩, upper⟩ := lt_sSup_iff.mp below
  exact connected.Icc_subset left right
    ⟨(EReal.coe_lt_coe_iff.mp lower).le, (EReal.coe_lt_coe_iff.mp upper).le⟩
abbrev PointsBetweenExtendedExtrema := @p074_l24

theorem p074_l26 (connected : IsPreconnected A) :
    A ∈ ({Icc (sInf A) (sSup A), Ico (sInf A) (sSup A), Ioc (sInf A) (sSup A),
      Ioo (sInf A) (sSup A), Ici (sInf A), Ioi (sInf A), Iic (sSup A), Iio (sSup A), univ, ∅}
      : Set (Set ℝ)) :=
  connected.mem_intervals
abbrev RealIntervalEndpointClassification := @p074_l26

end Copson.MetricSpaces.Chapter05
