import OSearcoid.MetricSpaces.AppendixB.Order
import OSearcoid.MetricSpaces.AppendixB.Extended
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.PNat.Equiv
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Denumerable
import Mathlib.Topology.Bases
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.DenseEmbedding
import Mathlib.Topology.UnitInterval

namespace OSearcoid.MetricSpaces.AppendixB

open Set Function Cardinal TopologicalSpace
open scoped Cardinal
universe u

def definition_b_17_1_equal (X Y : Type*) : Prop := Nonempty (X ≃ Y)
abbrev Equinumerous := definition_b_17_1_equal

def definition_b_17_1_greater (X Y : Type*) : Prop :=
  Nonempty (X ↪ Y) ∧ ¬Equinumerous X Y
abbrev StrictlySmallerCardinality := definition_b_17_1_greater

theorem p283_l26 (X Y : Type*) [Fintype X] [Fintype Y] :
    Fintype.card X = Fintype.card Y ↔ Equinumerous X Y :=
  ⟨fun same => ⟨Fintype.equivOfCardEq same⟩, fun ⟨e⟩ => Fintype.card_congr e⟩
abbrev FiniteCardinalityCriterion := p283_l26

theorem theorem_b_17_2 {X Y : Type*} (smaller : StrictlySmallerCardinality X Y) :
    ¬StrictlySmallerCardinality Y X := by
  rintro ⟨⟨backward⟩, _⟩
  obtain ⟨forward⟩ := smaller.1
  exact smaller.2 (Embedding.antisymm forward backward)
abbrev StrictCardinalityIsAsymmetric := @theorem_b_17_2

theorem definition_b_17_3_countable (X : Type*) :
    Countable X ↔ ∃ subset : Set ℕ+, Equinumerous X subset := by
  constructor
  · intro countable
    obtain ⟨code, injective⟩ := countable.exists_injective_nat'
    let positive := Equiv.pnatEquivNat.symm
    exact ⟨range (positive ∘ code), ⟨Equiv.ofInjective _ (positive.injective.comp injective)⟩⟩
  · rintro ⟨subset, ⟨bijection⟩⟩
    exact ((Equiv.pnatEquivNat.injective.comp Subtype.val_injective).comp
      bijection.injective).countable
abbrev CountableByPositiveIntegerLabels := definition_b_17_3_countable

theorem definition_b_17_3_denumerable (X : Type*) :
    Equinumerous X ℕ+ ↔ Countable X ∧ Infinite X := by
  constructor
  · rintro ⟨equiv⟩
    have labels := equiv.trans Equiv.pnatEquivNat
    exact ⟨labels.injective.countable, labels.infinite_iff.mpr inferInstance⟩
  · rintro ⟨countable, infinite⟩
    obtain ⟨enumeration⟩ := (inferInstance : Nonempty (X ≃ ℕ))
    exact ⟨enumeration.trans Equiv.pnatEquivNat.symm⟩
abbrev DenumerableMeansCountablyInfinite := definition_b_17_3_denumerable

theorem definition_b_17_3_finite (X : Type*) :
    Finite X ↔ StrictlySmallerCardinality X ℕ+ := by
  constructor
  · intro finite
    obtain ⟨code, injective⟩ := exists_injective_nat X
    exact ⟨⟨⟨_, Equiv.pnatEquivNat.symm.injective.comp injective⟩⟩,
      fun equiv => ((definition_b_17_3_denumerable X).mp equiv).2.false⟩
  · rintro ⟨⟨code⟩, smaller⟩
    exact not_infinite_iff_finite.mp fun infinite =>
      smaller ((definition_b_17_3_denumerable X).mpr
        ⟨(Equiv.pnatEquivNat.injective.comp code.injective).countable, infinite⟩)
abbrev FinitenessByStrictComparison := definition_b_17_3_finite

theorem definition_b_17_3_uncountable (X : Type*) : Uncountable X ↔ ¬Countable X :=
  ⟨fun uncountable => uncountable.not_countable, fun impossible => ⟨impossible⟩⟩
abbrev UncountableMeansNotCountable := definition_b_17_3_uncountable

theorem theorem_b_17_4_i {X : Type*} {family : Set (Set X)}
    (indices : family.Countable) (members : ∀ A ∈ family, A.Countable) :
    (⋃₀ family).Countable := indices.sUnion members
abbrev CountableUnionOfCountableSets := @theorem_b_17_4_i

theorem theorem_b_17_4_ii {ι : Type*} [Finite ι] {E : ι → Type*} {sets : ∀ i, Set (E i)}
    (countable : ∀ i, (sets i).Countable) : (univ.pi sets).Countable :=
  countable_univ_pi countable
abbrev FiniteProductOfCountableSets := @theorem_b_17_4_ii

theorem p284_l18 : Countable ℚ ∧ Uncountable ℝ := ⟨inferInstance, inferInstance⟩
abbrev RationalsAndRealsDifferInSize := p284_l18

theorem p284_l19 {S : Set ℝ} (interval : RealInterval S) (several : S.Nontrivial) :
    ¬S.Countable := by
  obtain ⟨a, left, b, right, distinct⟩ := several
  have contains {x y : ℝ} (first : x ∈ S) (last : y ∈ S) (ordered : x < y) :
      𝔠 ≤ #S := by
    rw [← mk_Ioo_real ordered]
    exact mk_le_mk_of_subset (Ioo_subset_Icc_self.trans ((p275_l21.mp interval).2.out first last))
  have large : 𝔠 ≤ #S := (lt_or_gt_of_ne distinct).elim (contains left right) (contains right left)
  exact fun countable => aleph0_lt_continuum.not_ge
    (large.trans (le_aleph0_iff_set_countable.mpr countable))
abbrev NondegenerateIntervalsAreUncountable := @p284_l19

-- The cardinalities are equal because of Errata OSearcoid-042.
theorem p284_l20_corrected : Equinumerous ℝ C(unitInterval, ℝ) := by
  let constants (r : ℝ) := ContinuousMap.const unitInterval r
  have lower : #ℝ ≤ #C(unitInterval, ℝ) :=
    mk_le_of_injective (f := constants) fun _ _ same =>
      congrArg (fun f : C(unitInterval, ℝ) => f 0) same
  let sample (f : C(unitInterval, ℝ)) := f ∘ denseSeq unitInterval
  have upper : #C(unitInterval, ℝ) ≤ #(ℕ → ℝ) := by
    apply mk_le_of_injective (f := sample)
    intro f g same
    exact ContinuousMap.ext (congrFun
      ((denseRange_denseSeq unitInterval).equalizer f.continuous g.continuous same))
  rw [← power_def, mk_real, mk_nat, continuum_power_aleph0] at upper
  exact Cardinal.eq.mp (le_antisymm lower (upper.trans_eq mk_real.symm))
abbrev ContinuousIntervalFunctionsHaveContinuumSize := p284_l20_corrected

theorem p284_l20_counterexample : ¬StrictlySmallerCardinality ℝ C(unitInterval, ℝ) :=
  fun greater => greater.2 p284_l20_corrected
abbrev ContinuousIntervalFunctionsDoNotOutnumberReals := p284_l20_counterexample

theorem p284_l21 (X : Type u) : StrictlySmallerCardinality X (Set X) := by
  have larger : #X < #(Set X) := by rw [mk_set]; exact Cardinal.cantor _
  exact ⟨(Cardinal.le_def _ _).mp larger.le, fun equal => larger.ne (Cardinal.eq.mpr equal)⟩
abbrev PowerSetsGiveArbitrarilyLargerSizes := p284_l21

theorem p284_l22 (X : Type*) : Finite X ↔ Countable X ∧ ¬Equinumerous X ℕ+ := by
  rw [definition_b_17_3_denumerable]
  exact ⟨fun finite => ⟨inferInstance, fun pair => pair.2.false⟩,
    fun pair => not_infinite_iff_finite.mp fun infinite => pair.2 ⟨pair.1, infinite⟩⟩
abbrev FiniteExactlyWhenCountableButNotDenumerable := p284_l22

private theorem minimaFromWellFounded {X : Type*} [LinearOrder X]
    (wf : WellFounded ((· < ·) : X → X → Prop)) : WellOrderedByMinima X := by
  intro S inhabited
  obtain ⟨x, member, smallest⟩ := wf.has_min S inhabited
  exact ⟨x, member, fun y inside => le_of_not_gt (smallest y inside)⟩

theorem p284_l23 : ∃ order : LinearOrder ℝ, @WellOrderedByMinima ℝ order ∧ Uncountable ℝ := by
  let order := IsWellOrder.linearOrder (@WellOrderingRel ℝ)
  exact ⟨order, @minimaFromWellFounded ℝ order WellOrderingRel.isWellOrder.wf, inferInstance⟩
abbrev AnUncountableWellOrder := p284_l23

theorem p284_l24 : Countable ℤ ∧ ¬WellOrderedByMinima ℤ :=
  ⟨inferInstance, fun minima => p272_l03.1 (minima univ univ_nonempty)⟩
abbrev CountableTotalOrderWithoutMinima := p284_l24

theorem p284_l25 : Countable (WithTop ℕ) ∧ WellOrderedByMinima (WithTop ℕ) ∧
    ¬EnumerativelyOrdered (WithTop ℕ) := by
  refine ⟨inferInstance, minimaFromWellFounded wellFounded_lt, fun enumerative => ?_⟩
  let embed : ℕ → WithTop ℕ := (↑)
  obtain ⟨_, ⟨n, rfl⟩, largest⟩ :=
    (enumerative (range embed) (range_nonempty _)).1 ⟨⊤, fun _ _ => le_top⟩
  exact (WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)).not_ge
    (largest (mem_range_self (n + 1)))
abbrev ACountableWellOrderWithABoundedSetWithoutMaximum := p284_l25

private theorem finiteInterval {X : Type*} [LinearOrder X] (order : EnumerativelyOrdered X)
    (a b : X) : (Icc a b).Finite := by
  by_contra infinite
  let bad := {x : X | a ≤ x ∧ (Icc a x).Infinite}
  have ordered : a ≤ b := by
    by_contra! wrong
    exact infinite (by rw [Icc_eq_empty_of_lt wrong]; exact finite_empty)
  obtain ⟨x, ⟨above, many⟩, first⟩ :=
    (order bad ⟨b, ordered, infinite⟩).2 ⟨a, fun _ member => member.1⟩
  have strict : a < x := lt_of_le_of_ne above (by
    rintro rfl; exact many (by simp))
  obtain ⟨y, between, greatest⟩ :=
    (order (Ico a x) (nonempty_Ico.mpr strict)).1 ⟨x, fun _ member => member.2.le⟩
  have previous : (Icc a y).Finite := by
    by_contra again
    exact between.2.not_ge (first (show y ∈ bad from ⟨between.1, again⟩))
  apply many
  apply (previous.insert x).subset
  intro z member
  rcases member.2.eq_or_lt with equal | less
  · exact Or.inl equal
  · exact Or.inr ⟨member.1, greatest (show z ∈ Ico a x from ⟨member.1, less⟩)⟩

theorem p284_l26 {X : Type*} [LinearOrder X] (order : EnumerativelyOrdered X) : Countable X := by
  cases isEmpty_or_nonempty X with
  | inl empty => infer_instance
  | inr inhabited =>
    obtain ⟨origin⟩ := inhabited
    let code (x : X) := ((Icc origin x).ncard, (Icc x origin).ncard)
    have separates {x y : X} (lt : x < y) : code x ≠ code y := by
      intro same
      by_cases above : origin ≤ y
      · have strict : Icc origin x ⊂ Icc origin y :=
          ⟨fun _ member => ⟨member.1, member.2.trans lt.le⟩,
            fun back => lt.not_ge (back (right_mem_Icc.mpr above)).2⟩
        exact (ncard_lt_ncard strict (finiteInterval order _ _)).ne (congrArg Prod.fst same)
      · have strict : Icc y origin ⊂ Icc x origin :=
          ⟨fun _ member => ⟨lt.le.trans member.1, member.2⟩,
            fun back => lt.not_ge (back (left_mem_Icc.mpr (lt.trans (not_le.mp above)).le)).1⟩
        exact (ncard_lt_ncard strict (finiteInterval order _ _)).ne (congrArg Prod.snd same.symm)
    have injective : Injective code := fun _ _ same => by
      by_contra different
      exact (lt_or_gt_of_ne different).elim (fun lt => separates lt same)
        (fun gt => separates gt same.symm)
    exact injective.countable
abbrev EnumerativeOrdersAreCountable := @p284_l26

end OSearcoid.MetricSpaces.AppendixB
