import Copson.MetricSpaces.Chapter05.OpenComponents
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.OrderIsoNat
import Mathlib.Data.Set.Card

noncomputable section
open Set MeasureTheory Function
open scoped ENNReal
namespace Copson.MetricSpaces.Chapter05

variable {U C D : Set ℝ} {n : ℕ}

def longParts (U : Set ℝ) (n : ℕ) :=
  {C ∈ Components U | 1 / (n : ℝ) ≤ volume.real C}

private lemma finiteVolume (bounded : U ⊆ Ioo (0 : ℝ) 1) (part : C ∈ Components U) :
    volume C ≠ ∞ :=
  ne_of_lt ((measure_mono ((componentSubset part).trans bounded)).trans_lt
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))

private lemma packingBound (opened : IsOpen U) (bounded : U ⊆ Ioo (0 : ℝ) 1) (positive : 0 < n)
    (pieces : Finset (Set ℝ)) (within : ↑pieces ⊆ longParts U n) : pieces.card ≤ n := by
  have part : ∀ C ∈ pieces, C ∈ Components U := fun _ member => (within member).1
  have disjoint : (↑pieces : Set (Set ℝ)).PairwiseDisjoint id :=
    fun _ first _ second => p075_l04 U (part _ first) (part _ second)
  have total : (⋃ C ∈ pieces, id C) ⊆ Ioo (0 : ℝ) 1 :=
    iUnion₂_subset fun C member => (componentSubset (part C member)).trans bounded
  have estimate : (pieces.card : ℝ) / n ≤ 1 := by
    calc
      (pieces.card : ℝ) / n = ∑ _C ∈ pieces, 1 / (n : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ∑ C ∈ pieces, volume.real (id C) := Finset.sum_le_sum fun _ member => (within member).2
      _ = volume.real (⋃ C ∈ pieces, id C) := (measureReal_biUnion_finset disjoint
        (fun C member => (p075_l11 opened (part C member)).measurableSet)
        (fun C member => finiteVolume bounded (part C member))).symm
      _ ≤ volume.real (Ioo (0 : ℝ) 1) := measureReal_mono total
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      _ = 1 := by norm_num [Real.volume_real_Ioo]
  have castBound := (div_le_iff₀ (by exact_mod_cast positive : (0 : ℝ) < n)).mp estimate
  rw [one_mul] at castBound
  exact_mod_cast castBound

theorem p075_l18 (opened : IsOpen U) (bounded : U ⊆ Ioo (0 : ℝ) 1) (positive : 0 < n) :
    (longParts U n).Finite ∧ (longParts U n).ncard ≤ n := by
  classical
  have finite : (longParts U n).Finite := by
    by_contra infinite
    obtain ⟨pieces, within, size⟩ := Set.Infinite.exists_subset_card_eq infinite (n + 1)
    have bound := packingBound opened bounded positive pieces within
    omega
  refine ⟨finite, ?_⟩
  rw [ncard_eq_toFinset_card _ finite]
  exact packingBound opened bounded positive _ (by simp)
abbrev UnitIntervalPackingBound := @p075_l18

theorem p075_l21 (opened : IsOpen U) (bounded : U ⊆ Ioo (0 : ℝ) 1) (start : 2 ≤ n) :
    {C ∈ longParts U n | volume.real C < 1 / ((n : ℝ) - 1)}.Finite :=
  (p075_l18 opened bounded (show 0 < n by omega)).1.subset (fun _ inside => inside.1)
abbrev ReciprocalLengthBandsFinite := @p075_l21

private lemma reachesBand (opened : IsOpen U) (bounded : U ⊆ Ioo (0 : ℝ) 1) (part : C ∈ Components U) :
    ∃ k : ℕ, 2 ≤ k ∧ 1 / (k : ℝ) ≤ volume.real C := by
  have positive : 0 < volume.real C :=
    ENNReal.toReal_pos ((p075_l11 opened part).measure_ne_zero volume
      (p072_l17_connected part).nonempty) (finiteVolume bounded part)
  obtain ⟨k, small⟩ := exists_nat_one_div_lt positive
  refine ⟨k + 2, by omega, ?_⟩
  push_cast
  exact (one_div_le_one_div_of_le (by positivity) (by linarith : (k : ℝ) + 1 ≤ k + 2)).trans small.le

open Classical in
def lengthBand (opened : IsOpen U) (bounded : U ⊆ Ioo (0 : ℝ) 1) (part : Components U) : ℕ :=
  Nat.find (reachesBand opened bounded part.property)

theorem p075_l23 (opened : IsOpen U) (bounded : U ⊆ Ioo (0 : ℝ) 1) (part : Components U) :
    let k := lengthBand opened bounded part
    2 ≤ k ∧ 1 / (k : ℝ) ≤ volume.real part.val ∧
      (k = 2 ∨ volume.real part.val < 1 / ((k : ℝ) - 1)) := by
  classical
  let k := lengthBand opened bounded part
  obtain ⟨start, lower⟩ := Nat.find_spec (reachesBand opened bounded part.property)
  change 2 ≤ k at start
  refine ⟨start, lower, ?_⟩
  by_cases first : k = 2
  · exact Or.inl first
  · right
    change volume.real part.val < 1 / ((k : ℝ) - 1)
    have predecessor : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
    rw [← predecessor]
    exact lt_of_not_ge fun earlier =>
      Nat.find_min (reachesBand opened bounded part.property) (show k - 1 < k by omega)
        ⟨by omega, earlier⟩
abbrev FirstReciprocalLengthBand := @p075_l23

def sample (part : Components U) := (p072_l17_connected part.property).nonempty.choose

lemma sample_mem (part : Components U) : sample part ∈ part.val :=
  (p072_l17_connected part.property).nonempty.choose_spec

def comesBefore (opened : IsOpen U) (bounded : U ⊆ Ioo (0 : ℝ) 1) (first second : Components U) :=
  lengthBand opened bounded first < lengthBand opened bounded second ∨
    lengthBand opened bounded first = lengthBand opened bounded second ∧ sample first < sample second

private lemma orderedSamples {first second : Components U} (earlier : sample first < sample second) :
    ∀ a ∈ first.val, ∀ b ∈ second.val, a < b := by
  have distinct : first.val ≠ second.val := fun equal =>
    earlier.ne (congrArg sample (Subtype.ext equal))
  have disjoint := p068_l06 (p074_l35_apart first.property second.property distinct)
  intro a left b right
  have below : a < sample second := lt_of_not_ge fun above =>
    disjoint_left.mp disjoint
      ((p072_l17_connected first.property).2.Icc_subset (sample_mem first) left ⟨earlier.le, above⟩)
      (sample_mem second)
  exact lt_of_not_ge fun reverse => disjoint_left.mp disjoint left
    ((p072_l17_connected second.property).2.Icc_subset right (sample_mem second) ⟨reverse, below.le⟩)

theorem p075_l24 (opened : IsOpen U) (bounded : U ⊆ Ioo (0 : ℝ) 1) (first second : Components U) :
    comesBefore opened bounded first second ↔
      lengthBand opened bounded first < lengthBand opened bounded second ∨
        lengthBand opened bounded first = lengthBand opened bounded second ∧
        ∀ a ∈ first.val, ∀ b ∈ second.val, a < b :=
  or_congr Iff.rfl (and_congr Iff.rfl
    ⟨orderedSamples, fun earlier => earlier _ (sample_mem first) _ (sample_mem second)⟩)
abbrev WithinBandOrderIsLeftToRight := @p075_l24

theorem p075_l27 (opened : IsOpen U) (bounded : U ⊆ Ioo (0 : ℝ) 1) :
    ∃ rank : Components U → ℕ, Injective rank ∧
      ∀ first second, rank first < rank second ↔ comesBefore opened bounded first second := by
  let before := comesBefore opened bounded
  let earlier := fun part : Components U => {other | before other part}
  have finite : ∀ part, (earlier part).Finite := by
    intro part
    obtain ⟨start, _, _⟩ := p075_l23 opened bounded part
    have limit := (p075_l18 opened bounded (show 0 < lengthBand opened bounded part from
      lt_of_lt_of_le (by decide : 0 < 2) start)).1
    refine (limit.preimage (f := (Subtype.val : Components U → Set ℝ))
      Subtype.val_injective.injOn).subset ?_
    intro other previous
    obtain ⟨positive, lower, _⟩ := p075_l23 opened bounded other
    change comesBefore opened bounded other part at previous
    have le : lengthBand opened bounded other ≤ lengthBand opened bounded part :=
      previous.elim le_of_lt fun same => same.1.le
    exact ⟨other.property, (one_div_le_one_div_of_le
      (by exact_mod_cast (show 0 < lengthBand opened bounded other from
        lt_of_lt_of_le (by decide : 0 < 2) positive)) (Nat.cast_le.mpr le)).trans lower⟩
  let rank := fun part => (earlier part).ncard
  have strict : ∀ first second, before first second → rank first < rank second := by
    intro first second precedes
    refine ncard_lt_ncard ?_ (finite second)
    refine ⟨?_, fun reverse => ?_⟩
    · intro other prior
      change before other first at prior
      change before other second
      rcases prior with earlierBand | ⟨sameLeft, toLeft⟩ <;>
        rcases precedes with laterBand | ⟨sameRight, toRight⟩
      · exact Or.inl (earlierBand.trans laterBand)
      · exact Or.inl (earlierBand.trans_eq sameRight)
      · exact Or.inl (sameLeft.trans_lt laterBand)
      · exact Or.inr ⟨sameLeft.trans sameRight, toLeft.trans toRight⟩
    · have impossible : before first first := reverse precedes
      simp [before, comesBefore] at impossible
  have compare : ∀ first second, before first second ∨ first = second ∨ before second first := by
    intro first second
    have samples : sample first = sample second → first = second := by
      intro equal
      exact Subtype.ext ((componentAtMember first.property (sample_mem first)).trans
        (componentAtMember second.property (equal.symm ▸ sample_mem second)).symm)
    rcases lt_trichotomy (lengthBand opened bounded first) (lengthBand opened bounded second)
        with earlierBand | sameBand | laterBand
    · exact Or.inl (Or.inl earlierBand)
    · rcases lt_trichotomy (sample first) (sample second) with left | same | right
      · exact Or.inl (Or.inr ⟨sameBand, left⟩)
      · exact Or.inr (Or.inl (samples same))
      · exact Or.inr (Or.inr (Or.inr ⟨sameBand.symm, right⟩))
    · exact Or.inr (Or.inr (Or.inl laterBand))
  refine ⟨rank, ?_, fun first second => ⟨?_, strict first second⟩⟩
  · intro first second equal
    rcases compare first second with prior | same | later
    · exact ((strict _ _ prior).ne equal).elim
    · exact same
    · exact ((strict _ _ later).ne equal.symm).elim
  · intro less
    rcases compare first second with prior | same | later
    · exact prior
    · exact (less.ne (congrArg rank same)).elim
    · exact (lt_asymm less (strict _ _ later)).elim
abbrev FinitePredecessorRank := @p075_l27

theorem p075_l28 (opened : IsOpen U) (bounded : U ⊆ Ioo (0 : ℝ) 1)
    (infinite : (Components U).Infinite) :
    ∃ listing : ℕ ≃ Components U, ∀ i j, i < j ↔ comesBefore opened bounded (listing i) (listing j) := by
  obtain ⟨rank, injective, ordered⟩ := p075_l27 opened bounded
  letI : Infinite (Components U) := infinite.to_subtype
  letI : Infinite (range rank) := infinite_coe_iff.mpr (infinite_range_of_injective injective)
  let sorted := Nat.Subtype.orderIsoOfNat (range rank)
  let listing := sorted.toEquiv.trans (Equiv.ofInjective rank injective).symm
  refine ⟨listing, fun i j => ?_⟩
  rw [← ordered]
  change i < j ↔ rank ((Equiv.ofInjective rank injective).symm (sorted i)) <
    rank ((Equiv.ofInjective rank injective).symm (sorted j))
  rw [Equiv.apply_ofInjective_symm injective (sorted i),
    Equiv.apply_ofInjective_symm injective (sorted j)]
  exact sorted.strictMono.lt_iff_lt.symm
abbrev OrderedEnumerationOfInfiniteComponents := @p075_l28

end Copson.MetricSpaces.Chapter05
