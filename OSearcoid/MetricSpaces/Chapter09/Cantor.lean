import OSearcoid.MetricSpaces.Chapter09.Uniform
import OSearcoid.MetricSpaces.Chapter03.Digits
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Data.Fintype.EquivFin

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter09

open Set Metric Filter Function Chapter02 Chapter06
open scoped Topology

theorem commonRadius {ι : Type*} {indices : Set ι} (finite : indices.Finite)
    {P : ι → ℝ → Prop} (each : ∀ i ∈ indices, ∃ r > 0, ∀ d < r, P i d) :
    ∃ r > 0, ∀ i ∈ indices, ∀ d < r, P i d := by
  classical
  induction indices, finite using Set.Finite.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert i indices _ _ previous =>
    obtain ⟨s, firstPositive, first⟩ := each i (mem_insert _ _)
    obtain ⟨t, restPositive, rest⟩ := previous fun j member => each j (mem_insert_of_mem _ member)
    refine ⟨min s t, lt_min firstPositive restPositive, ?_⟩
    rintro j (rfl | member) d small
    · exact first d (lt_min_iff.mp small).1
    exact rest j member d (lt_min_iff.mp small).2

variable {X : Type*} [MetricSpace X]

theorem p170_l06 {S : Set ℝ} (inside : S ⊆ cantorSet) {f : S → X}
    (uniform : UniformContinuous f) : TotallyBounded S ∧ TotallyBounded (range f) := by
  have total := isCompact_cantorSet.totallyBounded.subset inside
  have internal : TotallyBounded (univ : Set S) := by
    rw [← totallyBounded_image_iff isometry_subtype_coe.isUniformInducing]
    simpa using total
  exact ⟨total, by simpa using internal.image uniform⟩
abbrev CantorSubsetsAndTheirUniformImagesAreTotallyBounded := @p170_l06

structure Nets (X : Type*) [MetricSpace X] where
  centers : ℕ → Set X
  finite : ∀ n, (centers n).Finite
  covers : ∀ n (x : X), ∃ c ∈ centers n, dist x c < reciprocal n

theorem p170_l15 (total : TotallyBounded (univ : Set X)) : Nonempty (Nets X) := by
  choose centers finite covers using fun n =>
    Metric.totallyBounded_iff.mp total (reciprocal n) (reciprocalBounds n).1
  refine ⟨⟨centers, finite, fun n x => ?_⟩⟩
  obtain ⟨center, inNet, near⟩ := mem_iUnion₂.mp (covers n (mem_univ x))
  exact ⟨center, inNet, mem_ball.mp near⟩
abbrev AFiniteReciprocalNetAtEveryLevel := @p170_l15

theorem p170_l17 (nets : Nets X) :
    (⋃ n, (fun c => ball c (reciprocal n)) '' nets.centers n).Countable :=
  countable_iUnion fun n => ((nets.finite n).image _).countable
abbrev TheUnionOfAllNetBallFamiliesIsCountable := @p170_l17

def blockLength (nets : Nets X) (n : ℕ) :=
  letI := (nets.finite n).fintype
  Fintype.card (nets.centers n)

def netLabel (nets : Nets X) (n : ℕ) : nets.centers n ≃ Fin (blockLength nets n) :=
  letI := (nets.finite n).fintype
  Fintype.equivFin _

def blockStart (nets : Nets X) (n : ℕ) := ∑ m ∈ Finset.range n, blockLength nets m
def position (nets : Nets X) (n : ℕ) (c : nets.centers n) :=
  blockStart nets n + (netLabel nets n c).val

theorem blockStep (nets : Nets X) (n : ℕ) :
    blockStart nets (n+1) = blockStart nets n + blockLength nets n :=
  Finset.sum_range_succ _ _

theorem blockOrder (nets : Nets X) : Monotone (blockStart nets) :=
  monotone_nat_of_le_succ fun n => by rw [blockStep]; omega

theorem positionBound (nets : Nets X) (n : ℕ) (c : nets.centers n) :
    position nets n c < blockStart nets (n+1) := by
  rw [blockStep, position]
  exact Nat.add_lt_add_left (netLabel nets n c).isLt _

theorem earlierPosition (nets : Nets X) {n m : ℕ} (order : n < m)
    (c : nets.centers n) (d : nets.centers m) : position nets n c < position nets m d :=
  (positionBound nets n c).trans_le ((blockOrder nets order).trans (Nat.le_add_right _ _))

def listedBall (nets : Nets X) (i : ℕ) : Set X :=
  {x | ∃ n, ∃ c : nets.centers n, position nets n c = i ∧ x ∈ ball c.val (reciprocal n)}

theorem readBall (nets : Nets X) (n : ℕ) (c : nets.centers n) :
    listedBall nets (position nets n c) = ball c.val (reciprocal n) := by
  ext x
  constructor
  · rintro ⟨m, d, same, inside⟩
    rcases lt_trichotomy m n with before | equal | after
    · exact ((earlierPosition nets before d c).ne same).elim
    · subst m
      have aligned := (netLabel nets n).injective
        (Fin.ext (Nat.add_left_cancel (show blockStart nets n + (netLabel nets n d).val =
          blockStart nets n + (netLabel nets n c).val from same)))
      rwa [← aligned]
    exact ((earlierPosition nets after c d).ne same.symm).elim
  exact fun inside => ⟨n, c, rfl, inside⟩

theorem p170_l18 [Nonempty X] (nets : Nets X) (i : ℕ) :
    ∃ n, ∃ c : nets.centers n, position nets n c = i ∧
      listedBall nets i = ball c.val (reciprocal n) := by
  classical
  have enough (n : ℕ) : n ≤ blockStart nets n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n earlier =>
      obtain ⟨c, member, _⟩ := nets.covers n (Classical.arbitrary X)
      have size := (netLabel nets n ⟨c, member⟩).isLt
      rw [blockStep]
      omega
  have existsBlock : ∃ n, i < blockStart nets (n+1) := ⟨i, enough (i+1)⟩
  let n := Nat.find existsBlock
  have last : i < blockStart nets (n+1) := Nat.find_spec existsBlock
  have first : blockStart nets n ≤ i := by
    by_contra! after
    have nonzero : n ≠ 0 := by
      intro zero
      rw [zero] at after
      simp [blockStart] at after
    exact Nat.find_min existsBlock (show n-1 < n by omega)
      (by rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero nonzero)])
  rw [blockStep] at last
  let index : Fin (blockLength nets n) := ⟨i-blockStart nets n, by omega⟩
  let c := (netLabel nets n).symm index
  have aligned : position nets n c = i := by
    simp only [position, c, Equiv.apply_symm_apply, index]
    omega
  exact ⟨n, c, aligned, aligned ▸ readBall nets n c⟩
abbrev ConcatenatingTheFiniteCoversLeavesNoMissingIndices := @p170_l18

theorem p170_l19 [Nonempty X] (nets : Nets X) :
    Tendsto (fun i => diam (listedBall nets i)) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε positive
  obtain ⟨n, tail⟩ := eventually_atTop.mp
    (example_6_1_7.eventually (gt_mem_nhds (half_pos positive)))
  refine ⟨blockStart nets n, fun i late => ?_⟩
  obtain ⟨m, c, index, value⟩ := p170_l18 nets i
  have order : n ≤ m := by
    by_contra! earlier
    exact ((positionBound nets m c).trans_le (blockOrder nets earlier)).not_ge (late.trans_eq index.symm)
  rw [value, Real.dist_eq, sub_zero, abs_of_nonneg diam_nonneg]
  exact (diam_ball (reciprocalBounds m).1.le).trans_lt (by linarith [tail m order])
abbrev EnumeratedCoverDiametersVanish := @p170_l19

open Classical in
def codeDigit (nets : Nets X) (x : X) (i : ℕ) : Fin 3 :=
  if x ∈ listedBall nets i then 2 else 0

theorem allowedDigit (nets : Nets X) (x : X) (i : ℕ) : codeDigit nets x i ≠ 1 := by
  unfold codeDigit
  split <;> decide

def p170_l20 (nets : Nets X) (x : X) : cantorSet :=
  ⟨Real.ofDigits (codeDigit nets x), ofDigits_zero_two_sequence_mem_cantorSet (allowedDigit nets x)⟩
abbrev CantorCodeOfBallMembership := @p170_l20

theorem p170_l22 (nets : Nets X) (x : X) : {i | codeDigit nets x i = 2}.Infinite := by
  choose center member near using fun n => nets.covers n x
  let selected (n : ℕ) : nets.centers n := ⟨center n, member n⟩
  have increasing : StrictMono (fun n => position nets n (selected n)) :=
    fun _ _ order => earlierPosition nets order _ _
  apply (infinite_range_of_injective increasing.injective).mono
  rintro _ ⟨n, rfl⟩
  change codeDigit nets x (position nets n (selected n)) = 2
  simp [codeDigit, readBall, selected, mem_ball, near n]
abbrev EveryPointHasInfinitelyManyNonzeroTernaryDigits := @p170_l22

theorem p170_l28 (nets : Nets X) (n : ℕ) {x y : X}
    (agree : ∀ i < blockStart nets (n+1), codeDigit nets x i = codeDigit nets y i) :
    dist x y < 2 * reciprocal n := by
  obtain ⟨c, member, near⟩ := nets.covers n x
  have equal := agree _ (positionBound nets n ⟨c, member⟩)
  have other : dist y c < reciprocal n := by
    by_contra outside
    simp [codeDigit, readBall, mem_ball, near, outside] at equal
  linarith [dist_triangle_right x y c]
abbrev MatchingOneFiniteBlockBoundsTheDecodedDistance := @p170_l28

theorem p170_l31 {a b : ℕ → Fin 3} (first : ∀ i, a i ≠ 1) (second : ∀ i, b i ≠ 1)
    (k : ℕ) (near : dist (Real.ofDigits a) (Real.ofDigits b) < 1 / 3^k) :
    ∀ i < k, a i = b i := by
  induction k generalizing a b with
  | zero => simp
  | succ k earlier =>
    let left := fun i => a (i+1)
    let right := fun i => b (i+1)
    have step (d : ℕ → Fin 3) : Real.ofDigits d =
        ((d 0).val + Real.ofDigits (fun i => d (i+1)))/3 := by
      simpa using Chapter03.headValue d
    rw [Real.dist_eq, step a, step b, pow_succ, ← div_div, ← sub_div, abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<3), div_lt_div_iff_of_pos_right (by norm_num)] at near
    have small : (1:ℝ)/3^k ≤ 1 := div_le_self zero_le_one (one_le_pow₀ (by norm_num))
    have estimate := abs_lt.mp (near.trans_le small)
    have equal : a 0 = b 0 := by
      have leftBound : a 0 = 0 ∨ a 0 = 2 := by have := first 0; omega
      have rightBound : b 0 = 0 ∨ b 0 = 2 := by have := second 0; omega
      change -1 < (a 0).val + Real.ofDigits left - ((b 0).val + Real.ofDigits right) ∧
        (a 0).val + Real.ofDigits left - ((b 0).val + Real.ofDigits right) < 1 at estimate
      rcases leftBound with leftDigit | leftDigit <;> rcases rightBound with rightDigit | rightDigit <;>
        norm_num [leftDigit, rightDigit] at estimate ⊢ <;>
        linarith [Real.ofDigits_nonneg left, Real.ofDigits_le_one left,
          Real.ofDigits_nonneg right, Real.ofDigits_le_one right]
    rw [equal, add_sub_add_left_eq_sub] at near
    rintro (_ | i) bound
    · exact equal
    exact earlier (a := left) (b := right) (fun j => first (j+1)) (fun j => second (j+1))
      (by rwa [Real.dist_eq]) i (Nat.lt_of_succ_lt_succ bound)
abbrev TriadicClosenessDeterminesTheEntireInitialDigitBlock := @p170_l31

def encodePoint (nets : Nets X) (x : X) := (p170_l20 nets x).val

theorem decodeModulus (nets : Nets X) {ε : ℝ} (positive : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, dist (encodePoint nets x) (encodePoint nets y) < δ → dist x y < ε := by
  obtain ⟨n, small⟩ := (example_6_1_7.eventually (gt_mem_nhds (half_pos positive))).exists
  refine ⟨1/3^(blockStart nets (n+1)), by positivity, fun x y near => ?_⟩
  exact (p170_l28 nets n (p170_l31 (allowedDigit nets x) (allowedDigit nets y) _ near)).trans
    (by linarith)

theorem p170_l24 (nets : Nets X) : Injective (encodePoint nets) := by
  intro x y equal
  by_contra different
  obtain ⟨δ, positive, controls⟩ := decodeModulus nets (dist_pos.mpr different)
  exact lt_irrefl _ (controls x y (by simpa [equal] using positive))
abbrev FiniteNetCantorEncodingIsInjective := @p170_l24

theorem theorem_9_3_1 [Nonempty X] :
    TotallyBounded (univ : Set X) ↔ ∃ S : Set ℝ, S ⊆ cantorSet ∧
      ∃ f : S → X, Bijective f ∧ UniformContinuous f := by
  constructor
  · intro total
    obtain ⟨nets⟩ := p170_l15 total
    let pairing := Equiv.ofInjective (encodePoint nets) (p170_l24 nets)
    refine ⟨range (encodePoint nets), range_subset_iff.mpr fun x => (p170_l20 nets x).property,
      pairing.symm, pairing.symm.bijective, Metric.uniformContinuous_iff.mpr ?_⟩
    intro ε positive
    obtain ⟨δ, above, controls⟩ := decodeModulus nets positive
    refine ⟨δ, above, ?_⟩
    intro a b near
    obtain ⟨x, rfl⟩ := pairing.surjective a
    obtain ⟨y, rfl⟩ := pairing.surjective b
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact controls x y near
  rintro ⟨S, inside, f, bijective, uniform⟩
  rw [← bijective.2.range_eq]
  exact (p170_l06 inside uniform).2
abbrev TotalBoundednessByUniformBijectionsFromCantorSubsets := @theorem_9_3_1

theorem p170_l39 : ball () (reciprocal 0) = ball () (reciprocal 1) ∧
    reciprocal 0 ≠ reciprocal 1 := by
  constructor
  · ext x
    simp [mem_ball, reciprocal]
  norm_num [reciprocal]
abbrev DifferentCoverLevelsMayRepeatTheSameBall := p170_l39

theorem p171_l03 (total : TotallyBounded (univ : Set X)) : Nonempty (X ↪ ℝ) := by
  obtain ⟨nets⟩ := p170_l15 total
  exact ⟨⟨_, p170_l24 nets⟩⟩
abbrev TotallyBoundedSpacesHaveAtMostContinuumCardinality := @p171_l03

end OSearcoid.MetricSpaces.Chapter09
