import Wilansky.TopologyForAnalysis.Chapter10.Stone

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter10
open Set Filter Topology Chapter02 Chapter03

private theorem accumulatesOfSelection {U : ℕ → Set ℝ} {x : ℝ} {points : ℕ → ℝ}
    (limit : Tendsto points atTop (𝓝 x)) (hit : ∀ᶠ n in atTop, points n ∈ U n) :
    FamilyAccumulation x U := by
  intro N near few
  obtain ⟨bound,upper⟩ := few.bddAbove
  obtain ⟨n,late,inside,member⟩ :=
    ((eventually_gt_atTop bound).and ((limit.eventually near).and hit)).exists
  exact late.not_ge (upper ⟨_,member,inside⟩)

def translated (n : ℕ) := Ioo (reciprocal n) (1 + reciprocal n)

theorem example_10_2_1_a {x : ℝ} (inside : x ∈ Icc (0 : ℝ) 1) :
    FamilyAccumulation x translated := by
  rcases inside.1.eq_or_lt with zero | positive
  · subst x
    apply accumulatesOfSelection (points := fun n => 2 * reciprocal n)
      (by simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul reciprocalLimit)
    filter_upwards [reciprocalLimit.eventually (gt_mem_nhds zero_lt_one)] with n small
    exact ⟨by linarith [reciprocalPositive n],by linarith⟩
  · apply accumulatesOfSelection (points := fun _ => x) tendsto_const_nhds
    filter_upwards [reciprocalLimit.eventually (gt_mem_nhds positive)] with n small
    exact ⟨small,by linarith [inside.2,reciprocalPositive n]⟩
abbrev TranslatedUnitIntervalsAccumulateAlongSegment := @example_10_2_1_a

theorem example_10_2_1_b : ¬ FamilyAccumulation (-1) translated := by
  intro accumulates
  apply accumulates (Ioo (-2) (-1/2)) (Ioo_mem_nhds (by norm_num) (by norm_num))
  apply (finite_empty (α := ℕ)).subset
  rintro n ⟨y,⟨left,_⟩,⟨_,right⟩⟩
  linarith [reciprocalPositive n]
abbrev TranslatedUnitIntervalsAvoidMinusOne := example_10_2_1_b

theorem example_10_2_1_seven :
    {n | (translated n ∩ Ioo (9/8 : ℝ) 2).Nonempty} = Iio 7 := by
  ext n
  have unit : reciprocal n ≤ 1 := by
    simpa [reciprocal] using reciprocalDecreases.antitone (Nat.zero_le n)
  have criterion : 9/8 < 1 + reciprocal n ↔ n < 7 := by
    rw [show (9/8 : ℝ) = 1 + reciprocal 7 by norm_num [reciprocal],
      add_lt_add_iff_left,reciprocalDecreases.lt_iff_gt]
  constructor
  · rintro ⟨y,⟨_,right⟩,⟨left,_⟩⟩
    exact criterion.mp (left.trans right)
  · intro below
    obtain ⟨y,left,right⟩ := exists_between (criterion.mpr below)
    exact ⟨y,⟨by linarith,right⟩,left,by linarith⟩
abbrev ExactlySevenTranslatedIntervalsHitTestWindow := example_10_2_1_seven

theorem example_10_2_1_c : ¬ FamilyAccumulation (5/4) translated := by
  intro accumulates
  have infinite := accumulates _ (Ioo_mem_nhds (show (9/8 : ℝ) < 5/4 by norm_num)
    (show (5/4 : ℝ) < 2 by norm_num))
  rw [example_10_2_1_seven] at infinite
  exact infinite (finite_Iio _)
abbrev TranslatedUnitIntervalsAvoidFiveQuarters := example_10_2_1_c

theorem p210_l27_a : ¬ LocallyFinite translated :=
  fun finite => (p210_l26 _).mp finite 0 (example_10_2_1_a ⟨le_rfl,zero_le_one⟩)
abbrev TranslatedUnitIntervalsNotLocallyFinite := p210_l27_a

theorem p210_l27_counterexample :
    LocallyFinite (fun x : ({0} : Set ℝ) => ({x.val} : Set ℝ)) := locallyFinite_of_finite _
abbrev FiniteSingletonFamilyIsLocallyFinite := p210_l27_counterexample

private theorem drifting {family : ℕ → Set ℝ} (offset : ℝ)
    (bound : ∀ n, ∀ y ∈ family n, (n : ℝ) ≤ y + offset) : LocallyFinite family := by
  intro x
  obtain ⟨index,large⟩ := exists_nat_gt (x + 1 + offset)
  refine ⟨Iio (x+1),gt_mem_nhds (lt_add_one _),(finite_Iio index).subset ?_⟩
  rintro n ⟨y,member,inside⟩
  have below : (n : ℝ) < index := by
    change y < x+1 at inside
    linarith [bound n y member]
  exact_mod_cast below

theorem example_10_2_3 : LocallyFinite (fun n : ℕ => Icc (n+1 : ℝ) (n+3)) :=
  drifting 0 (by intro n y member; linarith [member.1])
abbrev IntegerClosedIntervalsLocallyFinite := example_10_2_3

theorem example_10_2_3_bound (x : ℝ) : ∃ a b : ℝ, x ∈ Ioo a b ∧
    ∃ m : ℤ, ∀ n : ℕ, (Icc (n+1 : ℝ) (n+3) ∩ Ioo a b).Nonempty →
      (n : ℤ) ∈ ({m,m+1,m+2} : Set ℤ) := by
  let k := ⌊x⌋
  refine ⟨(k : ℝ)-1/2,k+1,⟨by linarith [show (k:ℝ) ≤ x from Int.floor_le x],
    Int.lt_floor_add_one _⟩,k-3,?_⟩
  rintro n ⟨y,⟨lower,upper⟩,⟨left,right⟩⟩
  have low : k < (n : ℤ) + 4 := by exact_mod_cast (show (k:ℝ) < n+4 by linarith)
  have high : (n : ℤ) < k := by exact_mod_cast (show (n:ℝ) < k by linarith)
  simp only [mem_insert_iff,mem_singleton_iff]
  omega
abbrev ThreePossibleStartsNearEachPoint := example_10_2_3_bound

theorem problem_10_2_2 : LocallyFinite (fun n : ℕ => Ioo (n+1 : ℝ) (n+6)) :=
  drifting 0 (by intro n y member; linarith [member.1])
abbrev IntegerOpenIntervalsOfLengthFive := problem_10_2_2

theorem problem_10_2_3 : ¬ LocallyFinite
    (Subtype.val : (range fun p : ℤ × ℤ => Ioo (p.1 : ℝ) (p.2 : ℝ)) → Set ℝ) := by
  intro finite
  let intervals := fun p : ℤ × ℤ => Ioo (p.1 : ℝ) (p.2 : ℝ)
  let test := fun n : ℕ => (⟨_,mem_range_self (f := intervals) (-1,(n : ℤ)+1)⟩ : range intervals)
  have equal (n) : (test n).val = Ioo (-1 : ℝ) (n+1) := by simp [test,intervals]
  have distinct : Function.Injective test := by
    intro i j same
    have eq := congrArg Subtype.val same
    rw [equal,equal] at eq
    have compare {m n : ℕ} (sub : Ioo (-1 : ℝ) (m+1) ⊆ Ioo (-1 : ℝ) (n+1)) : m ≤ n := by
      have := ((Ioo_subset_Ioo_iff (by linarith [Nat.cast_nonneg (α := ℝ) m])).mp sub).2
      exact_mod_cast (le_of_add_le_add_right this)
    exact le_antisymm (compare eq.le) (compare eq.ge)
  apply infinite_range_of_injective distinct
  apply (finite.point_finite 0).subset
  rintro _ ⟨n,rfl⟩
  change (0 : ℝ) ∈ (test n).val
  rw [equal]; exact ⟨by norm_num,by positivity⟩
abbrev IntegerEndpointFamilyNotLocallyFinite := problem_10_2_3

def shrinkingInterval (n : ℕ) := Ioo (reciprocal n) (2 * reciprocal n)

theorem problem_10_2_4_a : ¬ LocallyFinite shrinkingInterval := by
  intro finite
  apply (p210_l26 _).mp finite 0
  apply accumulatesOfSelection (points := fun n => 3/2 * reciprocal n)
    (by simpa using (tendsto_const_nhds (x := (3/2 : ℝ))).mul reciprocalLimit)
  exact .of_forall fun n => ⟨by linarith [reciprocalPositive n],by linarith [reciprocalPositive n]⟩
abbrev ShrinkingIntervalsAccumulateInLine := problem_10_2_4_a

theorem problem_10_2_4_b : LocallyFinite
    (fun n => (Subtype.val : Ioi (0 : ℝ) → ℝ) ⁻¹' shrinkingInterval n) := by
  intro x
  obtain ⟨N,small⟩ := smallReciprocal (show 0 < x.val / 4 from div_pos x.property (by norm_num))
  refine ⟨_,continuous_subtype_val.continuousAt
    (lt_mem_nhds (half_lt_self (show 0 < x.val from x.property))),(finite_Iio N).subset ?_⟩
  rintro n ⟨y,member,near⟩
  change x.val / 2 < y.val at near
  change y.val ∈ Ioo _ _ at member
  change n < N
  exact lt_of_not_ge fun later => by linarith [member.2,reciprocalDecreases.antitone later]
abbrev ShrinkingIntervalsLocallyFiniteOnPositiveRay := problem_10_2_4_b

def integerLayer (n k : ℕ) := Ioo (k+1 - reciprocal n) (k+1 + reciprocal n)

theorem example_10_2_5_layer (n : ℕ) : LocallyFinite (integerLayer n) :=
  drifting (reciprocal n) (by intro k y hit; linarith [hit.1])
abbrev FixedWidthIntegerLayerLocallyFinite := example_10_2_5_layer

theorem example_10_2_5_sigma : SigmaLocallyFinite (⋃ n, range (integerLayer n)) :=
  ⟨_,rfl,fun n => (example_10_2_5_layer n).on_range⟩
abbrev ReciprocalWidthIntegerLayersSigmaLocallyFinite := example_10_2_5_sigma

-- The point 1 is used in place of 0 because of Errata Wilansky-067.
theorem example_10_2_5_not : ¬ LocallyFinite
    (Subtype.val : (⋃ n, range (integerLayer n)) → Set ℝ) := by
  intro finite
  let test := fun n => (⟨integerLayer n 0,mem_iUnion.mpr ⟨n,mem_range_self _⟩⟩ :
    ↥(⋃ n, range (integerLayer n)))
  have distinct : Function.Injective test := by
    intro i j same
    have compare {m n} (inside : integerLayer m 0 ⊆ integerLayer n 0) :
        reciprocal m ≤ reciprocal n := by
      have := ((Ioo_subset_Ioo_iff (by linarith [reciprocalPositive m])).mp inside).2
      exact le_of_add_le_add_left this
    have eq : integerLayer i 0 = integerLayer j 0 := congrArg Subtype.val same
    exact reciprocalDecreases.injective (le_antisymm (compare eq.le) (compare eq.ge))
  apply infinite_range_of_injective distinct
  apply (finite.point_finite 1).subset
  rintro _ ⟨n,rfl⟩
  change (1 : ℝ) ∈ integerLayer n 0
  simp [integerLayer,reciprocalPositive]
abbrev WidthLayersAccumulateAtOne := example_10_2_5_not

theorem example_10_2_5_counterexample :
    ¬ FamilyAccumulation 0 (Subtype.val : (⋃ n, range (integerLayer n)) → Set ℝ) := by
  intro accumulates
  let first : ↥(⋃ n, range (integerLayer n)) :=
    ⟨integerLayer 0 0,mem_iUnion.mpr ⟨0,mem_range_self _⟩⟩
  apply accumulates (Iio (1/2)) (gt_mem_nhds (by norm_num))
  apply (finite_singleton first).subset
  rintro ⟨U,member⟩ ⟨y,hit,small⟩
  obtain ⟨n,k,rfl⟩ := mem_iUnion.mp member
  change y ∈ integerLayer n k at hit
  change y < 1/2 at small
  have unit : reciprocal n ≤ 1 := by
    simpa [reciprocal] using reciprocalDecreases.antitone (Nat.zero_le n)
  have center : k = 0 := by
    by_contra nonzero
    have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr nonzero
    linarith [hit.1]
  subst k
  have width : n = 0 := by
    by_contra nonzero
    have half := reciprocalDecreases.antitone (Nat.one_le_iff_ne_zero.mpr nonzero)
    linarith [hit.1,show reciprocal 1 = 1/2 by norm_num [reciprocal]]
  subst n
  rfl
abbrev PositiveIntegerLayersDoNotAccumulateAtZero := example_10_2_5_counterexample

end Wilansky.TopologyForAnalysis.Chapter10
