import OSearcoid.MetricSpaces.Chapter04.OpenClosed
import OSearcoid.MetricSpaces.Chapter03.Questions
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.GDelta.Basic
import Mathlib.Data.Nat.Prime.Basic

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter04

open Set Metric Chapter01 Chapter02 Chapter03

variable {X : Type*} [MetricSpace X] {S : Set X}

theorem theorem_4_2_1 (S : Set X) :
    ((∀ x, PointDistance x S = 0) ↔ closure S = univ) ∧
    (closure S = univ ↔ ∀ U, IsOpen U → U.Nonempty → (U ∩ S).Nonempty) := by
  refine ⟨?_, dense_iff_closure_eq.symm.trans dense_iff_inter_open⟩
  simp only [theorem_3_6_10_i, eq_univ_iff_forall, mem_setOf_eq]
abbrev ZeroDistanceFullClosureAndOpenTests := @theorem_4_2_1

theorem definition_4_2_2 (S : Set X) : Dense S ↔ closure S = univ := dense_iff_closure_eq
abbrev DensityByFullClosure := @definition_4_2_2

theorem p075_l32 (X : Type*) [MetricSpace X] [IsEmpty X] (S : Set X) : Dense S :=
  fun x => isEmptyElim x
abbrev EmptyAmbientSpaceDensity := @p075_l32

theorem example_4_2_3 (X : Type*) [MetricSpace X] :
    Dense (univ : Set X) ∧ Dense rationalLine ∧ Dense rationalLineᶜ :=
  ⟨dense_univ, dense_iff_closure_eq.mpr example_3_6_3.1,
    dense_iff_closure_eq.mpr example_3_6_3.2.1⟩
abbrev WholeSpaceRationalsAndIrrationalsDense := @example_4_2_3

def rationalTuples (n : ℕ) : Set (Fin n → ℝ) := univ.pi (fun _ => rationalLine)

theorem example_4_2_4 (n : ℕ) [NeZero n] :
    Dense (WithLp.toLp 2 '' rationalTuples n : Set (Euclidean n)) := by
  have onto : Function.Surjective (@WithLp.toLp 2 (Fin n → ℝ)) := fun x => ⟨x.ofLp, rfl⟩
  exact onto.denseRange.dense_image (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))
    (dense_pi univ fun _ _ => (example_4_2_3 ℝ).2.1)
abbrev EuclideanRationalTuplesDense := example_4_2_4

theorem p076_l14 {n : ℕ} [NeZero n] (x : Euclidean n) {ε : ℝ} (positive : 0 < ε) :
    ∃ q ∈ rationalTuples n, (∀ i, |x i - q i| < ε / √(n : ℝ)) ∧
      dist x (WithLp.toLp 2 q) < ε := by
  have dimension : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_neZero n)
  have threshold : 0 < min ε (ε / √(n : ℝ)) :=
    lt_min positive (div_pos positive (Real.sqrt_pos.mpr dimension))
  obtain ⟨_, ⟨q, member, rfl⟩, near⟩ := (example_4_2_4 n).exists_dist_lt x threshold
  refine ⟨q, member, fun i => ?_, near.trans_le (min_le_left _ _)⟩
  rw [← Real.dist_eq]
  exact (PiLp.dist_apply_le x (WithLp.toLp 2 q) i).trans_lt (near.trans_le (min_le_right _ _))
abbrev SimultaneousRationalCoordinateControl := @p076_l14

theorem example_4_2_5_size : ¬ (univ : Set ℝ).Countable ∧ rationalLine.Countable ∧
    Dense rationalLine :=
  ⟨fun countable => by
    have void := exercise_3_12_interior countable
    rw [interior_univ] at void
    exact univ_nonempty.ne_empty void, countable_range _, (example_4_2_3 ℝ).2.1⟩
abbrev CountableDenseSubsetOfUncountableLine := example_4_2_5_size

def example_4_2_5_dyadics : Set ℝ :=
  {x | ∃ m : ℤ, ∃ n : ℕ, 0 < n ∧ x = (m : ℝ) / 2 ^ n}
abbrev DyadicRationals := example_4_2_5_dyadics

theorem example_4_2_5_dense : Dense DyadicRationals := by
  apply dense_iff_exists_between.mpr
  intro a b order
  obtain ⟨n, large⟩ := pow_unbounded_of_one_lt (1 / (b - a)) (show (1 : ℝ) < 2 by norm_num)
  have largeNext := large.trans (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2)
    (Nat.lt_succ_self n))
  have width := (div_lt_iff₀ (sub_pos.mpr order)).mp largeNext
  let scale := (2 : ℝ) ^ (n + 1)
  have positive : 0 < scale := by unfold scale; positivity
  let m : ℤ := ⌊a * scale⌋ + 1
  refine ⟨m / scale, ⟨m, n+1, Nat.succ_pos _, rfl⟩, (lt_div_iff₀ positive).mpr ?_,
    (div_lt_iff₀ positive).mpr ?_⟩
  · simpa [m] using Int.lt_floor_add_one (a * scale)
  change 1 < scale * (b - a) at width
  simp only [m, Int.cast_add, Int.cast_one]
  nlinarith [Int.floor_le (a * scale)]
abbrev BinaryFractionGridDense := example_4_2_5_dense

theorem example_4_2_5_strict : DyadicRationals ⊂ rationalLine := by
  constructor
  · rintro _ ⟨m, n, _, rfl⟩
    exact ⟨(m : ℚ) / 2 ^ n, by simp⟩
  intro contains
  obtain ⟨m, n, _, value⟩ := contains (show (1 : ℝ)/3 ∈ rationalLine from
    ⟨1/3, by norm_num⟩)
  have factors : (2 : ℤ) ^ n = 3 * m := by
    have realFactors : (2 : ℝ) ^ n = 3 * (m : ℝ) := by
      have cross := (div_eq_div_iff (by norm_num) (by positivity)).mp value
      linarith
    exact_mod_cast realFactors
  have divides : (3 : ℕ) ∣ 2 ^ n := by
    refine ⟨m.natAbs, ?_⟩
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs factors
  exact (by decide : ¬ (3 : ℕ) ∣ 2) ((by decide : Nat.Prime 3).dvd_of_dvd_pow divides)
abbrev OneThirdSeparatesDyadicsFromRationals := example_4_2_5_strict

theorem p076_l26 : ∃ T ⊂ DyadicRationals, Dense T := by
  refine ⟨DyadicRationals \ {0}, ⟨sdiff_subset, fun reverse => ?_⟩, ?_⟩
  · exact (reverse (show (0 : ℝ) ∈ DyadicRationals from ⟨0, 1, by decide, by simp⟩)).2 rfl
  apply dense_iff_exists_between.mpr
  intro a b order
  obtain ⟨x, member, left, right⟩ := example_4_2_5_dense.exists_between order
  by_cases zero : x = 0
  · obtain ⟨y, belongs, above, below⟩ := example_4_2_5_dense.exists_between right
    exact ⟨y, ⟨belongs, (zero ▸ above : 0 < y).ne'⟩, left.trans above, below⟩
  exact ⟨x, ⟨member, zero⟩, left, right⟩
abbrev SmallerDenseBinaryGrid := p076_l26

theorem exercise_4_2 (S : Set X) : interior S = ∅ ↔ Dense Sᶜ := by
  rw [dense_iff_closure_eq, ← theorem_3_6_9_i]
  simp
abbrev EmptyInteriorExactlyDenseComplement := @exercise_4_2

theorem exercise_4_16_definition (A : Set X) : Perfect A ↔ A = AccumulationPoints A := by
  rw [accumulation_eq_derivedSet]
  exact perfect_iff_eq_derivedSet
abbrev PerfectExactlyFixedByAccumulation := @exercise_4_16_definition

theorem exercise_4_16 (A : Set X) :
    A = AccumulationPoints A ↔ IsClosed A ∧ IsolatedPoints A = ∅ := by
  rw [definition_4_1_3_closed, (theorem_4_1_2 A).1, (theorem_4_1_2 A).2]
  have difference : IsolatedPoints A = A \ AccumulationPoints A := rfl
  rw [difference]
  simp only [Set.ext_iff, Set.subset_def, mem_sdiff, notMem_empty]; grind
abbrev PerfectExactlyClosedWithoutIsolatedPoints := @exercise_4_16

theorem exercise_4_17 (closed : IsClosed S) :
    S = IsolatedPoints S ∪ AccumulationPoints S ∧ Disjoint (IsolatedPoints S) (AccumulationPoints S) :=
  ⟨closed.closure_eq.symm.trans ((exercise_3_17 S).trans (union_comm _ _)),
    disjoint_left.mpr fun _ isolated limit => isolated.2 limit⟩
abbrev ClosedSetDisjointDecomposition := @exercise_4_17

theorem exercise_4_18 (X : Type*) [MetricSpace X] :
    ⋂₀ {S : Set X | Dense S} = IsolatedPoints (univ : Set X) := by
  ext x
  rw [mem_sInter, ← (example_4_1_8_singleton x).2]
  constructor
  · intro unavoidable
    by_contra notOpen
    have void : interior ({x} : Set X) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro y inside
      have equal : y = x := mem_singleton_iff.mp (interior_subset inside)
      subst y
      exact notOpen (interior_eq_iff_isOpen.mp
        (Subset.antisymm interior_subset (singleton_subset_iff.mpr inside)))
    exact unavoidable {x}ᶜ ((exercise_4_2 _).mp void) rfl
  intro singletonOpen T dense
  obtain ⟨y, equal, belongs⟩ := dense_iff_inter_open.mp dense _ singletonOpen ⟨x, rfl⟩
  exact (show y = x from equal) ▸ belongs
abbrev IsolatedPointsCommonToAllDenseSubsets := @exercise_4_18

abbrev exercise_4_19_definition (S : Set X) := IsNowhereDense S
abbrev NowhereDenseSubset := @exercise_4_19_definition

theorem exercise_4_19_a (thin : IsNowhereDense S) : Dense Sᶜ := by
  apply (exercise_4_2 _).mp
  exact eq_empty_of_subset_empty ((interior_mono subset_closure).trans_eq
    (show interior (closure S) = ∅ from thin))
abbrev NowhereDenseImpliesDenseComplement := @exercise_4_19_a

theorem p298_l51 (closed : IsClosed S) : IsNowhereDense S ↔ Dense Sᶜ := by
  change interior (closure S) = ∅ ↔ _
  rw [closed.closure_eq, exercise_4_2]
abbrev ClosedSetThinExactlyWhenComplementDense := @p298_l51

theorem exercise_4_19_b (closed : IsClosed S) (dense : Dense S) : IsNowhereDense Sᶜ := by
  have all : S = univ := closed.closure_eq.symm.trans dense.closure_eq
  change interior (closure Sᶜ) = ∅
  simp [all]
abbrev ClosedDenseSubsetHasNowhereDenseComplement := @exercise_4_19_b

theorem p298_l55 (closed : IsClosed S) : Dense S ↔ IsNowhereDense Sᶜ := by
  refine ⟨exercise_4_19_b closed, fun thin => ?_⟩
  simpa using exercise_4_19_a thin
abbrev ClosedSetDenseExactlyWhenComplementNowhereDense := @p298_l55

private theorem closedEscapingRange (f : ℕ → ℝ) (escapes : ∀ n, n ≤ f n) :
    IsClosed (range f) := by
  apply closure_subset_iff_isClosed.mp
  intro x limit
  obtain ⟨N, bound⟩ := exists_nat_gt x
  have finite : (range f ∩ Iio (N : ℝ)).Finite := by
    apply ((finite_lt_nat N).image f).subset
    rintro _ ⟨⟨n, rfl⟩, small⟩
    exact ⟨n, by exact_mod_cast (escapes n).trans_lt (show f n < N from small), rfl⟩
  have localized : x ∈ closure (range f ∩ Iio (N : ℝ)) := by
    refine mem_closure_iff.mpr fun U opened member => ?_
    obtain ⟨y, ⟨inside, below⟩, belongs⟩ := mem_closure_iff.mp limit _
      (opened.inter isOpen_Iio) ⟨member, bound⟩
    exact ⟨y, inside, belongs, below⟩
  exact (finite.isClosed.closure_eq.subset localized).1

private theorem closedCounting : IsClosed countingNumbers :=
  closedEscapingRange _ fun _ => by simp

theorem exercise_4_3 :
    ∃ A B : Set ℝ, IsClosed A ∧ IsClosed B ∧ Disjoint A B ∧ SetDistance A B = 0 := by
  let shifted (n : ℕ) := (n : ℝ) + 1 + 1 / (n + 2 : ℝ)
  have gap (n : ℕ) : 0 < (1 : ℝ) / (n + 2 : ℝ) := by positivity
  refine ⟨countingNumbers, range shifted, closedCounting,
    closedEscapingRange _ (fun n => by unfold shifted; linarith [gap n]), ?_, ?_⟩
  · apply disjoint_left.mpr
    rintro _ ⟨m, rfl⟩ ⟨n, equal⟩
    have short : (1 : ℝ) / (n + 2 : ℝ) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    unfold shifted at equal
    rcases le_or_gt m n with before | after
    · linarith [gap n, show (m : ℝ) ≤ n by exact_mod_cast before]
    linarith [show (n : ℝ) + 1 ≤ m by exact_mod_cast Nat.succ_le_of_lt after]
  let distance := SetDistance countingNumbers (range shifted)
  have upper (n : ℕ) : distance ≤ ENNReal.ofReal (1 / (n + 2 : ℝ)) := by
    refine (setDistance_le (A := countingNumbers) (B := range shifted)
      (show (n : ℝ) + 1 ∈ countingNumbers from ⟨n, rfl⟩)
      (mem_range_self n)).trans_eq ?_
    rw [edist_dist, Real.dist_eq, abs_sub_comm, show shifted n - (n + 1 : ℝ) =
      1 / (n + 2 : ℝ) by unfold shifted; ring, abs_of_pos (gap n)]
  have finite := ne_of_lt ((upper 0).trans_lt ENNReal.ofReal_lt_top)
  by_contra nonzero
  have positive : 0 < distance.toReal := ENNReal.toReal_pos nonzero finite
  obtain ⟨n, large⟩ := exists_nat_gt (1 / distance.toReal)
  have small := (ENNReal.le_ofReal_iff_toReal_le finite (gap n).le).mp (upper n)
  rw [le_div_iff₀ (by positivity)] at small
  rw [div_lt_iff₀ positive] at large
  nlinarith
abbrev DisjointClosedRealSetsApproachArbitrarilyClosely := exercise_4_3

theorem exercise_4_20 : IsNowhereDense countingNumbers := by
  change interior (closure countingNumbers) = ∅
  rw [closedCounting.closure_eq]
  exact exercise_3_12_interior (countable_range _)
abbrev CountingNumbersNowhereDense := exercise_4_20

theorem p298_l56 (dense : Dense S) (thin : IsNowhereDense S) : (univ : Set X) = ∅ := by
  change interior (closure S) = ∅ at thin
  rwa [dense.closure_eq, interior_univ] at thin
abbrev DenseAndThinForceEmptyUniverse := @p298_l56

theorem exercise_4_22 [Nonempty X] (dense : Dense S) : ¬ IsNowhereDense S :=
  fun thin => univ_nonempty.ne_empty (p298_l56 dense thin)
abbrev DenseSubsetCannotBeNowhereDense := @exercise_4_22

theorem exercise_4_21 : Dense rationalLine ∧ ¬ IsNowhereDense rationalLineᶜ :=
  ⟨(example_4_2_3 ℝ).2.1, exercise_4_22 (example_4_2_3 ℝ).2.2⟩
abbrev IrrationalsNotNowhereDense := exercise_4_21

end OSearcoid.MetricSpaces.Chapter04
