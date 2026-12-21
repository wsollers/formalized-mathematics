import Copson.MetricSpaces.Chapter04.Sequences
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.UniformSpace.HeineCantor

noncomputable section
open Set Metric Filter Topology
namespace Copson.MetricSpaces.Chapter06

section Interval
variable {a b ε : ℝ} {f : ℝ → ℝ}

def p077_l05 (f : ℝ → ℝ) (a b ε center radius : ℝ) : Prop :=
  0 < radius ∧ ∀ x ∈ Icc a b, x ∈ ball center radius → |f x - f center| < ε
abbrev GoodRadius := p077_l05

theorem p077_l07 (continuous : ContinuousOn f (Icc a b)) (positive : 0 < ε)
    {center : ℝ} (inside : center ∈ Icc a b) :
    ∃ radius, GoodRadius f a b ε center radius := by
  obtain ⟨radius, large, control⟩ := Metric.continuousOn_iff.mp continuous center inside ε positive
  exact ⟨radius, large, fun x member near => by
    simpa only [Real.dist_eq] using control x member (mem_ball.mp near)⟩
abbrev LocalIntervalControl := @p077_l07

theorem p077_l09 {center radius smaller : ℝ} (good : GoodRadius f a b ε center radius)
    (positive : 0 < smaller) (shrink : smaller < radius) :
    GoodRadius f a b ε center smaller :=
  ⟨positive, fun x member near => good.2 x member (ball_subset_ball shrink.le near)⟩
abbrev ShrinkGoodRadius := @p077_l09

theorem p077_l10 (continuous : ContinuousOn f (Icc a b)) (positive : 0 < ε)
    {center : ℝ} (inside : center ∈ Icc a b) :
    (ball center '' {r | GoodRadius f a b ε center r}).Infinite := by
  obtain ⟨radius, good⟩ := p077_l07 continuous positive inside
  have distinguish {small large : ℝ} (nonnegative : 0 ≤ small) (lt : small < large) :
      ball center small ≠ ball center large := by
    have distance : dist (center + small) center = small := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg nonnegative]
    intro same
    have member : center + small ∈ ball center small := by
      rw [same, mem_ball, distance]
      exact lt
    rw [mem_ball, distance] at member
    exact lt_irrefl small member
  refine infinite_of_injOn_mapsTo (f := ball center) ?_ ?_ (Ioo_infinite good.1)
  · intro r left s right same
    exact le_antisymm (le_of_not_gt fun lt => distinguish right.1.le lt same.symm)
      (le_of_not_gt fun lt => distinguish left.1.le lt same)
  · exact fun r within => ⟨r, p077_l09 good within.1 within.2, rfl⟩
abbrev InfinitelyManyControlIntervals := @p077_l10

def p077_l11 (f : ℝ → ℝ) (a b ε : ℝ) : Set (Set ℝ) :=
  {U | ∃ center ∈ Icc a b, ∃ r, GoodRadius f a b ε center r ∧ U = ball center r}
abbrev ControlIntervals := p077_l11

theorem p077_l12 (continuous : ContinuousOn f (Icc a b)) (positive : 0 < ε)
    (ordered : a ≤ b) :
    (ControlIntervals f a b ε).Infinite ∧ (∀ U ∈ ControlIntervals f a b ε, IsOpen U) ∧
      Icc a b ⊆ ⋃₀ ControlIntervals f a b ε := by
  refine ⟨(p077_l10 continuous positive (left_mem_Icc.mpr ordered)).mono ?_, ?_, ?_⟩
  · rintro _ ⟨r, good, rfl⟩
    exact ⟨a, left_mem_Icc.mpr ordered, r, good, rfl⟩
  · rintro _ ⟨_, _, _, _, rfl⟩
    exact isOpen_ball
  · intro x member
    obtain ⟨r, good⟩ := p077_l07 continuous positive member
    exact mem_sUnion.mpr ⟨ball x r, ⟨x, member, r, good, rfl⟩, mem_ball_self good.1⟩
abbrev InfiniteOpenControlCover := @p077_l12

theorem p077_l16 (continuous : ContinuousOn f (Icc a b)) (positive : 0 < ε)
    (ordered : a ≤ b) :
    ∃ chosen : Finset (ControlIntervals f a b ε), Icc a b ⊆ ⋃ i ∈ chosen, i.val := by
  obtain ⟨_, opened, covered⟩ := p077_l12 continuous positive ordered
  rw [sUnion_eq_iUnion] at covered
  exact isCompact_Icc.elim_finite_subcover _ (fun i => opened i i.property) covered
abbrev FiniteControlSubcover := @p077_l16

theorem p077_l20 (continuous : ContinuousOn f (Icc a b)) (positive : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist x y < δ → |f x - f y| < ε := by
  simpa only [Real.dist_eq] using Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous continuous) ε positive
abbrev IntervalUniformContinuity := @p077_l20

theorem p077_l25 {ι : Type*} [Infinite ι] (left right : ι → ℝ)
    (covered : Icc a b ⊆ ⋃ i, Ioo (left i) (right i)) :
    ∃ chosen : Finset ι, Icc a b ⊆ ⋃ i ∈ chosen, Ioo (left i) (right i) :=
  isCompact_Icc.elim_finite_subcover _ (fun _ => isOpen_Ioo) covered
abbrev IntervalHeineBorel := @p077_l25

theorem p077_l32 {A : Set ℝ} (infinite : A.Infinite) (inside : A ⊆ Icc a b) :
    ∃ point ∈ Icc a b, AccPt point (𝓟 A) :=
  infinite.exists_accPt_of_subset_isCompact isCompact_Icc inside
abbrev IntervalBolzanoWeierstrass := @p077_l32

end Interval

universe u
variable {X : Type u} [MetricSpace X] {ι : Type*}

def p078_l07 (family : ι → Set X) : Prop :=
  (∀ i, IsOpen (family i)) ∧ univ ⊆ ⋃ i, family i
abbrev OpenCover (family : ι → Set X) := p078_l07 family

def p078_l10 (family : ι → Set X) : Prop := OpenCover family ∧ (range family).Finite
abbrev FiniteOpenCover (family : ι → Set X) := p078_l10 family

def p078_l11 (family : ι → Set X) : Prop := OpenCover family ∧ (range family).Infinite
abbrev InfiniteOpenCover (family : ι → Set X) := p078_l11 family

abbrev p078_l12 (X : Type*) [MetricSpace X] := CompactSpace X
abbrev CompactMetricSpace := p078_l12

theorem p078_l13 : CompactSpace X ↔ ∀ {I : Type u} (family : I → Set X),
    OpenCover family → ∃ chosen : Finset I, univ ⊆ ⋃ i ∈ chosen, family i := by
  rw [← isCompact_univ_iff, isCompact_iff_finite_subcover]
  constructor
  · intro select I family cover
    exact select family cover.1 cover.2
  · intro select I family opened covered
    exact select family ⟨opened, covered⟩
abbrev HeineBorelProperty := @p078_l13

theorem p078_l15 [Finite X] : CompactSpace X :=
  isCompact_univ_iff.mp (finite_univ.isCompact)
abbrev FiniteMetricSpaceCompact := @p078_l15

theorem p078_l21 : CompactSpace X ↔ SeqCompactSpace X := compactSpace_iff_seqCompactSpace
abbrev CompactnessAgreesWithSequentialCompactness := @p078_l21

abbrev p078_l24 (A : Set X) := IsCompact A
abbrev CompactSubset (A : Set X) := p078_l24 A

theorem p078_l24_b (A : Set X) : CompactSubset A ↔ CompactSpace A :=
  isCompact_iff_compactSpace
abbrev CompactnessInSubspace := @p078_l24_b

def p078_l25 (A : Set X) := IsCompact (closure A)
abbrev RelativelyCompact (A : Set X) := p078_l25 A

theorem p078_l30 [CompactSpace X] {F : Set X} (closed : IsClosed F) : IsCompact F :=
  closed.isCompact
abbrev ClosedSubsetOfCompact := @p078_l30

theorem p078_l31 [CompactSpace X] {F : Set X} (closed : IsClosed F)
    {family : ι → Set F} (cover : OpenCover family) :
    ∃ ambient : ι → Set X, (∀ i, IsOpen (ambient i) ∧ Subtype.val ⁻¹' ambient i = family i) ∧
      univ ⊆ Fᶜ ∪ ⋃ i, ambient i ∧ ∃ chosen : Finset ι,
        univ ⊆ Fᶜ ∪ ⋃ i ∈ chosen, ambient i ∧ univ ⊆ ⋃ i ∈ chosen, family i := by
  choose ambient opened trace using fun i =>
    (isOpen_induced_iff (f := (Subtype.val : F → X))).mp (cover.1 i)
  have lifted : F ⊆ ⋃ i, ambient i := by
    intro x member
    obtain ⟨i, inside⟩ := mem_iUnion.mp (cover.2 (mem_univ (⟨x, member⟩ : F)))
    rw [← trace i] at inside
    exact mem_iUnion.mpr ⟨i, inside⟩
  have extend {U : Set X} (includes : F ⊆ U) : univ ⊆ Fᶜ ∪ U :=
    fun x _ => or_iff_not_imp_left.mpr fun outside => includes (not_not.mp outside)
  obtain ⟨chosen, covers⟩ := (p078_l30 closed).elim_finite_subcover ambient opened lifted
  refine ⟨ambient, fun i => ⟨opened i, trace i⟩, extend lifted, chosen, extend covers, ?_⟩
  intro x _
  obtain ⟨i, selected, inside⟩ := mem_iUnion₂.mp (covers x.property)
  exact mem_iUnion₂.mpr ⟨i, selected, by rw [← trace i]; exact inside⟩
abbrev LiftCoverAndRestrictSelection := @p078_l31

theorem p078_l36 {F : Set X} (closed : IsClosed F)
    {family : ι → Set F} (cover : InfiniteOpenCover family)
    {ambient : ι → Set X}
    (lifted : ∀ i, IsOpen (ambient i) ∧ Subtype.val ⁻¹' ambient i = family i) :
    (insert Fᶜ (range ambient)).Infinite ∧
      (∀ U ∈ insert Fᶜ (range ambient), IsOpen U) ∧ univ ⊆ ⋃₀ insert Fᶜ (range ambient) := by
  refine ⟨?_, ?_, ?_⟩
  · intro finite
    apply cover.2
    apply (finite.image (fun U => (Subtype.val : F → X) ⁻¹' U)).subset
    rintro _ ⟨i, rfl⟩
    exact ⟨ambient i, Or.inr ⟨i, rfl⟩, (lifted i).2⟩
  · rintro _ (rfl | ⟨i, rfl⟩)
    · exact closed.isOpen_compl
    · exact (lifted i).1
  · intro x _
    by_cases member : x ∈ F
    · obtain ⟨i, inside⟩ := mem_iUnion.mp (cover.1.2 (mem_univ (⟨x, member⟩ : F)))
      rw [← (lifted i).2] at inside
      exact mem_sUnion.mpr ⟨ambient i, Or.inr ⟨i, rfl⟩, inside⟩
    · exact mem_sUnion.mpr ⟨Fᶜ, mem_insert _ _, member⟩
abbrev InfiniteCoverAfterAddingComplement := @p078_l36

end Copson.MetricSpaces.Chapter06
