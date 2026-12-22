import Vasudeva.MetricSpaces.Chapter02.Diameter
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.CountablyCompact

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter05
open Set Filter Metric Bornology Topology Chapter02
universe u
variable {X : Type u} [MetricSpace X]

theorem p177_l03 (a b : ℝ) : IsSeqCompact (Icc a b) := isCompact_Icc.isSeqCompact
abbrev ClosedIntervalSubsequences := p177_l03

theorem p177_l05 :
    (∀ n : ℕ, (n : ℝ) + 1 ∈ Ici 0) ∧
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x : ℝ,
      ¬Tendsto (fun n => (φ n : ℝ) + 1) atTop (𝓝 x) := by
  refine ⟨fun n => by exact mem_Ici.mpr (by positivity), fun φ increasing x limit => ?_⟩
  have diverges : Tendsto (fun n => (φ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp increasing.tendsto_atTop
  obtain ⟨n, above, below⟩ := ((diverges.eventually (eventually_ge_atTop x)).and
    (limit.eventually (gt_mem_nhds (show x < x + 1 by linarith)))).exists
  change x ≤ (φ n : ℝ) at above
  change (φ n : ℝ) + 1 < x + 1 at below
  linarith
abbrev IntegersEscapePositiveRay := p177_l05

theorem p177_l07 :
    (∀ n, stepRadius n ∈ Ioc 0 1) ∧
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x ∈ Ioc (0 : ℝ) 1,
      ¬Tendsto (stepRadius ∘ φ) atTop (𝓝 x) := by
  refine ⟨fun n => ⟨radiusPositive n, (radiusAntitone (Nat.zero_le n)).trans
    (by simp [stepRadius])⟩, fun φ increasing x inside limit => ?_⟩
  exact inside.1.ne' (tendsto_nhds_unique limit (radiusLimit.comp increasing.tendsto_atTop))
abbrev ReciprocalsEscapeHalfOpenInterval := p177_l07

theorem p177_l08 {S : Set ℝ} (closed : IsClosed S) (bounded : IsBounded S) :
    IsSeqCompact S :=
  (isCompact_of_isClosed_isBounded closed bounded).isSeqCompact
abbrev ClosedBoundedRealSubsequences := @p177_l08

theorem p177_l14 [ProperSpace X] {S : Set X} (closed : IsClosed S) (bounded : IsBounded S)
    {ι : Type*} (U : ι → Set X) (opened : ∀ i, IsOpen (U i)) (covers : S ⊆ ⋃ i, U i) :
    ∃ indices : Finset ι, S ⊆ ⋃ i ∈ indices, U i :=
  (isCompact_of_isClosed_isBounded closed bounded).elim_finite_subcover U opened covers
abbrev RealAndEuclideanHeineBorel := @p177_l14

theorem p177_l29 (n : ℕ) :
    LocallyCompactSpace (EuclideanSpace ℝ (Fin (n+1))) ∧
      ¬CompactSpace (EuclideanSpace ℝ (Fin (n+1))) :=
  ⟨inferInstance, fun compact => NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin (n+1)))
    (isCompact_univ_iff.mpr compact).isBounded⟩
abbrev PositiveDimensionLocallyNotGloballyCompact := p177_l29

theorem p178_l02 {ι : Type*} (S : Set X) (U : ι → Set X) :
    S ⊆ ⋃ i, U i ↔ ∀ x ∈ S, ∃ i, x ∈ U i := by simp [Set.subset_def]
abbrev CoverByMembership := @p178_l02

theorem definition_5_1_1 (X : Type u) [MetricSpace X] :
    CompactSpace X ↔ ∀ {ι : Type u} (U : ι → Set X), (∀ i, IsOpen (U i)) →
      univ ⊆ ⋃ i, U i → ∃ indices : Finset ι, univ ⊆ ⋃ i ∈ indices, U i :=
  isCompact_univ_iff.symm.trans isCompact_iff_finite_subcover
abbrev FiniteOpenSubcovers := @definition_5_1_1

theorem p178_l15 (S : Set X) : IsCompact S ↔ CompactSpace S :=
  isCompact_iff_compactSpace
abbrev CompactInducedSpace := @p178_l15

theorem p178_l20 {ι : Type*} (U : ι → Set X) :
    ((∀ i, IsOpen (U i)) ∧ univ ⊆ ⋃ i, U i) ↔
      (∀ i, IsClosed (U i)ᶜ) ∧ (⋂ i, (U i)ᶜ) = ∅ := by
  simp [← compl_iUnion, univ_subset_iff]
abbrev ComplementCoverDuality := @p178_l20

def definition_5_1_3 {ι : Type*} (F : ι → Set X) :=
  ∀ indices : Finset ι, (⋂ i ∈ indices, F i).Nonempty
abbrev FiniteIntersectionProperty := @definition_5_1_3

theorem proposition_5_1_4 (X : Type u) [MetricSpace X] :
    (CompactSpace X ↔ ∀ {ι : Type u} (F : ι → Set X), (∀ i, IsClosed (F i)) →
      (⋂ i, F i) = ∅ → ∃ indices : Finset ι, (⋂ i ∈ indices, F i) = ∅) ∧
    (CompactSpace X ↔ ∀ {ι : Type u} (F : ι → Set X), (∀ i, IsClosed (F i)) →
      definition_5_1_3 F → (⋂ i, F i).Nonempty) := by
  have finiteTest := (isCompact_univ_iff (X := X)).symm.trans isCompact_iff_finite_subfamily_closed
  simp only [univ_inter] at finiteTest
  refine ⟨finiteTest, finiteTest.trans ⟨?_, ?_⟩⟩
  · intro test ι F closed finite
    apply nonempty_iff_ne_empty.mpr
    intro empty
    obtain ⟨indices, fails⟩ := test F closed empty
    exact (finite indices).ne_empty fails
  · intro test ι F closed empty
    by_contra! noWitness
    exact (test F closed noWitness).ne_empty empty
abbrev CompactClosedIntersectionTests := @proposition_5_1_4

theorem theorem_5_1_5 {S : Set X} (compact : IsCompact S) : IsClosed S ∧ IsBounded S :=
  ⟨compact.isClosed, compact.isBounded⟩
abbrev CompactImpliesClosedAndBounded := @theorem_5_1_5

def FailsFiniteSubcover {ι : Type*} (S : Set X) (U : ι → Set X) :=
  (∀ i, IsOpen (U i)) ∧ S ⊆ ⋃ i, U i ∧ ∀ indices : Finset ι, ¬ S ⊆ ⋃ i ∈ indices, U i

lemma FailsFiniteSubcover.notCompact {ι : Type*} {S : Set X} {U : ι → Set X}
    (failure : FailsFiniteSubcover S U) : ¬IsCompact S := by
  intro compact
  obtain ⟨indices, covers⟩ := compact.elim_finite_subcover U failure.1 failure.2.1
  exact failure.2.2 indices covers

private lemma increasingCoverFails {S : Set X} {U : ℕ → Set X} (opened : ∀ i, IsOpen (U i))
    (increasing : Monotone U) (covers : ∀ x ∈ S, ∃ i, x ∈ U i)
    (misses : ∀ n, ∃ x ∈ S, x ∉ U n) : FailsFiniteSubcover S U := by
  refine ⟨opened, (p178_l02 S U).mpr covers, fun indices finite => ?_⟩
  obtain ⟨x, inside, outside⟩ := misses (indices.sup id)
  obtain ⟨i, selected, member⟩ := mem_iUnion₂.mp (finite inside)
  exact outside (increasing (Finset.le_sup (f := id) selected) member)

theorem example_5_1_2_i :
    FailsFiniteSubcover (Ioo (0 : ℝ) 1) (fun n => Ioo (stepRadius (n+1)) 1) ∧
    ¬IsCompact (Ioo (0 : ℝ) 1) := by
  suffices failure : FailsFiniteSubcover (Ioo (0 : ℝ) 1) (fun n => Ioo (stepRadius (n+1)) 1) from
    ⟨failure, failure.notCompact⟩
  apply increasingCoverFails (fun _ => isOpen_Ioo)
  · exact fun _ _ earlier => Ioo_subset_Ioo (radiusAntitone (Nat.succ_le_succ earlier)) le_rfl
  · intro x inside
    obtain ⟨i, small⟩ := smallRadius inside.1
    exact ⟨i, (radiusAntitone i.le_succ).trans_lt small, inside.2⟩
  · intro i
    have small := (radiusAntitone (show 1 ≤ i+1 by omega)).trans_lt
      (by norm_num [stepRadius] : stepRadius 1 < 1)
    exact ⟨_, ⟨radiusPositive _, small⟩, fun member => lt_irrefl _ member.1⟩
abbrev IncreasingOpenIntervalCover := example_5_1_2_i

theorem example_5_1_2_i_ball (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    FailsFiniteSubcover (ball (0 : E) 1) (fun n => ball 0 (1 - stepRadius (n+1))) ∧
    ¬IsCompact (ball (0 : E) 1) := by
  suffices failure : FailsFiniteSubcover (ball (0 : E) 1)
      (fun n => ball 0 (1 - stepRadius (n+1))) from ⟨failure, failure.notCompact⟩
  apply increasingCoverFails (fun _ => isOpen_ball)
  · exact fun _ _ earlier => ball_subset_ball (sub_le_sub_left
      (radiusAntitone (Nat.succ_le_succ earlier)) _)
  · intro x inside
    obtain ⟨i, small⟩ := smallRadius (sub_pos.mpr (mem_ball.mp inside))
    exact ⟨i, mem_ball.mpr (by linarith [radiusAntitone i.le_succ])⟩
  · intro i
    obtain ⟨w, nonzero⟩ := exists_ne (0 : E)
    let v := ‖w‖⁻¹ • w
    have unit : ‖v‖ = 1 := by simp [v, norm_smul, nonzero]
    have small := (radiusAntitone (show 1 ≤ i+1 by omega)).trans_lt
      (by norm_num [stepRadius] : stepRadius 1 < 1)
    refine ⟨(1 - stepRadius (i+1)) • v, ?_⟩
    simp [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr small),
      unit, radiusPositive]
abbrev IncreasingOpenBallCover := @example_5_1_2_i_ball

theorem example_5_1_2_ii :
    (∀ n : ℤ, range (Int.cast : ℤ → ℝ) ∩ Ioo ((n : ℝ)-1/2) (n+1/2) = {(n : ℝ)}) ∧
    FailsFiniteSubcover (range (Int.cast : ℤ → ℝ))
      (fun n : ℤ => Ioo ((n : ℝ)-1/2) (n+1/2)) ∧
    ¬IsCompact (range (Int.cast : ℤ → ℝ)) := by
  have isolate (n : ℤ) : range (Int.cast : ℤ → ℝ) ∩ Ioo ((n : ℝ)-1/2) (n+1/2) = {(n : ℝ)} := by
    ext x
    constructor
    · rintro ⟨⟨m, rfl⟩, lower, upper⟩
      have first : n-1 < m := by exact_mod_cast (show (n : ℝ)-1 < m by linarith)
      have last : m < n+1 := by exact_mod_cast (show (m : ℝ) < n+1 by linarith)
      simp [show m = n by omega]
    · rintro rfl
      exact ⟨mem_range_self n, by constructor <;> linarith⟩
  have failure : FailsFiniteSubcover (range (Int.cast : ℤ → ℝ))
      (fun n : ℤ => Ioo ((n : ℝ)-1/2) (n+1/2)) := by
    refine ⟨fun _ => isOpen_Ioo, ?_, fun indices finite => ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact mem_iUnion.mpr ⟨n, by constructor <;> linarith⟩
    obtain ⟨m, omitted⟩ := indices.finite_toSet.exists_notMem
    obtain ⟨n, selected, near⟩ := mem_iUnion₂.mp (finite (mem_range_self m))
    have same : (m : ℝ) ∈ ({(n : ℝ)} : Set ℝ) := isolate n ▸
      (show (m : ℝ) ∈ range (Int.cast : ℤ → ℝ) ∩ Ioo ((n : ℝ)-1/2) (n+1/2) from
        ⟨mem_range_self m, near⟩)
    have equal : m = n := by simpa using same
    exact omitted (equal.symm ▸ selected)
  exact ⟨isolate, failure, failure.notCompact⟩
abbrev IntegerSingletonCover := example_5_1_2_ii

theorem example_5_1_2_iii {S : Set X} (finite : S.Finite) : IsCompact S := finite.isCompact
abbrev FiniteSetsCompact := @example_5_1_2_iii

theorem p179_l13 : ¬IsClosed (Ioo (0 : ℝ) 1) ∧ ¬IsBounded (range (Int.cast : ℤ → ℝ)) := by
  refine ⟨fun closed => example_5_1_2_i.2
    (isCompact_of_isClosed_isBounded closed (isBounded_Ioo _ _)), fun bounded => ?_⟩
  obtain ⟨bound, controls⟩ := Metric.isBounded_iff.mp bounded
  obtain ⟨n, large⟩ := exists_int_gt bound
  have estimate : dist (n : ℝ) 0 ≤ bound := controls (mem_range_self n) ⟨0, by simp⟩
  rw [Real.dist_eq, sub_zero] at estimate
  exact large.not_ge ((le_abs_self _).trans estimate)
abbrev FailuresOfClosednessAndBoundedness := p179_l13

end Vasudeva.MetricSpaces.Chapter05
