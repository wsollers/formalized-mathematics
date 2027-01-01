import Vasudeva.MetricSpaces.Chapter05.Separated

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter05
open Set Filter Metric Bornology Topology Chapter02
variable {X : Type*} [MetricSpace X]

theorem p185_l38_counterexample :
    IsBounded ({0} : Set ℝ) ∧ ¬∃ x : ℝ, AccPt x (𝓟 ({0} : Set ℝ)) :=
  ⟨isBounded_singleton, by
    rintro ⟨x, point⟩
    exact Set.Infinite.of_accPt point (finite_singleton 0)⟩
abbrev SingletonWithoutAccumulationPoint := p185_l38_counterexample

-- `infinite` added because of Errata Vasudeva-039.
theorem p185_l38_corrected {S : Set ℝ} (bounded : IsBounded S) (infinite : S.Infinite) :
    ∃ x : ℝ, AccPt x (𝓟 S) := by
  obtain ⟨x, _, point⟩ := infinite.exists_accPt_of_subset_isCompact
    (isCompact_of_isClosed_isBounded isClosed_closure (isBounded_closure_of_isBounded bounded))
    subset_closure
  exact ⟨x, point⟩
abbrev InfiniteBoundedRealAccumulation := @p185_l38_corrected

theorem p185_l40 (u : ℕ → ℝ) (bounded : IsBounded (range u)) :
    ∃ x, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  obtain ⟨x, _, φ, increasing, limit⟩ := (isCompact_of_isClosed_isBounded isClosed_closure
    (isBounded_closure_of_isBounded bounded)).tendsto_subseq fun n =>
      subset_closure (mem_range_self n)
  exact ⟨x, φ, increasing, limit⟩
abbrev RealBolzanoWeierstrass := p185_l40

def HasSubsequenceLimits (X : Type*) [MetricSpace X] :=
  ∀ u : ℕ → X, ∃ x, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x)

def HasAccumulationPoints (X : Type*) [MetricSpace X] :=
  ∀ S : Set X, S.Infinite → ∃ x, AccPt x (𝓟 S)

private lemma subsequenceTest : IsSeqCompact (univ : Set X) ↔ HasSubsequenceLimits X := by
  simp [IsSeqCompact, HasSubsequenceLimits]

theorem proposition_5_2_1 (X : Type*) [MetricSpace X] :
    HasAccumulationPoints X ↔ HasSubsequenceLimits X := by
  rw [← subsequenceTest, ← isCountablyCompact_iff_isSeqCompact,
    isCountablyCompact_iff_infinite_subset_has_accPt]
  simp [HasAccumulationPoints]
abbrev AccumulationEquivalentToSubsequenceLimits := @proposition_5_2_1

theorem p186_l08 {u : ℕ → X} (finite : (range u).Finite) :
    ∃ x, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, u (φ n) = x := by
  have repeats : ∃ x ∈ range u, ∃ᶠ n in atTop, u n = x := by
    by_contra noRepeat
    have avoids : ∀ᶠ n in atTop, ∀ x ∈ range u, u n ≠ x := by
      apply (eventually_all_finite finite).mpr
      intro x member
      exact not_frequently.mp fun often => noRepeat ⟨x, member, often⟩
    obtain ⟨n, omitted⟩ := avoids.exists
    exact omitted _ (mem_range_self n) rfl
  obtain ⟨x, _, often⟩ := repeats
  exact ⟨x, extraction_of_frequently_atTop often⟩
abbrev FiniteRangeHasConstantSubsequence := @p186_l08

theorem p186_l11 {u : ℕ → X} {x : X} (limit : x ∈ derivedSet (range u)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ n, dist (u (φ n)) x < stepRadius n) ∧
      (∀ n j, φ n < j → dist (u j) x < stepRadius (n+1) → φ (n+1) ≤ j) ∧
      Tendsto (u ∘ φ) atTop (𝓝 x) := by
  classical
  have later (n previous : ℕ) : ∃ j, previous < j ∧ dist (u j) x < stepRadius n := by
    obtain ⟨_, ⟨near, ⟨j, rfl⟩⟩, newPoint⟩ :=
      (proposition_2_1_19 limit (radiusPositive n)).exists_notMem_finite
        ((finite_Iic previous).image u)
    exact ⟨j, lt_of_not_ge fun early => newPoint (mem_image_of_mem u (mem_Iic.mpr early)), near⟩
  have firstVisit (n previous : ℕ) :
      ∃ k, previous < k ∧ dist (u k) x < stepRadius n ∧
        ∀ j, previous < j → dist (u j) x < stepRadius n → k ≤ j := by
    have existsVisit := later n previous
    obtain ⟨past, near⟩ := Nat.find_spec existsVisit
    exact ⟨Nat.find existsVisit, past, near,
      fun j laterIndex closer => Nat.find_min' existsVisit ⟨laterIndex, closer⟩⟩
  choose visit past near earliest using firstVisit
  let φ : ℕ → ℕ := Nat.rec (visit 0 0) fun n previous => visit (n+1) previous
  have close (n : ℕ) : dist (u (φ n)) x < stepRadius n := by
    cases n with
    | zero => exact near 0 0
    | succ n => exact near (n+1) (φ n)
  refine ⟨φ, strictMono_nat_of_lt_succ fun n => past (n+1) (φ n),
    close, fun n => earliest (n+1) (φ n), ?_⟩
  exact Metric.tendsto_nhds.mpr fun ε positive =>
    (radiusLimit.eventually (gt_mem_nhds positive)).mono fun n small => (close n).trans small
abbrev FirstLaterVisitsConvergeToLimitPoint := @p186_l11

theorem theorem_5_2_2 (X : Type*) [MetricSpace X] : CompactSpace X ↔ HasSubsequenceLimits X :=
  isCompact_univ_iff.symm.trans (isCompact_iff_isSeqCompact.trans subsequenceTest)
abbrev CompactExactlySequentiallyCompact := @theorem_5_2_2

theorem equation_5_3 {u : ℕ → X} {φ : ℕ → ℕ} {x : X}
    (limit : Tendsto (u ∘ φ) atTop (𝓝 x)) {ε : ℝ} (positive : 0 < ε) :
    ∃ N, ∀ i ≥ N, dist (u (φ i)) x < ε/2 :=
  Metric.tendsto_atTop.mp limit _ (half_pos positive)
abbrev SubsequenceHalfTolerance := @equation_5_3

theorem equation_5_4 {u : ℕ → X} (cauchy : CauchySeq u) {ε : ℝ} (positive : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ m ≥ N, dist (u n) (u m) < ε/2 :=
  Metric.cauchySeq_iff.mp cauchy _ (half_pos positive)
abbrev CauchyHalfTolerance := @equation_5_4

theorem p187_l01 {u : ℕ → X} {φ : ℕ → ℕ} {x : X} (cauchy : CauchySeq u)
    (increasing : StrictMono φ) (limit : Tendsto (u ∘ φ) atTop (𝓝 x)) :
    Tendsto u atTop (𝓝 x) :=
  tendsto_nhds_of_cauchySeq_of_subseq cauchy increasing.tendsto_atTop limit
abbrev RecoverCauchyLimit := @p187_l01

theorem theorem_5_2_3 (X : Type*) [MetricSpace X] :
    (CompactSpace X ↔ CompleteSpace X ∧ TotallyBounded (univ : Set X)) ∧
    (CompactSpace X ↔ HasAccumulationPoints X) ∧ (CompactSpace X ↔ HasSubsequenceLimits X) :=
  ⟨theorem_5_1_17 X, (theorem_5_2_2 X).trans (proposition_5_2_1 X).symm, theorem_5_2_2 X⟩
abbrev FourCompactnessTests := @theorem_5_2_3

theorem corollary_5_2_4 [CompactSpace X] {S : Set X} (closed : IsClosed S) : CompactSpace S :=
  isCompact_iff_compactSpace.mp closed.isCompact
abbrev ClosedSubspaceOfCompactSpace := @corollary_5_2_4

theorem theorem_5_2_5 (S : Set X) [CompactSpace S] : IsClosed S :=
  (isCompact_iff_compactSpace.mpr ‹CompactSpace S›).isClosed
abbrev CompactSubspaceClosed := @theorem_5_2_5

theorem remark_5_2_6 (S : Set X) [CompleteSpace S] : IsClosed S :=
  (completeSpace_coe_iff_isComplete.mp ‹CompleteSpace S›).isClosed
abbrev CompleteSubspaceClosed := @remark_5_2_6

theorem definition_5_2_7 (X : Type*) [MetricSpace X] :
    CountablyCompactSpace X ↔ ∀ U : ℕ → Set X, (∀ n, IsOpen (U n)) →
      univ ⊆ ⋃ n, U n → ∃ indices : Finset ℕ, univ ⊆ ⋃ n ∈ indices, U n :=
  isCountablyCompact_univ_iff.symm.trans isCountablyCompact_iff_countable_open_cover
abbrev CountableCoverCriterion := @definition_5_2_7

theorem p187_l36 (Y : Type*) [TopologicalSpace Y] [SecondCountableTopology Y] :
    CountablyCompactSpace Y ↔ CompactSpace Y := by
  rw [← isCountablyCompact_univ_iff, ← isCompact_univ_iff]
  exact ⟨IsCountablyCompact.isCompact, IsCompact.isCountablyCompact⟩
abbrev CountableCompactnessWithCountableBase := @p187_l36

theorem theorem_5_2_8 (X : Type*) [MetricSpace X] : CompactSpace X ↔ CountablyCompactSpace X := by
  rw [← isCountablyCompact_univ_iff, ← isCompact_univ_iff, isCompact_iff_isSeqCompact,
    isCountablyCompact_iff_isSeqCompact]
abbrev CountableCompactnessSuffices := @theorem_5_2_8

theorem p188_l07 {u : ℕ → X} (distinct : Function.Injective u)
    (isolated : derivedSet (range u) = ∅) :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ ∃ U : ℕ → Set X, U 0 = (range u)ᶜ ∧
      (∀ n, U (n+1) = ball (u n) (r n)) ∧ FailsFiniteSubcover univ U := by
  have closed : IsClosed (range u) := (definition_2_1_21 _).mpr (by simp [isolated])
  have separate (n : ℕ) : ∃ r > 0, ∀ y ∈ range u, y ≠ u n → r ≤ dist y (u n) := by
    have absent : u n ∉ derivedSet (range u) := by simp [isolated]
    rw [definition_2_1_17] at absent
    push Not at absent
    exact absent
  choose r positive separates using separate
  let U : ℕ → Set X := fun i => Nat.casesOn i (range u)ᶜ (fun n => ball (u n) (r n))
  refine ⟨r, positive, U, rfl, fun _ => rfl, ?_, ?_, ?_⟩
  · rintro (_ | n)
    · exact closed.isOpen_compl
    exact isOpen_ball
  · intro x _
    by_cases inside : x ∈ range u
    · obtain ⟨n, rfl⟩ := inside
      exact mem_iUnion.mpr ⟨n+1, mem_ball_self (positive n)⟩
    exact mem_iUnion.mpr ⟨0, inside⟩
  intro indices covers
  let last := indices.sup id
  obtain ⟨i, selected, near⟩ := mem_iUnion₂.mp (covers (mem_univ (u last)))
  have earlier : i ≤ last := Finset.le_sup (f := id) selected
  cases i with
  | zero => exact near (mem_range_self last)
  | succ n =>
    exact (separates n _ (mem_range_self last) (distinct.ne (by omega))).not_gt near
abbrev CountableCoverIsolatingEveryTerm := @p188_l07

def definition_5_2_9 {ι : Type*} (U : ι → Set X) (δ : ℝ) :=
  0 < δ ∧ ∀ x, ∃ i, ball x δ ⊆ U i
abbrev LebesgueNumber := @definition_5_2_9

theorem theorem_5_2_10 [CompactSpace X] {ι : Type*} (U : ι → Set X)
    (opened : ∀ i, IsOpen (U i)) (covers : univ ⊆ ⋃ i, U i) :
    ∃ δ, definition_5_2_9 U δ := by
  obtain ⟨δ, positive, controls⟩ := lebesgue_number_lemma_of_metric isCompact_univ opened covers
  exact ⟨δ, positive, fun x => controls x (mem_univ x)⟩
abbrev CompactCoverLebesgueNumber := @theorem_5_2_10

theorem p189_l10 {ι : Type*} (U : ι → Set X) (indices : Finset ι)
    (selected : indices.Nonempty) (centers : ι → X) (r : ι → ℝ)
    (positive : ∀ i ∈ indices, 0 < r i)
    (fits : ∀ i ∈ indices, ball (centers i) (r i) ⊆ U i)
    (covers : univ ⊆ ⋃ i ∈ indices, ball (centers i) (r i/2)) :
    definition_5_2_9 U (indices.inf' selected (fun i => r i/2)) := by
  refine ⟨(Finset.lt_inf'_iff selected).mpr fun i member => half_pos (positive i member),
    fun x => ?_⟩
  obtain ⟨i, member, near⟩ := mem_iUnion₂.mp (covers (mem_univ x))
  refine ⟨i, fun y close => fits i member (mem_ball.mpr ?_)⟩
  have small := Finset.inf'_le (fun i => r i/2) member
  linarith [dist_triangle y x (centers i), mem_ball.mp near, mem_ball.mp close]
abbrev LebesgueRadiusFromFiniteHalfBalls := @p189_l10

end Vasudeva.MetricSpaces.Chapter05
