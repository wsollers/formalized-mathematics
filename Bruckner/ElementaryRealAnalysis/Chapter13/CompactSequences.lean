import Bruckner.ElementaryRealAnalysis.Chapter13.Complete
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricSetsDiscrete
import Bruckner.ElementaryRealAnalysis.Chapter13.Separable
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Sequences

/-! §§13.12–13.12.1. The first sequence position has Lean index zero.
The textbook's sequential definition agrees with compactness in a metric space;
the product in Exercise 11 uses the sum of the distances. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Set TopologicalSpace
open scoped Topology ENNReal

universe u
variable {X : Type u} {Y : Type*} [MetricSpace X] [MetricSpace Y]
variable {K : Set X} {v : ℕ → X}

theorem p904_l13 (a : ℕ → ℝ) :
    CauchySeq a ↔ ∃ x, Tendsto a atTop (𝓝 x) :=
  ⟨cauchySeq_tendsto_of_complete, fun ⟨_, h⟩ => h.cauchySeq⟩

abbrev RealCauchyCriterionRecalled := p904_l13

theorem p904_l14 (Z : Type*) [MetricSpace Z] :
    CompleteSpace Z ↔ ∀ a : ℕ → Z, (CauchySeq a ↔ ∃ x, Tendsto a atTop (𝓝 x)) := by
  rw [definition_13_60_iff]
  exact ⟨fun h a => ⟨h a, fun ⟨_, ha⟩ => ha.cauchySeq⟩, fun h a => (h a).mp⟩

abbrev CompletenessMeansCauchyCriterion := p904_l14

theorem p904_l27 (K : Set X) :
    IsSeqCompact K ↔ ∀ {ι : Type u} (U : ι → Set X), (∀ i, IsOpen (U i)) →
      K ⊆ ⋃ i, U i → ∃ t : Finset ι, K ⊆ ⋃ i ∈ t, U i :=
  isCompact_iff_isSeqCompact.symm.trans isCompact_iff_finite_subcover

abbrev MetricSubsequencesIffFiniteSubcovers := @p904_l27

/- An arbitrary subsequence of the evaluations still has a coordinate
alternating between 0 and 1. This product need not be metrizable. -/
theorem p904_l29 :
    CompactSpace ((ℕ → Fin 2) → Fin 2) ∧
      ¬ IsSeqCompact (Set.univ : Set ((ℕ → Fin 2) → Fin 2)) := by
  refine ⟨inferInstance, fun h => ?_⟩
  let a (n : ℕ) (f : ℕ → Fin 2) := f n
  obtain ⟨x, _, φ, hφ, hlim⟩ := @h a (fun _ => mem_univ _)
  let alt (n : ℕ) : Fin 2 := ⟨n % 2, by omega⟩
  let f := Function.extend φ alt (fun _ => (0 : Fin 2))
  have ht : Tendsto (fun n => f (φ n)) atTop (𝓝 (x f)) := tendsto_pi_nhds.mp hlim f
  rw [nhds_discrete, tendsto_pure] at ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  have he (n : ℕ) (hn : N ≤ n) : alt n = x f :=
    (hφ.injective.extend_apply alt (fun _ => (0 : Fin 2)) n).symm.trans (hN n hn)
  have heq := congrArg Fin.val ((he N le_rfl).trans (he (N + 1) N.le_succ).symm)
  change N % 2 = (N + 1) % 2 at heq
  omega

abbrev CompactProductWithoutSequentialCompactness := p904_l29

theorem p905_l08 (a : ℕ → ℝ) (h : Bornology.IsBounded (range a)) :
    ∃ x : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 x) :=
  p844_l19 a h

abbrev BolzanoWeierstrassForRealSequences := p905_l08

theorem example_13_87 (hd : ∀ x y : X, x ≠ y → dist x y = 1)
    (hv : Function.Injective v) :
    Metric.diam (Set.univ : Set X) = 1 ∧ (∀ S : Set X, Bornology.IsBounded S) ∧
    Bornology.IsBounded (range v) ∧ ∀ φ : ℕ → ℕ, StrictMono φ →
      ∀ x : X, ¬ Tendsto (v ∘ φ) atTop (𝓝 x) := by
  have hb := example_13_18_5 hd
  refine ⟨le_antisymm ?_ ?_, fun S => hb.subset (subset_univ S), note_307 hd hv⟩
  · refine Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ => ?_
    by_cases he : x = y
    · simp [he]
    · exact (hd x y he).le
  · rw [← hd (v 0) (v 1) (hv.ne (by decide))]
    exact Metric.dist_le_diam_of_mem hb (mem_univ _) (mem_univ _)

abbrev UnitDistanceBoundsAllSetsButNotSubsequenceLimits := @example_13_87

theorem p905_l14 {S : Set ℝ} (hc : IsClosed S) (hb : Bornology.IsBounded S) :
    IsSeqCompact S ∧ ∀ {ι : Type} (U : ι → Set ℝ), (∀ i, IsOpen (U i)) →
      S ⊆ ⋃ i, U i → ∃ t : Finset ι, S ⊆ ⋃ i ∈ t, U i := by
  have h := (Metric.isCompact_of_isClosed_isBounded hc hb).isSeqCompact
  exact ⟨h, (p904_l27 S).mp h⟩

abbrev ClosedBoundedRealsHaveBothCompactnessProperties := @p905_l14

abbrev definition_13_88 (K : Set X) := IsSeqCompact K
abbrev MetricBolzanoWeierstrassProperty := @definition_13_88

theorem definition_13_88_iff (K : Set X) : IsCompact K ↔ definition_13_88 K :=
  isCompact_iff_isSeqCompact

abbrev CompactIffBolzanoWeierstrass := @definition_13_88_iff

abbrev p905_l23 (Z : Type*) [MetricSpace Z] := CompactSpace Z
abbrev CompactMetricSpace := p905_l23

theorem p905_l23_iff (Z : Type*) [MetricSpace Z] :
    CompactSpace Z ↔ IsSeqCompact (Set.univ : Set Z) :=
  isCompact_univ_iff.symm.trans isCompact_iff_isSeqCompact

abbrev CompactSpaceIffSequentiallyCompactUniverse := p905_l23_iff

theorem theorem_13_89 (e : X ≃ₜ Y) (K : Set X) : IsCompact (e '' K) ↔ IsCompact K :=
  e.isCompact_image

abbrev CompactnessPreservedAndReflectedByHomeomorphisms := @theorem_13_89

theorem p906_l10 (h : IsSeqCompact K) (hv : ∀ n, v n ∈ K)
    {z : X} (hz : Tendsto v atTop (𝓝 z)) : z ∈ K :=
  h.isCompact.isClosed.mem_of_tendsto hz (Eventually.of_forall hv)

abbrev SequentiallyCompactSetRetainsLimits := @p906_l10

theorem p906_l12 (h : ¬ Bornology.IsBounded K) (x : X) :
    ∃ a : ℕ → X, (∀ n, a n ∈ K) ∧ (∀ n, (n : ℝ) + 1 < dist x (a n)) ∧
      ∀ φ : ℕ → ℕ, StrictMono φ →
        ¬ Bornology.IsBounded (range (a ∘ φ)) ∧ ∀ y, ¬ Tendsto (a ∘ φ) atTop (𝓝 y) := by
  have far (n : ℕ) : ∃ y ∈ K, (n : ℝ) + 1 < dist x y := by
    by_contra! hn
    exact h ((Metric.isBounded_iff_subset_closedBall x).mpr
      ⟨(n : ℝ) + 1, fun y hy => Metric.mem_closedBall.mpr ((dist_comm y x).trans_le (hn y hy))⟩)
  choose a ha hd using far
  refine ⟨a, ha, hd, fun φ hφ => ?_⟩
  have hu : ¬ Bornology.IsBounded (range (a ∘ φ)) := by
    intro hb
    obtain ⟨r, hr⟩ := hb.subset_closedBall x
    obtain ⟨n, hn⟩ := exists_nat_gt r
    have hle : dist (a (φ n)) x ≤ r := Metric.mem_closedBall.mp (hr (mem_range_self n))
    rw [dist_comm] at hle
    have hcast : (n : ℝ) ≤ φ n := Nat.cast_le.mpr (hφ.id_le n)
    linarith [hd (φ n)]
  exact ⟨hu, fun _ ht => hu ht.cauchySeq.isBounded_range⟩

abbrev UnboundedSetAdmitsSequenceEscapingAlongEverySubsequence := @p906_l12

theorem p906_l16 (h : IsSeqCompact K) (hv : ∀ n, v n ∈ K) (hc : CauchySeq v) :
    ∃ z ∈ K, Tendsto v atTop (𝓝 z) := by
  obtain ⟨z, hz, φ, hφ, ht⟩ := h hv
  exact ⟨z, hz, exercise_13_8_6 hc hφ ht⟩

abbrev CauchySequencesInSequentiallyCompactSetsConverge := @p906_l16

def p907_l18 (K T : Set X) (ε : ℝ) : Prop :=
  T.Finite ∧ K ⊆ ⋃ y ∈ T, Metric.ball y ε

abbrev FiniteOpenBallNet := @p907_l18

theorem p907_l18_iff (K T : Set X) (ε : ℝ) :
    p907_l18 K T ε ↔ T.Finite ∧ ∀ x ∈ K, ∃ y ∈ T, dist y x < ε := by
  constructor
  · rintro ⟨hf, hc⟩
    refine ⟨hf, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hc hx)
    exact ⟨y, hy, (dist_comm y x).trans_lt (Metric.mem_ball.mp hxy)⟩
  · rintro ⟨hf, hc⟩
    refine ⟨hf, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hc x hx
    exact mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball.mpr ((dist_comm x y).trans_lt hxy)⟩

abbrev FiniteNetIffPointwiseApproximation := @p907_l18_iff

theorem p906_l19 (h : ¬ IsSeparable K) :
    ∃ ε > 0, ∀ T : Set X, ¬ p907_l18 K T ε := by
  by_contra! hn
  exact h ((Metric.totallyBounded_iff (s := K)).mpr hn).isSeparable

abbrev NonseparabilityObstructsFiniteNets := @p906_l19

theorem p906_l25 {ε : ℝ} (h : ∀ T : Set X, ¬ p907_l18 K T ε) :
    ∃ a : ℕ → X, (∀ n, a n ∈ K) ∧ ∀ n m, m < n → ε ≤ dist (a n) (a m) := by
  have step (T : Set X) (ht : T.Finite) : ∃ x, x ∈ K ∧ ∀ y ∈ T, ε ≤ dist x y := by
    by_contra! hn
    exact h T ⟨ht, fun x hx => by
      obtain ⟨y, hy, hd⟩ := hn x hx
      exact mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball.mpr hd⟩⟩
  obtain ⟨a, ha⟩ := seq_of_forall_finite_exists
    (P := fun x T => x ∈ K ∧ ∀ y ∈ T, ε ≤ dist x y) step
  exact ⟨a, fun n => (ha n).1, fun n m hm => (ha n).2 _ ⟨m, hm, rfl⟩⟩

abbrev FailureOfFiniteNetsGivesSeparatedSequence := @p906_l25

theorem p907_l04 {ε : ℝ} (hε : 0 < ε) (h : ∀ n m, m < n → ε ≤ dist (v n) (v m))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ¬ CauchySeq (v ∘ φ) ∧ ∀ z, ¬ Tendsto (v ∘ φ) atTop (𝓝 z) := by
  have hn : ¬ CauchySeq (v ∘ φ) := by
    intro hc
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc ε hε
    exact (hN (N + 1) N.le_succ N le_rfl).not_ge (h _ _ (hφ N.lt_succ_self))
  exact ⟨hn, fun _ ht => hn ht.cauchySeq⟩

abbrev UniformlySeparatedTermsExcludeCauchyAndConvergentSubsequences := @p907_l04

/- Avoiding an open ball gives a weak inequality, not the strict one
printed on p. 885. Unit distance realizes equality at every step. -/
theorem p907_l05_counterexample :
    ∃ m : MetricSpace ℝ, ¬ @SeparableSpace ℝ m.toUniformSpace.toTopologicalSpace ∧
      (∀ n k : ℕ, k < n → 1 ≤ @dist ℝ m.toDist n k) ∧
      ¬ ∀ n k : ℕ, k < n → 1 < @dist ℝ m.toDist n k := by
  let m := metricOfLaws (example_13_3 ℝ)
  have hd : ∀ x y : ℝ, x ≠ y → @dist ℝ m.toDist x y = 1 := fun _ _ h => if_neg h
  have he (n k : ℕ) (hk : k < n) : @dist ℝ m.toDist n k = 1 :=
    hd n k (show (k : ℝ) < n from Nat.cast_lt.mpr hk).ne'
  exact ⟨m, (@example_13_53 ℝ m inferInstance hd).2, fun n k hk => (he n k hk).ge,
    fun h => (h 1 0 Nat.zero_lt_one).ne (he 1 0 Nat.zero_lt_one).symm⟩

abbrev AvoidingOpenBallsAllowsEquality := p907_l05_counterexample

theorem theorem_13_90 (h : IsCompact K) :
    IsClosed K ∧ Bornology.IsBounded K ∧ IsComplete K ∧ IsSeparable K :=
  ⟨h.isClosed, h.isBounded, h.isComplete, h.isSeparable⟩

abbrev FourNecessaryConditionsForMetricCompactness := @theorem_13_90

theorem p907_l09 (h : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ T ⊆ K, p907_l18 K T ε :=
  Metric.finite_cover_balls_of_compact h hε

abbrev CompactSetsAdmitInternalFiniteNets := @p907_l09

theorem p907_l19 (h : ∀ ε > 0, ∃ T, p907_l18 K T ε) :
    Bornology.IsBounded K ∧ ∀ x : X, ∃ r, K ⊆ Metric.ball x r := by
  have hb := ((Metric.totallyBounded_iff (s := K)).mpr h).isBounded
  exact ⟨hb, fun x => hb.subset_ball x⟩

abbrev FiniteNetsAtEveryScaleImplyBoundedness := @p907_l19

private theorem discreteObstruction13 [Infinite X] (hd : ∀ x y : X, x ≠ y → dist x y = 1) :
    IsClosed (Set.univ : Set X) ∧ Bornology.IsBounded (Set.univ : Set X) ∧
      ¬ IsSeqCompact (Set.univ : Set X) ∧ ¬ IsCompact (Set.univ : Set X) ∧
      ¬ TotallyBounded (Set.univ : Set X) := by
  have hn : ¬ IsSeqCompact (Set.univ : Set X) := by
    intro h
    obtain ⟨z, _, φ, hφ, ht⟩ := @h (Infinite.natEmbedding X) (fun _ => mem_univ _)
    exact (note_307 hd (Infinite.natEmbedding X).injective).2 φ hφ z ht
  refine ⟨isClosed_univ, example_13_18_5 hd, hn, fun hc => hn hc.isSeqCompact, ?_⟩
  intro ht
  obtain ⟨T, hf, hT⟩ := Metric.totallyBounded_iff.mp ht 1 zero_lt_one
  refine Set.infinite_univ (α := X) (hf.subset fun x hx => ?_)
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hT hx)
  rw [example_13_18_1 hd y, mem_singleton_iff] at hxy
  exact hxy.symm ▸ hy

theorem p904_l21 :
    ∃ m : MetricSpace ℕ, @IsClosed ℕ m.toUniformSpace.toTopologicalSpace univ ∧
      @Bornology.IsBounded ℕ m.toBornology univ ∧
      ¬ @IsSeqCompact ℕ m.toUniformSpace.toTopologicalSpace univ ∧
      ¬ @IsCompact ℕ m.toUniformSpace.toTopologicalSpace univ ∧
      ¬ @TotallyBounded ℕ m.toUniformSpace univ := by
  let m := metricOfLaws (example_13_3 ℕ)
  exact ⟨m, @discreteObstruction13 ℕ m inferInstance (fun _ _ h => if_neg h)⟩

abbrev ClosedBoundedMetricUniverseCanFailBothCompactnessTests := p904_l21

theorem exercise_13_12_1 {S : Set X} (h : IsCompact K) (hs : IsClosed S) (hsub : S ⊆ K) :
    IsCompact S := h.of_isClosed_subset hs hsub

abbrev ClosedSubsetsOfCompactSetsAreCompact := @exercise_13_12_1

theorem note_356 (e : X ≃ₜ Y) : CompactSpace X ↔ CompactSpace Y :=
  ⟨fun _ => e.compactSpace, fun _ => e.symm.compactSpace⟩

abbrev HomeomorphicSpacesAgreeOnCompactness := @note_356

theorem exercise_13_12_2 (e : X ≃ₜ Y) :
    CompactSpace X ↔ CompactSpace Y := note_356 e

abbrev MetricCompactnessIsTopological := @exercise_13_12_2

theorem exercise_13_12_3 (h : K.Finite) : IsCompact K := h.isCompact

abbrev FiniteMetricSubsetsAreCompact := @exercise_13_12_3

theorem note_357 [DiscreteTopology X] (S : Set X) : IsCompact S ↔ S.Finite :=
  isCompact_iff_finite

abbrev CompactInDiscreteTopologyIffFinite := @note_357

theorem exercise_13_12_4 (hd : ∀ x y : X, x ≠ y → dist x y = 1) (S : Set X) :
    IsCompact S ↔ S.Finite := by
  letI : DiscreteTopology X :=
    DiscreteTopology.of_forall_le_dist zero_lt_one (fun x y h => (hd x y h).ge)
  exact note_357 S

abbrev CompactInUnitDistanceIffFinite := @exercise_13_12_4

theorem exercise_13_12_5 {z : X} (h : Tendsto v atTop (𝓝 z)) :
    IsCompact (insert z (range v)) := h.isCompact_insert_range

abbrev ConvergentSequenceWithItsLimitIsCompact := @exercise_13_12_5

theorem exercise_13_12_6 {n : ℕ} (S : Set (Chapter11.Rn n)) :
    IsCompact S ↔ IsClosed S ∧ Bornology.IsBounded S :=
  Metric.isCompact_iff_isClosed_bounded

abbrev EuclideanSequentialCompactnessIffClosedAndBounded := @exercise_13_12_6

theorem exercise_13_12_11 (X Y : Type*) [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] :
    CompactSpace (WithLp 1 (X × Y)) ∧
    ∀ x y : WithLp 1 (X × Y), dist x y = dist x.fst y.fst + dist x.snd y.snd := by
  refine ⟨(WithLp.homeomorphProd 1 X Y).symm.compactSpace, fun x y => ?_⟩
  rw [WithLp.prod_dist_eq_add (by simp : 0 < (1 : ℝ≥0∞).toReal)]
  simp

abbrev SumMetricProductOfCompactSpaces := @exercise_13_12_11

end Bruckner.ElementaryRealAnalysis.Chapter13
