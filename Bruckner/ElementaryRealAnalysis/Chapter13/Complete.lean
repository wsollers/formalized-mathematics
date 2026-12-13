import Bruckner.ElementaryRealAnalysis.Chapter13.Metric
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Tactic.Linarith

/-! §13.8. Cauchy criteria and completeness. Ordinary sequences start at
book position one. In Exercise 5 the auxiliary subsequence starts at zero,
as in (a); the balls in (b) start at its second term. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Set Metric
open scoped Topology ENNReal

variable {X : Type*} [MetricSpace X] {u v : ℕ → X}

abbrev definition_13_58 (x : ℕ → X) := CauchySeq x
abbrev MetricCauchySequence := @definition_13_58

theorem definition_13_58_iff (x : ℕ → X) :
    CauchySeq x ↔ ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (x m) (x n) < ε :=
  Metric.cauchySeq_iff

abbrev CauchyTailDistanceCriterion := @definition_13_58_iff

theorem p872_l16 (x : ℕ → X) :
    CauchySeq x ↔ Tendsto (fun i : ℕ × ℕ => dist (x i.1) (x i.2)) atTop (𝓝 0) :=
  cauchySeq_iff_tendsto_dist_atTop_0

abbrev CauchyDoubleLimit := @p872_l16

abbrev definition_13_60 (Y : Type*) [MetricSpace Y] := CompleteSpace Y
abbrev CompleteMetricSpace := definition_13_60

theorem definition_13_60_iff (Y : Type*) [MetricSpace Y] :
    CompleteSpace Y ↔ ∀ x : ℕ → Y, CauchySeq x → ∃ y, Tendsto x atTop (𝓝 y) :=
  ⟨fun _ _ h => cauchySeq_tendsto_of_complete h, Metric.complete_of_cauchySeq_tendsto⟩

abbrev CompleteIffEveryCauchySequenceConverges := definition_13_60_iff

theorem p872_l23 :
    (∀ S : Set ℝ, S.Nonempty → BddAbove S → ∃ a, IsLUB S a) ↔
      ∀ x : ℕ → ℝ, CauchySeq x → ∃ y, Tendsto x atTop (𝓝 y) :=
  ⟨fun _ _ h => cauchySeq_tendsto_of_complete h, fun _ _ hs hb => ⟨_, isLUB_csSup hs hb⟩⟩

abbrev RealOrderAndSequenceCompleteness := p872_l23

theorem p873_l24 {S : Set X} (candidate : (ℕ → S) → X)
    (hm : ∀ x, CauchySeq x → candidate x ∈ S)
    (ht : ∀ x : ℕ → S, CauchySeq x → Tendsto (fun n => (x n : X)) atTop (𝓝 (candidate x))) :
    CompleteSpace S := by
  refine Metric.complete_of_cauchySeq_tendsto fun x hx => ⟨⟨candidate x, hm x hx⟩, ?_⟩
  exact tendsto_subtype_rng.mpr (ht x hx)

abbrev CompletenessByAmbientCandidates := @p873_l24

theorem theorem_13_64 [CompleteSpace X] (S : Set X) : CompleteSpace S ↔ IsClosed S :=
  completeSpace_coe_iff_isComplete.trans ⟨IsComplete.isClosed, IsClosed.isComplete⟩

abbrev CompleteSubspaceIffClosed := @theorem_13_64

theorem note_337 {x : X} (h : Tendsto u atTop (𝓝 x)) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h _ (half_pos hε))
  refine ⟨N, fun m hm n hn => (dist_triangle_right _ _ x).trans_lt ?_⟩
  exact (add_lt_add (hN m hm) (hN n hn)).trans_eq (add_halves ε)

abbrev TwoHalfEpsilonBounds := @note_337

theorem exercise_13_8_1 {x : X} (h : Tendsto u atTop (𝓝 x)) : CauchySeq u :=
  Metric.cauchySeq_iff.mpr (note_337 h)

abbrev MetricConvergenceImpliesCauchy := @exercise_13_8_1

theorem note_338 (h : CauchySeq u) : ∃ R > 0, ∀ m n, dist (u m) (u n) < R :=
  cauchySeq_bdd h

abbrev UniformBoundOnAllPairDistances := @note_338

theorem exercise_13_8_2 (h : CauchySeq u) : Bornology.IsBounded (range u) :=
  h.isBounded_range

abbrev CauchyRangeIsBounded := @exercise_13_8_2

def sqrtPositions (n : ℕ) : ℝ := Real.sqrt (↑(n + 1) : ℝ)

theorem note_339 :
    Tendsto (fun n => dist (sqrtPositions n) (sqrtPositions (n + 1))) atTop (𝓝 0) ∧
      ¬ Bornology.IsBounded (range sqrtPositions) ∧ ¬ CauchySeq sqrtPositions := by
  have ht : Tendsto sqrtPositions atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hb : ¬ Bornology.IsBounded (range sqrtPositions) :=
    fun h => not_bddAbove_of_tendsto_atTop ht h.bddAbove
  refine ⟨?_, hb, fun h => hb h.isBounded_range⟩
  have hs : Tendsto (fun n => sqrtPositions (n + 1) + sqrtPositions n) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_left (Real.sqrt_nonneg _)) ht
  refine (tendsto_inv_atTop_zero.comp hs).congr' (Eventually.of_forall fun n => ?_)
  change (sqrtPositions (n + 1) + sqrtPositions n)⁻¹ = _
  have hle : sqrtPositions n ≤ sqrtPositions (n + 1) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ (n + 1))
  dsimp only
  rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
  have hpos : 0 < sqrtPositions (n + 1) + sqrtPositions n := by
    unfold sqrtPositions
    positivity
  rw [← one_div, div_eq_iff hpos.ne', mul_comm, ← sq_sub_sq]
  unfold sqrtPositions
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  push_cast
  ring

abbrev SquareRootStepsVanishButRangeUnbounded := note_339

theorem exercise_13_8_3 :
    (∀ x : ℕ → X, CauchySeq x →
      Tendsto (fun n => dist (x n) (x (n + 1))) atTop (𝓝 0)) ∧
    (∃ x : ℕ → ℝ, Tendsto (fun n => dist (x n) (x (n + 1))) atTop (𝓝 0) ∧
      ¬ CauchySeq x) := by
  refine ⟨fun x h => ?_, sqrtPositions, note_339.1, note_339.2.2⟩
  exact (((p872_l16 x).mp h).comp (tendsto_id.prod_atTop
    (tendsto_add_atTop_nat 1))).comp tendsto_atTop_diagonal

abbrev VanishingStepsAreNecessaryNotSufficient := @exercise_13_8_3

theorem note_340 (hu : CauchySeq u) (hv : CauchySeq v) :
    CauchySeq (fun n => dist (u n) (v n)) :=
  uniformContinuous_dist.comp_cauchySeq (hu.prodMk hv)

abbrev PairedDistancesAreCauchy := @note_340

theorem exercise_13_8_4 (hu : CauchySeq u) (hv : CauchySeq v) :
    ∃ d : ℝ, Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 d) :=
  cauchySeq_tendsto_of_complete (note_340 hu hv)

abbrev PairedDistancesConverge := @exercise_13_8_4

theorem note_341 (hu : CauchySeq u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k, ∀ m ≥ φ k, ∀ n ≥ φ k,
      dist (u m) (u n) < (1 / 2 : ℝ) ^ k := by
  apply extraction_forall_of_eventually' (P := fun k N => ∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < (1 / 2 : ℝ) ^ k)
  intro k
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ((1 / 2 : ℝ) ^ k) (by positivity)
  exact ⟨N, fun _ ht m hm n hn => hN m (ht.trans hm) n (ht.trans hn)⟩

abbrev GeometricCauchyTailIndices := @note_341

theorem exercise_13_8_5_a (hu : CauchySeq u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k,
      dist (u (φ (k + 1))) (u (φ k)) < (1 / 2 : ℝ) ^ k := by
  obtain ⟨φ, hm, ht⟩ := note_341 hu
  exact ⟨φ, hm, fun k => ht k _ (hm.monotone (Nat.le_succ _)) _ le_rfl⟩

abbrev SubsequenceWithGeometricSteps := @exercise_13_8_5_a

theorem exercise_13_8_5_b (hu : CauchySeq u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ k, dist (u (φ (k + 1))) (u (φ k)) < (1 / 2 : ℝ) ^ k) ∧
      Antitone (fun k => closedBall (u (φ (k + 1))) ((1 / 2 : ℝ) ^ k)) := by
  obtain ⟨φ, hm, hs⟩ := exercise_13_8_5_a hu
  refine ⟨φ, hm, hs, antitone_nat_of_succ_le fun k x hx => ?_⟩
  apply mem_closedBall.mpr
  refine (dist_triangle _ (u (φ (k + 1 + 1))) _).trans ?_
  refine (add_le_add (mem_closedBall.mp hx) (hs (k + 1)).le).trans ?_
  rw [pow_succ]
  linarith

abbrev SameSubsequenceHasNestedBalls := @exercise_13_8_5_b

theorem note_342 (hu : CauchySeq u) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {x : X} (h : Tendsto (u ∘ φ) atTop (𝓝 x)) : Tendsto u atTop (𝓝 x) :=
  tendsto_nhds_of_cauchySeq_of_subseq hu hφ h

abbrev CauchyConvergenceFromCofinalIndices := @note_342

theorem exercise_13_8_6 (hu : CauchySeq u) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {x : X} (h : Tendsto (u ∘ φ) atTop (𝓝 x)) : Tendsto u atTop (𝓝 x) :=
  note_342 hu hφ.tendsto_atTop h

abbrev CauchySubsequenceDeterminesLimit := @exercise_13_8_6

theorem note_343 :
    (∀ x : ℕ → X, Summable (fun n => dist (x n) (x (n + 1))) → CauchySeq x) ∧
    (∀ x : ℕ → X, CauchySeq x → ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Summable (fun n => dist (x (φ n)) (x (φ (n + 1))))) := by
  refine ⟨fun _ h => cauchySeq_of_summable_dist h, fun x h => ?_⟩
  obtain ⟨φ, hm, hs⟩ := exercise_13_8_5_a h
  refine ⟨φ, hm, Summable.of_nonneg_of_le (fun _ => dist_nonneg) ?_
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))⟩
  intro n
  rw [dist_comm]
  exact (hs n).le

abbrev SummableStepsAndCauchySubsequences := @note_343

theorem note_343_counterexample :
    ∃ x : ℕ → ℝ, CauchySeq x ∧ ¬ Summable (fun n => dist (x n) (x (n + 1))) := by
  let a (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let x (n : ℕ) : ℝ := (-1) ^ n * a n
  have ha (n : ℕ) : 0 ≤ a n := by unfold a; positivity
  have hx : Tendsto x atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (show Tendsto a atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).congr'
      (Eventually.of_forall fun n => ?_)
    simp [x, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (ha n)]
  refine ⟨x, hx.cauchySeq, fun h => Real.not_summable_one_div_natCast ?_⟩
  apply (summable_nat_add_iff 1).mp
  simp only [Nat.cast_add, Nat.cast_one]
  refine Summable.of_nonneg_of_le ha (fun n => ?_) h
  rw [Real.dist_eq, show x n - x (n + 1) = (-1) ^ n * (a n + a (n + 1)) by
    unfold x; rw [pow_succ]; ring]
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (add_nonneg (ha n) (ha (n + 1)))]
  exact le_add_of_nonneg_right (ha _)

abbrev AlternatingReciprocalsHaveInfiniteLength := note_343_counterexample

theorem exercise_13_8_7 (Y : Type*) [MetricSpace Y] :
    CompleteSpace Y ↔ ∀ x : ℕ → Y, Summable (fun n => dist (x n) (x (n + 1))) →
      ∃ y, Tendsto x atTop (𝓝 y) := by
  rw [definition_13_60_iff]
  constructor
  · exact fun h x hx => h x ((note_343 (X := Y)).1 x hx)
  · intro h x hx
    obtain ⟨φ, hm, hs⟩ := (note_343 (X := Y)).2 x hx
    obtain ⟨y, hy⟩ := h (x ∘ φ) hs
    exact ⟨y, exercise_13_8_6 hx hm hy⟩

abbrev CompleteIffFiniteLengthSequencesConverge := exercise_13_8_7

theorem note_344 {r : ℕ → ℝ} (hr : ∀ n, 0 ≤ r n) (ht : Tendsto r atTop (𝓝 0))
    (hd : Antitone (fun n => closedBall (u n) (r n))) : CauchySeq u := by
  refine cauchySeq_of_le_tendsto_0' r (fun n m h => ?_) ht
  rw [dist_comm]
  exact mem_closedBall.mp (hd h (mem_closedBall_self (hr m)))

abbrev ShrinkingNestedBallCentersAreCauchy := @note_344

private theorem shrinkingIntersection [CompleteSpace X] (s : ℕ → Set X)
    (hd : Antitone s) (hc : ∀ n, IsClosed (s n)) (hne : ∀ n, (s n).Nonempty)
    (ht : Tendsto (fun n => ediam (s n)) atTop (𝓝 0)) :
    ∃ x : X, (⋂ n, s n) = {x} := by
  choose z hz using hne
  have small (ε : ℝ) (hε : 0 < ε) :
      ∃ N, ∀ x ∈ s N, ∀ y ∈ s N, dist x y < ε := by
    obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
    refine ⟨N, fun x hx y hy => (ENNReal.ofReal_lt_ofReal_iff hε).mp ?_⟩
    rw [← edist_dist]
    exact (edist_le_ediam_of_mem hx hy).trans_lt hN
  have hcz : CauchySeq z := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := small ε hε
    exact ⟨N, fun m hm n hn => hN _ (hd hm (hz m)) _ (hd hn (hz n))⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcz
  have hxs : ∀ n, x ∈ s n := fun n => (hc n).mem_of_tendsto hx
    ((eventually_ge_atTop n).mono fun m hm => hd hm (hz m))
  refine ⟨x, Set.eq_singleton_iff_unique_mem.mpr ⟨mem_iInter.mpr hxs, ?_⟩⟩
  intro y hy
  by_contra hne'
  obtain ⟨N, hN⟩ := small _ (dist_pos.mpr hne')
  exact (lt_irrefl _) (hN y (mem_iInter.mp hy N) x (hxs N))

private theorem ballDiametersShrink (x : ℕ → X) {r : ℕ → ℝ} (ht : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => ediam (closedBall (x n) (r n))) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ENNReal.ofReal (r n + r n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (ht.add ht)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) (fun n => ediam_le_of_forall_dist_le fun a ha b hb => ?_)
  exact (dist_triangle_right a b (x n)).trans
    (add_le_add (mem_closedBall.mp ha) (mem_closedBall.mp hb))

theorem theorem_13_65 (Y : Type*) [MetricSpace Y] :
    CompleteSpace Y ↔ ∀ (x : ℕ → Y) (r : ℕ → ℝ), (∀ n, 0 ≤ r n) →
      Antitone (fun n => closedBall (x n) (r n)) → Tendsto r atTop (𝓝 0) →
      ∃ y : Y, (⋂ n, closedBall (x n) (r n)) = {y} := by
  constructor
  · intro h x r hr hd ht
    exact shrinkingIntersection _ hd (fun _ => isClosed_closedBall)
      (fun n => ⟨_, mem_closedBall_self (hr n)⟩) (ballDiametersShrink x ht)
  · intro h
    apply Metric.complete_of_cauchySeq_tendsto
    intro x hx
    obtain ⟨φ, hm, _, hd⟩ := exercise_13_8_5_b hx
    have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨y, hy⟩ := h (fun n => x (φ (n + 1))) (fun n => (1 / 2 : ℝ) ^ n)
      (fun n => by positivity) hd ht
    have hy' : y ∈ ⋂ n, closedBall (x (φ (n + 1))) ((1 / 2 : ℝ) ^ n) := by
      rw [hy]
      exact mem_singleton y
    have hmem := mem_iInter.mp hy'
    refine ⟨y, note_342 hx (hm.tendsto_atTop.comp (tendsto_add_atTop_nat 1)) ?_⟩
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    exact ((dist_comm _ y).trans_le (mem_closedBall.mp (hmem n))).trans_lt hn

abbrev CantorNestedClosedBallCriterion := theorem_13_65

abbrev exercise_13_8_8 := theorem_13_65
abbrev ProveCantorBallCriterion := exercise_13_8_8

/-- Mathlib extends the diameter of §13.5(5) to the empty set. The
intersection assertion would be false on this larger domain. -/
theorem p876_l25_empty :
    CompleteSpace ℝ ∧ Antitone (fun _ : ℕ => (∅ : Set ℝ)) ∧
      (∀ _ : ℕ, IsClosed (∅ : Set ℝ)) ∧
      Tendsto (fun _ : ℕ => ediam (∅ : Set ℝ)) atTop (𝓝 0) ∧
      ¬ ∃ x : ℝ, (⋂ _ : ℕ, (∅ : Set ℝ)) = {x} := by
  refine ⟨inferInstance, fun _ _ _ => le_rfl, fun _ => isClosed_empty, ?_, ?_⟩
  · simpa only [ediam_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0))
  · rintro ⟨x, he⟩
    have hx : x ∈ ⋂ _ : ℕ, (∅ : Set ℝ) := he ▸ mem_singleton x
    exact (mem_iInter.mp hx 0).elim

abbrev EmptySetsObstructExtendedCantorCriterion := p876_l25_empty

theorem p876_l25 (Y : Type*) [MetricSpace Y] :
    CompleteSpace Y ↔ ∀ s : ℕ → Set Y, Antitone s → (∀ n, IsClosed (s n)) →
      (∀ n, (s n).Nonempty) → Tendsto (fun n => ediam (s n)) atTop (𝓝 0) →
      ∃ y : Y, (⋂ n, s n) = {y} := by
  refine ⟨fun _ => shrinkingIntersection, fun h => (theorem_13_65 Y).mpr ?_⟩
  exact fun x r hr hd ht => h _ hd (fun _ => isClosed_closedBall)
    (fun n => ⟨_, mem_closedBall_self (hr n)⟩) (ballDiametersShrink x ht)

abbrev CantorNestedNonemptyClosedSetCriterion := p876_l25

theorem separatedPointsComplete (h : ∀ x y : X, x ≠ y → 1 ≤ dist x y) :
    CompleteSpace X := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro x hx
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hx 1 zero_lt_one
  refine ⟨x N, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  symm
  by_contra hne
  exact (h _ _ hne).not_gt (hN n hn)

theorem exercise_13_8_9 [Nonempty X] (h : ∀ x y : X, x ≠ y → dist x y = 1) :
    CompleteSpace X :=
  separatedPointsComplete fun x y hxy => (h x y hxy).ge

abbrev DiscreteMetricIsComplete := @exercise_13_8_9

end Bruckner.ElementaryRealAnalysis.Chapter13
