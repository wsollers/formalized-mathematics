import Laures.ABasicCourseInTopology.Chapter04.Covers
import Mathlib.Topology.MetricSpace.Completion
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Bornology
import Mathlib.Topology.Sequences

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Set Topology TopologicalSpace Filter Metric
universe u
variable {M : Type u} [MetricSpace M] {J : Type*}

def definition_4_1_8 (U : J → Set M) (δ : ℝ) : Prop :=
  definition_4_1_1_cover U ∧ 0 < δ ∧ ∀ x, ∃ i, ball x δ ⊆ U i
abbrev LebesgueNumber := @definition_4_1_8

theorem figure_4_2 {U : J → Set M} {δ : ℝ} (h : definition_4_1_8 U δ)
    {A : Set M} {x : M} (ha : ∀ y ∈ A, dist y x < δ) : ∃ i, A ⊆ U i := by
  obtain ⟨i, hi⟩ := h.2.2 x
  exact ⟨i, fun y hy => hi (ha y hy)⟩
abbrev SmallCellsRefineCover := @figure_4_2

theorem definition_4_1_9 (M : Type*) [MetricSpace M] :
    TotallyBounded (univ : Set M) ↔
      ∀ ε > 0, ∃ E : Set M, E.Finite ∧ univ ⊆ ⋃ x ∈ E, ball x ε :=
  Metric.totallyBounded_iff
abbrev FiniteBallNets := definition_4_1_9

def p067_l30 (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ f : X → ℝ, Continuous f → Bornology.IsBounded (range f)
abbrev Pseudocompact := p067_l30

private def graphAtHeight (a : ℕ → M) (n : ℕ) : M × ℝ := (a n, 1 / (n + 1 : ℝ))

private theorem cluster_of_zero {a : ℕ → M} {x : M}
    (h : infDist (x, (0 : ℝ)) (range (graphAtHeight a)) = 0) : MapClusterPt x atTop a := by
  have hcl := (mem_closure_iff_infDist_zero (range_nonempty (graphAtHeight a))).mpr h
  apply mapClusterPt_atTop_iff_forall_mem_closure.mpr
  intro N
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_, ⟨n, rfl⟩, hn⟩ := Metric.mem_closure_iff.mp hcl
    (min ε (1 / (N + 1 : ℝ))) (lt_min hε (by positivity))
  rw [Prod.dist_eq, max_lt_iff] at hn
  have he : 1 / (n + 1 : ℝ) < 1 / (N + 1 : ℝ) := by
    simpa [graphAtHeight, Real.dist_eq, abs_of_pos (show 0 < (n : ℝ) + 1 by positivity)]
      using hn.2.trans_le (min_le_right _ _)
  have hN : N ≤ n := by
    by_contra! hlt
    exact he.not_ge (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hlt.le 1))
  exact ⟨a n, ⟨n, hN, rfl⟩, hn.1.trans_le (min_le_left _ _)⟩

private theorem compact_of_pseudocompact (h : Pseudocompact M) : CompactSpace M := by
  apply compactSpace_iff_seqCompactSpace.mpr
  constructor
  intro a _
  suffices ∃ x, MapClusterPt x atTop a by
    obtain ⟨x, hx⟩ := this
    exact ⟨x, mem_univ _, hx.tendsto_subseq⟩
  by_contra! ha
  let g (x : M) := infDist (x, (0 : ℝ)) (range (graphAtHeight a))
  have gp (x : M) : 0 < g x :=
    lt_of_le_of_ne infDist_nonneg fun e => ha x (cluster_of_zero e.symm)
  have gc : Continuous g := (continuous_infDist_pt _).comp (continuous_id.prodMk continuous_const)
  obtain ⟨B, hB⟩ := (h (fun x => 1 / g x)
    (continuous_const.div gc fun x => (gp x).ne')).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have hub : g (a n) ≤ 1 / (n + 1 : ℝ) := by
    have he := infDist_le_dist_of_mem (x := (a n, (0 : ℝ)))
      (mem_range_self (f := graphAtHeight a) n)
    refine he.trans ?_
    rw [Prod.dist_eq]
    apply max_le
    · change dist (a n) (a n) ≤ _
      rw [dist_self]
      positivity
    · simp [graphAtHeight, Real.dist_eq, abs_of_pos (show 0 < (n : ℝ) + 1 by positivity)]
  have hlo := one_div_le_one_div_of_le (gp _) hub
  rw [one_div_one_div] at hlo
  have hhi : 1 / g (a n) ≤ B := hB ⟨a n, rfl⟩
  linarith

def NetsAndNumbers (M : Type u) [MetricSpace M] : Prop :=
  TotallyBounded (univ : Set M) ∧
  ∀ {I : Type u} (U : I → Set M), definition_4_1_1_cover U → ∃ δ, definition_4_1_8 U δ

theorem theorem_4_1_10 (M : Type u) [MetricSpace M] :
    (CompactSpace M ↔ Pseudocompact M) ∧ (CompactSpace M ↔ NetsAndNumbers M) := by
  refine ⟨⟨fun _ _ hf => (isCompact_range hf).isBounded, compact_of_pseudocompact⟩, ?_⟩
  constructor
  · intro hc
    refine ⟨isCompact_univ.totallyBounded, ?_⟩
    intro I U hU
    obtain ⟨δ, hd, h⟩ := lebesgue_number_lemma_of_metric isCompact_univ hU.1 hU.2
    exact ⟨δ, hU, hd, fun x => h x (mem_univ x)⟩
  · rintro ⟨ht, hl⟩
    apply (definition_4_1_1 M).mpr
    intro I U hU
    obtain ⟨δ, _, hd, hδ⟩ := hl U hU
    obtain ⟨E, he, hs⟩ := Metric.totallyBounded_iff.mp ht δ hd
    choose j hj using hδ
    refine ⟨(he.image j).toFinset, hU, ?_⟩
    intro y hy
    obtain ⟨x, hx, hxy⟩ := mem_iUnion₂.mp (hs hy)
    exact mem_iUnion₂.mpr ⟨j x, (he.image j).mem_toFinset.mpr ⟨x, hx, rfl⟩, hj x hxy⟩
abbrev MetricCompactnessCriteria := theorem_4_1_10

abbrev p068_l33 (X : Type*) [TopologicalSpace X] := SeqCompactSpace X
abbrev SequentialCompactness := p068_l33

theorem p069_l26 {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X] :
    SeqCompactSpace X := inferInstance
abbrev CompactFirstCountable := @p069_l26

theorem p070_l04 {X : Type*} [TopologicalSpace X] [CompactSpace X] (a : ℕ → X) :
    ∃ x, MapClusterPt x atTop a := exists_clusterPt_of_compactSpace (map a atTop)
abbrev ClusterInCompactSpace := @p070_l04

theorem p070_l10 {X : Type*} [TopologicalSpace X] [SeqCompactSpace X] : Pseudocompact X :=
  fun _ hf => (IsSeqCompact.range hf.seqContinuous).isCompact.isBounded
abbrev SequentialImpliesPseudocompact := @p070_l10

theorem p070_l14 : CompactSpace M ↔ SeqCompactSpace M := compactSpace_iff_seqCompactSpace
abbrev MetricSequentialCriterion := @p070_l14

theorem p071_l17 (a : ℕ → M) : CauchySeq a ↔
    ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, dist (a m) (a n) < ε := Metric.cauchySeq_iff
abbrev MetricCauchySequences := @p071_l17

theorem p071_l20 : CompleteSpace M ↔
    ∀ a : ℕ → M, CauchySeq a → ∃ x, Tendsto a atTop (𝓝 x) :=
  ⟨fun _ _ h => cauchySeq_tendsto_of_complete h, Metric.complete_of_cauchySeq_tendsto⟩
abbrev MetricCompleteness := @p071_l20

open UniformSpace (Completion)

theorem exercise_4_1_72_subsequence :
    TotallyBounded (univ : Set M) ↔
      ∀ a : ℕ → M, ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (a ∘ φ) := by
  constructor
  · intro ht a
    let e : M → Completion M := (↑)
    have he : Isometry e := Completion.coe_isometry
    have hc := (ht.image he.uniformContinuous).closure.isCompact_of_isClosed isClosed_closure
    obtain ⟨x, _, φ, hm, hφ⟩ := hc.tendsto_subseq (x := e ∘ a)
      (fun n => subset_closure (mem_image_of_mem e (mem_univ (a n))))
    refine ⟨φ, hm, Metric.cauchySeq_iff.mpr fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ.cauchySeq ε hε
    exact ⟨N, fun m hm n hn => by simpa [Function.comp_def, he.dist_eq] using hN m hm n hn⟩
  · intro h
    rw [Metric.totallyBounded_iff]
    intro ε hε
    by_contra ht
    have aux : ∀ s : Set M, s.Finite → ∃ x : M, ∀ y ∈ s, ε ≤ dist x y := by
      intro s hs
      have hmiss : ¬ univ ⊆ ⋃ y ∈ s, ball y ε := fun hcov => ht ⟨s, hs, hcov⟩
      obtain ⟨x, _, hx⟩ := Set.not_subset.mp hmiss
      exact ⟨x, fun y hy => le_of_not_gt fun hd => hx (mem_iUnion₂.mpr ⟨y, hy, hd⟩)⟩
    obtain ⟨a, ha⟩ := seq_of_forall_finite_exists aux
    obtain ⟨φ, hm, hc⟩ := h a
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc ε hε
    exact (ha (φ (N + 1)) _ ⟨φ N, hm (Nat.lt_succ_self N), rfl⟩).not_gt
      (hN (N + 1) (Nat.le_succ N) N le_rfl)
abbrev CauchyExtraction := @exercise_4_1_72_subsequence

theorem exercise_4_1_72_compact :
    CompactSpace M ↔ TotallyBounded (univ : Set M) ∧ CompleteSpace M := by
  rw [← isCompact_univ_iff, isCompact_iff_totallyBounded_isComplete,
    completeSpace_iff_isComplete_univ]
abbrev CompleteAndTotallyBounded := @exercise_4_1_72_compact

end Laures.ABasicCourseInTopology.Chapter04
