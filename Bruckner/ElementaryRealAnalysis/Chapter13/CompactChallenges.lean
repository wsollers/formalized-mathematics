import Bruckner.ElementaryRealAnalysis.Chapter13.CompactChallengesMetric
import Bruckner.ElementaryRealAnalysis.Chapter13.CompactUniform
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricExamples
import Mathlib.Topology.MetricSpace.Completion

/-! §13.15, Problems 6–8 and Note 382. The discrete example uses zero
as the index of the first counting number. In the compact orbit the
zeroth iterate is the starting point; the sequence starts at `f x`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter Function Metric UniformSpace
open scoped Topology

variable {X : Type*} [MetricSpace X]

theorem note_382 (hX : IsCompact (Set.univ : Set X)) {f : X → X} (hf : Isometry f) (x : X) :
    (∀ n m : ℕ, dist x (f^[n] x) = dist (f^[m] x) (f^[n + m] x)) ∧
    (∃ (a : X) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k => f^[φ k + 1] x) atTop (𝓝 a)) ∧
    infDist x (range f) = 0 := by
  have shift (n m : ℕ) : dist x (f^[n] x) = dist (f^[m] x) (f^[n + m] x) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.add_succ n m, iterate_succ_apply' f m x, iterate_succ_apply' f (n + m) x, hf.dist_eq]
      exact ih
  let u := fun n : ℕ => f^[n + 1] x
  obtain ⟨a, _, φ, hφ, hu⟩ := hX.tendsto_subseq (x := u) fun _ => mem_univ _
  refine ⟨shift, ⟨a, φ, hφ, hu⟩, le_antisymm ?_ infDist_nonneg⟩
  by_contra h
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu.cauchySeq _ (lt_of_not_ge h)
  have hlt : φ N < φ (N + 1) := hφ (Nat.lt_succ_self N)
  let n := φ (N + 1) - (φ N + 1)
  have he : (n + 1) + (φ N + 1) = φ (N + 1) + 1 := by
    dsimp [n]
    omega
  have hmem : f^[n + 1] x ∈ range f :=
    ⟨f^[n] x, (iterate_succ_apply' f n x).symm⟩
  have hle : infDist x (range f) ≤ dist x (f^[n + 1] x) := infDist_le_dist_of_mem hmem
  rw [shift (n + 1) (φ N + 1), he] at hle
  exact (hN N le_rfl (N + 1) (Nat.le_succ N)).not_ge hle

abbrev CompactIsometryOrbitReturnsArbitrarilyClose := @note_382

theorem exercise_13_15_6 :
    (∃ m : MetricSpace ℕ,
      (∀ a b, @dist ℕ m.toDist a b = if a = b then 0 else 1) ∧
      (let e := @PseudoMetricSpace.toPseudoEMetricSpace ℕ m.toPseudoMetricSpace
       @Isometry ℕ ℕ e e Nat.succ) ∧ ¬ Surjective Nat.succ) ∧
    (IsCompact (Set.univ : Set X) → ∀ f : X → X, Isometry f → Surjective f) := by
  constructor
  · let m := metricOfLaws (example_13_3 ℕ)
    refine ⟨m, fun _ _ => rfl, ?_, fun hs => ?_⟩
    · apply (@isometry_iff_dist_eq ℕ ℕ m.toPseudoMetricSpace m.toPseudoMetricSpace Nat.succ).mpr
      intro a b
      change (if a.succ = b.succ then (0 : ℝ) else 1) = if a = b then 0 else 1
      simp
    · obtain ⟨n, hn⟩ := hs 0
      exact Nat.succ_ne_zero n hn
  · intro hX f hf x
    have hc : IsClosed (range f) := by
      rw [← image_univ]
      exact (hX.image hf.continuous).isClosed
    exact (hc.mem_iff_infDist_zero ⟨f x, x, rfl⟩).mpr (note_382 hX hf x).2.2

abbrev SelfIsometryMayMissPointsButNotOnCompactSpaces := @exercise_13_15_6

private theorem completeOfMaxima
    (h : ∀ f : X → ℝ, Continuous f → ∃ x, ∀ y, f y ≤ f x) : CompleteSpace X := by
  suffices hs : Surjective ((↑) : X → Completion X) from
    ((Completion.isUniformInducing_coe X).completeSpace_congr hs).mpr inferInstance
  intro y
  obtain ⟨x, hx⟩ := h (fun x => -dist (x : Completion X) y)
    (((Completion.continuous_coe X).dist continuous_const).neg)
  have hmin : dist (x : Completion X) y ≤ dist y y :=
    Completion.induction_on (p := fun z => dist (x : Completion X) y ≤ dist z y) y
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
      (fun a => neg_le_neg_iff.mp (hx a))
  rw [dist_self] at hmin
  exact ⟨x, dist_le_zero.mp hmin⟩

theorem exercise_13_15_7
    (h : ∀ f : X → ℝ, Continuous f → ∃ x, ∀ y, f y ≤ f x) :
    IsCompact (Set.univ : Set X) := by
  apply exercise_13_15_9.mpr
  intro ρ htop
  apply @completeOfMaxima X ρ
  rw [htop]
  exact h

abbrev UniversalMaximumAttainmentForcesCompactness := @exercise_13_15_7

private theorem discreteWitness [Infinite X] (hd : ∀ x y : X, x ≠ y → dist x y = 1) :
    (∀ g : X → ℝ, UniformContinuous g) ∧ ¬ IsCompact (Set.univ : Set X) := by
  letI : DiscreteTopology X :=
    DiscreteTopology.of_forall_le_dist zero_lt_one fun x y h => (hd x y h).ge
  exact ⟨fun g => (exercise_13_12_12 hd g).2,
    fun hc => Set.infinite_univ hc.finite_of_discrete⟩

theorem exercise_13_15_8 :
    ((∀ f : X → ℝ, Continuous f → UniformContinuous f) → CompleteSpace X) ∧
    (∃ m : MetricSpace ℕ, (∀ g : ℕ → ℝ, @UniformContinuous ℕ ℝ m.toUniformSpace inferInstance g) ∧
      ¬ @IsCompact ℕ m.toUniformSpace.toTopologicalSpace univ) := by
  constructor
  · intro h
    suffices hs : Surjective ((↑) : X → Completion X) from
      ((Completion.isUniformInducing_coe X).completeSpace_congr hs).mpr inferInstance
    intro y
    by_contra hmiss
    have hn (x : X) : dist (x : Completion X) y ≠ 0 :=
      fun he => hmiss ⟨x, eq_of_dist_eq_zero he⟩
    let f : X → ℝ := fun x => (dist (x : Completion X) y)⁻¹
    have hu : UniformContinuous f :=
      h f (((Completion.continuous_coe X).dist continuous_const).inv₀ hn)
    have hprod : dist y y * Completion.extension f y = 1 := by
      refine Completion.ext' (f := fun z => dist z y * Completion.extension f z)
        (g := fun _ => (1 : ℝ)) ((continuous_id.dist continuous_const).mul
          Completion.continuous_extension) continuous_const ?_ y
      intro x
      rw [Completion.extension_coe hu]
      exact mul_inv_cancel₀ (hn x)
    simpa using hprod
  · let m := metricOfLaws (example_13_3 ℕ)
    exact ⟨m, @discreteWitness ℕ m inferInstance (fun _ _ h => if_neg h)⟩

abbrev UniversalUniformContinuityForcesCompletenessButNotCompactness := @exercise_13_15_8

end Bruckner.ElementaryRealAnalysis.Chapter13
