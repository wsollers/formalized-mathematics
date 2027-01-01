import Vasudeva.MetricSpaces.Chapter05.Local
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.Order.MonotoneConvergence

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter05
open Set Filter Topology Function
variable {X : Type*} [MetricSpace X] {T : X → X}

theorem exercise_5_6_11_limit [CompactSpace X] {u : ℕ → X} {x : X}
    (unique : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ y, Tendsto (u ∘ φ) atTop (𝓝 y) → y = x) :
    Tendsto u atTop (𝓝 x) := by
  apply tendsto_of_subseq_tendsto
  intro indices cofinal
  obtain ⟨first, _, ordered⟩ := strictMono_subseq_of_tendsto_atTop cofinal
  obtain ⟨y, refinement, increasing, converges⟩ :=
    (theorem_5_2_2 X).mp inferInstance (u ∘ (indices ∘ first))
  have same := unique _ (ordered.comp increasing) y converges
  exact ⟨first ∘ refinement, same ▸ converges⟩
abbrev OneSubsequenceLimitSuffices := @exercise_5_6_11_limit

def excursions (n : ℕ) := if n % 2 = 0 then 0 else n

theorem exercise_5_6_11_example :
    ¬CompactSpace ℕ ∧
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (excursions ∘ φ) atTop (𝓝 0)) ∧
    (∀ φ : ℕ → ℕ, StrictMono φ → ∀ y, Tendsto (excursions ∘ φ) atTop (𝓝 y) → y = 0) ∧
    ¬Tendsto excursions atTop (𝓝 0) := by
  have unique (φ : ℕ → ℕ) (ordered : StrictMono φ) (y : ℕ)
      (limit : Tendsto (excursions ∘ φ) atTop (𝓝 y)) : y = 0 := by
    obtain ⟨n, same, large⟩ := ((limit.eventually
      ((isOpen_discrete {y}).mem_nhds (mem_singleton y))).and
        (ordered.tendsto_atTop.eventually (eventually_gt_atTop y))).exists
    change excursions (φ n) = y at same
    unfold excursions at same
    split at same <;> omega
  have fails : ¬Tendsto excursions atTop (𝓝 0) := by
    intro limit
    obtain ⟨N, tail⟩ := eventually_atTop.mp
      (limit.eventually ((isOpen_discrete {0}).mem_nhds (mem_singleton 0)))
    have same : excursions (2*N+1) = 0 := tail _ (by omega)
    unfold excursions at same
    split at same <;> omega
  exact ⟨fun compact => fails (exercise_5_6_11_limit unique),
    ⟨fun n => 2*n, fun _ _ earlier => Nat.mul_lt_mul_of_pos_left earlier (by decide : 0 < 2),
      tendsto_const_nhds.congr' (Eventually.of_forall fun n => by
        simp [excursions, Function.comp_def])⟩, unique, fails⟩
abbrev UnboundedExcursionsReturnToZero := exercise_5_6_11_example

def p204_l33 (T : X → X) := ∀ x y, x ≠ y → dist (T x) (T y) < dist x y
abbrev StrictlyDistanceDecreasing := @p204_l33

private lemma nonexpansive (shrinks : p204_l33 T) (x y : X) :
    dist (T x) (T y) ≤ dist x y := by
  by_cases equal : x = y
  · simp [equal]
  exact (shrinks x y equal).le

theorem p204_l36 (shrinks : p204_l33 T) :
    UniformContinuous (fun x => dist x (T x)) :=
  uniformContinuous_id.dist (LipschitzWith.mk_one (nonexpansive shrinks)).uniformContinuous
abbrev DisplacementUniformlyContinuous := @p204_l36

theorem exercise_5_6_13 [Nonempty X] [CompactSpace X] (shrinks : p204_l33 T) :
    ∃! x, T x = x := by
  obtain ⟨x, _, minimal⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (p204_l36 shrinks).continuous.continuousOn
  have fixed : T x = x := by
    by_contra moves
    exact (shrinks x (T x) (Ne.symm moves)).not_ge (minimal (mem_univ (T x)))
  refine ⟨x, fixed, fun y stable => ?_⟩
  by_contra distinct
  have smaller := shrinks y x distinct
  rw [stable, fixed] at smaller
  exact lt_irrefl _ smaller
abbrev CompactStrictContractionFixedPoint := @exercise_5_6_13

theorem p204_l44_counterexample :
    let T : Unit → Unit := id
    p204_l33 T ∧ T () = () ∧ ¬ dist (T^[2] ()) () < dist (T ()) () := by
  simp [p204_l33]
abbrev StationaryOrbitCannotStrictlyDecrease := p204_l44_counterexample

-- Strict only before the fixed point is reached, because of Errata Vasudeva-029.
theorem p204_l44_corrected (shrinks : p204_l33 T) {x : X} (fixed : T x = x) (start : X) :
    let error := fun n : ℕ => dist (T^[n] start) x
    Antitone error ∧ (∀ n, T^[n] start ≠ x → error (n+1) < error n) ∧
      Tendsto error atTop (𝓝 (⨅ n, error n)) := by
  intro error
  have descending : Antitone error := antitone_nat_of_succ_le fun n => by
    simpa [error, iterate_succ_apply', fixed] using nonexpansive shrinks (T^[n] start) x
  refine ⟨descending, fun n different => ?_, tendsto_atTop_ciInf descending ⟨0, ?_⟩⟩
  · simpa [error, iterate_succ_apply', fixed] using shrinks _ _ different
  rintro _ ⟨i, rfl⟩
  exact dist_nonneg
abbrev OrbitErrorsDecreaseUntilFixed := @p204_l44_corrected

theorem p205_l01 (shrinks : p204_l33 T) {x : X} (fixed : T x = x) (start : X)
    {φ : ℕ → ℕ} (ordered : StrictMono φ) {y : X}
    (limit : Tendsto (fun n => T^[φ n] start) atTop (𝓝 y)) : y = x := by
  have errors := (p204_l44_corrected shrinks fixed start).2.2
  have regular := (LipschitzWith.mk_one (nonexpansive shrinks)).continuous
  have sameError := tendsto_nhds_unique (limit.dist (tendsto_const_nhds (x := x)))
    (errors.comp ordered.tendsto_atTop)
  have shifted := errors.comp ((tendsto_add_atTop_nat 1).comp ordered.tendsto_atTop)
  have nextError : dist (T y) x = ⨅ n : ℕ, dist (T^[n] start) x := by
    apply tendsto_nhds_unique (((regular.tendsto y).comp limit).dist tendsto_const_nhds)
    simpa only [Function.comp_def, iterate_succ_apply'] using shifted
  by_contra different
  have smaller := shrinks y x different
  rw [fixed, sameError, nextError] at smaller
  exact lt_irrefl _ smaller
abbrev ClusterPointMustBeFixed := @p205_l01

theorem exercise_5_6_14 [CompactSpace X] (shrinks : p204_l33 T) (start : X) :
    ∃ x, (T x = x ∧ ∀ y, T y = y → y = x) ∧
      Tendsto (fun n : ℕ => T^[n+1] start) atTop (𝓝 x) := by
  letI : Nonempty X := ⟨start⟩
  obtain ⟨x, fixed, unique⟩ := exercise_5_6_13 shrinks
  have orbit : Tendsto (fun n : ℕ => T^[n] start) atTop (𝓝 x) :=
    exercise_5_6_11_limit fun _ ordered _ limit => p205_l01 shrinks fixed start ordered limit
  exact ⟨x, ⟨fixed, unique⟩, orbit.comp (tendsto_add_atTop_nat 1)⟩
abbrev IterateToUniqueFixedPoint := @exercise_5_6_14

end Vasudeva.MetricSpaces.Chapter05
