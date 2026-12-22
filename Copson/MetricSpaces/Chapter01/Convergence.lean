import Copson.MetricSpaces.Chapter01.Limits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.MetricSpace.Cauchy

noncomputable section
open Filter Topology Set
namespace Copson.MetricSpaces.Chapter01

variable {terms : ℕ → ℝ}

theorem p020_l20 (lower : BddBelow (range terms)) (upper : BddAbove (range terms)) :
    (Monotone terms → Tendsto terms atTop (𝓝 (⨆ n, terms n))) ∧
    (Antitone terms → Tendsto terms atTop (𝓝 (⨅ n, terms n))) :=
  ⟨fun increasing => tendsto_atTop_ciSup increasing upper,
   fun decreasing => tendsto_atTop_ciInf decreasing lower⟩
abbrev MonotoneConvergence := @p020_l20

private lemma tailUpper (upper : BddAbove (range terms)) :
    IsBoundedUnder (· ≤ ·) atTop terms := by
  obtain ⟨bound, all⟩ := upper
  exact isBoundedUnder_of ⟨bound, fun n => all (mem_range_self n)⟩

private lemma tailLower (lower : BddBelow (range terms)) :
    IsBoundedUnder (· ≥ ·) atTop terms := by
  obtain ⟨bound, all⟩ := lower
  exact isBoundedUnder_of ⟨bound, fun n => all (mem_range_self n)⟩

theorem p021_l02 (lower : BddBelow (range terms)) (upper : BddAbove (range terms)) :
    IsGLB {bound : ℝ | {n | bound < terms n}.Finite} (limsup terms atTop) := by
  have criterion (bound : ℝ) :
      {n | bound < terms n}.Finite ↔ ∀ᶠ n in atTop, terms n ≤ bound := by
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite]
    simp only [not_le]
  simp only [criterion, Filter.limsup_eq]
  obtain ⟨lo, below⟩ := lower
  obtain ⟨hi, above⟩ := upper
  apply isGLB_csInf
  · exact ⟨hi, Eventually.of_forall fun n => above (mem_range_self n)⟩
  · refine ⟨lo, fun bound member => ?_⟩
    obtain ⟨n, atIndex⟩ := (show ∀ᶠ n in atTop, terms n ≤ bound from member).exists
    exact (below (mem_range_self n)).trans atIndex
abbrev LimsupByFiniteExceedances := @p021_l02

theorem p021_l06 (lower : BddBelow (range terms)) (upper : BddAbove (range terms))
    {ε : ℝ} (positive : 0 < ε) :
    {n | limsup terms atTop + ε < terms n}.Finite ∧
      {n | limsup terms atTop - ε < terms n}.Infinite := by
  constructor
  · have small := eventually_lt_of_limsup_lt
      (lt_add_of_pos_right (limsup terms atTop) positive) (tailUpper upper)
    rw [← Nat.cofinite_eq_atTop, eventually_cofinite, Nat.cofinite_eq_atTop] at small
    exact small.subset fun _ large => not_lt_of_ge (le_of_lt large)
  · exact Nat.frequently_atTop_iff_infinite.mp
      (frequently_lt_of_lt_limsup (tailLower lower).isCoboundedUnder_le
        (sub_lt_self _ positive))
abbrev LimsupThresholds := @p021_l06

private def nearAt (terms : ℕ → ℝ) (step index : ℕ) :=
  dist (terms index) (limsup terms atTop) < 1 / ((step : ℝ) + 1)

theorem p021_l08 (lower : BddBelow (range terms)) (upper : BddAbove (range terms)) :
    ∃ indices : ℕ → ℕ, StrictMono indices ∧
      IsLeast {index | nearAt terms 0 index} (indices 0) ∧
      (∀ n, IsLeast {index | indices n < index ∧ nearAt terms (n + 1) index} (indices (n + 1))) ∧
      (∀ n : ℕ, limsup terms atTop - 1 / ((n : ℝ) + 1) < terms (indices n) ∧
        terms (indices n) < limsup terms atTop + 1 / ((n : ℝ) + 1)) ∧
      Tendsto (terms ∘ indices) atTop (𝓝 (limsup terms atTop)) := by
  classical
  have cluster : MapClusterPt (limsup terms atTop) atTop terms :=
    MapClusterPt.limsup (tailLower lower).isCoboundedUnder_le (tailUpper upper)
  have found (step start : ℕ) : ∃ index, start ≤ index ∧ nearAt terms step index :=
    frequently_atTop.mp (cluster.frequently (Metric.ball_mem_nhds _ (by positivity :
      0 < 1 / ((step : ℝ) + 1)))) start
  let indices : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (Nat.find (found 0 0))
    (fun n previous => Nat.find (found (n + 1) (previous + 1)))
  have step (n : ℕ) : indices n < indices (n + 1) ∧ nearAt terms (n + 1) (indices (n + 1)) :=
    Nat.find_spec (found (n + 1) (indices n + 1))
  have near (n : ℕ) : nearAt terms n (indices n) := by
    cases n with
    | zero => exact (Nat.find_spec (found 0 0)).2
    | succ n => exact (step n).2
  refine ⟨indices, strictMono_nat_of_lt_succ fun n => (step n).1,
    ⟨near 0, fun index member => Nat.find_min' (found 0 0) ⟨Nat.zero_le _, member⟩⟩,
    fun n => ⟨step n, fun _ member => Nat.find_min' (found (n + 1) (indices n + 1)) member⟩,
    ?_, ?_⟩
  · intro n
    have error := near n
    rw [nearAt, Real.dist_eq, abs_lt] at error
    constructor <;> linarith [error.1, error.2]
  · apply tendsto_iff_dist_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg) (fun n => (near n).le)
abbrev LeastIndexLimsupSelection := @p021_l08

theorem p020_l30 (lower : BddBelow (range terms)) (upper : BddAbove (range terms)) :
    ∃ selected limit, p005_l10 terms selected ∧ Tendsto selected atTop (𝓝 limit) := by
  obtain ⟨indices, increasing, _, _, _, converges⟩ := p021_l08 lower upper
  exact ⟨_, _, ⟨indices, increasing, rfl⟩, converges⟩
abbrev BoundedSubsequence := @p020_l30

theorem p021_l17 (upper : BddAbove (range terms)) {indices : ℕ → ℕ}
    (increasing : StrictMono indices) {limit : ℝ}
    (converges : Tendsto (terms ∘ indices) atTop (𝓝 limit)) : limit ≤ limsup terms atTop :=
  (MapClusterPt.of_comp increasing.tendsto_atTop converges.mapClusterPt).le_limsup (tailUpper upper)
abbrev SubsequenceUpperLimit := @p021_l17

theorem p021_l20 (lower : BddBelow (range terms)) (upper : BddAbove (range terms)) :
    (∃ indices : ℕ → ℕ, StrictMono indices ∧
      Tendsto (terms ∘ indices) atTop (𝓝 (liminf terms atTop))) ∧
    ∀ indices : ℕ → ℕ, StrictMono indices → ∀ limit : ℝ,
      Tendsto (terms ∘ indices) atTop (𝓝 limit) → liminf terms atTop ≤ limit := by
  have cluster : MapClusterPt (liminf terms atTop) atTop terms :=
    MapClusterPt.liminf (tailUpper upper).isCoboundedUnder_ge (tailLower lower)
  refine ⟨cluster.tendsto_subseq, ?_⟩
  intro indices increasing limit convergence
  exact (MapClusterPt.of_comp increasing.tendsto_atTop convergence.mapClusterPt).liminf_le
    (tailLower lower)
abbrev LeastSubsequenceLimit := @p021_l20

theorem p021_l25 (lower : BddBelow (range terms)) (upper : BddAbove (range terms)) (limit : ℝ) :
    Tendsto terms atTop (𝓝 limit) ↔ limsup terms atTop = limit ∧ liminf terms atTop = limit :=
  ⟨fun convergence => ⟨convergence.limsup_eq, convergence.liminf_eq⟩, fun both =>
    tendsto_of_liminf_eq_limsup both.2 both.1 (tailUpper upper) (tailLower lower)⟩
abbrev EqualExtremeLimits := @p021_l25

theorem p021_l28 (terms : ℕ → ℝ) : CauchySeq terms ↔
    ∀ ε > 0, ∃ start, ∀ n ≥ start, ∀ m > n, |terms m - terms n| < ε := by
  rw [Metric.cauchySeq_iff]
  constructor
  · intro control ε positive
    obtain ⟨start, bound⟩ := control ε positive
    exact ⟨start, fun n late m later => by
      simpa only [Real.dist_eq] using bound m (late.trans later.le) n late⟩
  · intro control ε positive
    obtain ⟨start, bound⟩ := control ε positive
    refine ⟨start, fun m lateM n lateN => ?_⟩
    rcases lt_trichotomy n m with earlier | rfl | later
    · rw [Real.dist_eq]; exact bound n lateN m earlier
    · simpa using positive
    · rw [dist_comm, Real.dist_eq]; exact bound m lateM n later
abbrev CauchyTailPairs := p021_l28

theorem p022_l12 (cauchy : CauchySeq terms) :
    (∀ ε > 0, ∃ start, ∀ m > start, |terms m| < |terms start| + ε) ∧
    ∃ bound : ℝ, ∀ n, |terms n| < bound := by
  refine ⟨fun ε positive => ?_, ?_⟩
  · obtain ⟨start, control⟩ := (p021_l28 terms).mp cauchy ε positive
    refine ⟨start, fun m later => ?_⟩
    have triangle := abs_add_le (terms m - terms start) (terms start)
    rw [sub_add_cancel] at triangle
    linarith [control start le_rfl m later]
  obtain ⟨radius, _, control⟩ := cauchySeq_bdd cauchy
  refine ⟨radius + |terms 0|, fun n => ?_⟩
  have triangle := dist_triangle (terms n) (terms 0) 0
  simp only [Real.dist_eq, sub_zero] at triangle
  have error : |terms n - terms 0| < radius := by simpa [Real.dist_eq] using control n 0
  linarith
abbrev CauchyTermsBounded := @p022_l12

theorem p022_l14 (cauchy : CauchySeq terms) :
    ∃ indices : ℕ → ℕ, ∃ limit : ℝ, StrictMono indices ∧
      Tendsto (terms ∘ indices) atTop (𝓝 limit) ∧
      ∀ ε > 0, ∃ start, ∀ n ≥ start,
        (∀ m > n, |terms (indices m) - terms n| < ε) ∧ |limit - terms n| ≤ ε := by
  obtain ⟨bound, bounded⟩ := (p022_l12 cauchy).2
  have lower : BddBelow (range terms) := by
    refine ⟨-bound, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (abs_lt.mp (bounded n)).1.le
  have upper : BddAbove (range terms) := by
    refine ⟨bound, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (abs_lt.mp (bounded n)).2.le
  obtain ⟨indices, increasing, _, _, _, converges⟩ := p021_l08 lower upper
  refine ⟨indices, _, increasing, converges, fun ε positive => ?_⟩
  obtain ⟨start, control⟩ := (p021_l28 terms).mp cauchy ε positive
  refine ⟨start, fun n late => ?_⟩
  have selected (m : ℕ) (later : n < m) : |terms (indices m) - terms n| < ε :=
    control n late _ (later.trans_le (increasing.id_le m))
  refine ⟨selected, le_of_tendsto (converges.sub (tendsto_const_nhds (x := terms n))).abs ?_⟩
  exact (eventually_gt_atTop n).mono fun m later => (selected m later).le
abbrev CauchySubsequenceTailEstimate := @p022_l14

theorem p021_l33 (terms : ℕ → ℝ) :
    (∃ limit, Tendsto terms atTop (𝓝 limit)) ↔ CauchySeq terms := by
  constructor
  · rintro ⟨limit, convergence⟩
    apply (p021_l28 terms).mpr
    intro ε positive
    obtain ⟨start, control⟩ := eventually_atTop.mp
      (Metric.tendsto_nhds.mp convergence (ε / 2) (half_pos positive))
    refine ⟨start, fun n late m later => ?_⟩
    rw [← Real.dist_eq]
    have triangle := dist_triangle (terms m) limit (terms n)
    rw [dist_comm limit] at triangle
    linarith [control n late, control m (late.trans later.le)]
  · intro cauchy
    obtain ⟨_, limit, _, _, estimate⟩ := p022_l14 cauchy
    refine ⟨limit, Metric.tendsto_nhds.mpr fun ε positive => ?_⟩
    obtain ⟨start, control⟩ := estimate (ε / 2) (half_pos positive)
    refine eventually_atTop.mpr ⟨start, fun n late => ?_⟩
    rw [dist_comm, Real.dist_eq]
    exact (control n late).2.trans_lt (half_lt_self positive)
abbrev RealCauchyCriterion := p021_l33

theorem p022_l20 : CompleteSpace ℝ := inferInstance
abbrev RealCompleteness := p022_l20

end Copson.MetricSpaces.Chapter01
