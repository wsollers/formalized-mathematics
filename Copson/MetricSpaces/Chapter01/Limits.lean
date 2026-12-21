import Mathlib.Analysis.Complex.Norm
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith

noncomputable section
open Filter Set Topology
namespace Copson.MetricSpaces.Chapter01

-- Position n represents the (n + 1)-st term, throughout the chapter.
abbrev p005_l04 (X : Type*) := ℕ → X
abbrev Sequence := p005_l04

abbrev p005_l08 {X : Type*} (value : X) : Sequence X := Function.const ℕ value
abbrev ConstantSequence := @p005_l08

def p005_l10 {X : Type*} (original selected : Sequence X) : Prop :=
  ∃ indices : ℕ → ℕ, StrictMono indices ∧ selected = original ∘ indices
abbrev IsSubsequence := @p005_l10

theorem p005_l12 {X : Type*} (terms : Sequence X) : p005_l10 terms terms :=
  ⟨id, strictMono_id, rfl⟩
abbrev SelfSubsequence := @p005_l12

theorem p005_l13 (terms : Sequence ℝ) (limit : ℝ) :
    Tendsto terms atTop (𝓝 limit) ↔ ∀ ε > 0,
      {n | terms n ∉ Ioo (limit - ε) (limit + ε)}.Finite := by
  rw [Metric.tendsto_nhds, ← Nat.cofinite_eq_atTop]
  refine forall_congr' fun ε => forall_congr' fun _ => ?_
  rw [eventually_cofinite]
  have criterion (n : ℕ) : dist (terms n) limit < ε ↔
      terms n ∈ Ioo (limit - ε) (limit + ε) := by
    rw [Real.dist_eq, abs_lt, mem_Ioo]
    constructor <;> intro bounds <;> constructor <;> linarith [bounds.1, bounds.2]
  simp only [criterion]
abbrev RealLimitFiniteExceptions := p005_l13

theorem p005_l15 {terms selected : Sequence ℝ} {limit : ℝ}
    (convergence : Tendsto terms atTop (𝓝 limit)) (selection : p005_l10 terms selected) :
    Tendsto selected atTop (𝓝 limit) := by
  obtain ⟨indices, increasing, rfl⟩ := selection
  exact convergence.comp increasing.tendsto_atTop
abbrev SubsequenceLimit := @p005_l15

abbrev p005_l17 (terms : Sequence ℝ) := Tendsto terms atTop (𝓝 0)
abbrev NullSequence := p005_l17

theorem p005_l18 {terms : Sequence ℝ} {limit : ℝ}
    (convergence : Tendsto terms atTop (𝓝 limit)) :
    NullSequence (fun n => terms n - limit) := by
  simpa [NullSequence, p005_l17] using convergence.sub (tendsto_const_nhds (x := limit))
abbrev CenteredSequenceIsNull := @p005_l18

theorem p005_l22 (terms : Sequence ℝ) (limit : ℝ) :
    Tendsto terms atTop (𝓝 limit) ↔ NullSequence (fun n => |terms n - limit|) := by
  simp only [NullSequence, p005_l17, ← Real.dist_eq]
  exact tendsto_iff_dist_tendsto_zero
abbrev RealDistanceLimit := p005_l22

theorem p005_l27 (terms : Sequence ℂ) (limit : ℂ) :
    Tendsto terms atTop (𝓝 limit) ↔ NullSequence (fun n => ‖terms n - limit‖) := by
  simp only [NullSequence, p005_l17, ← dist_eq_norm]
  exact tendsto_iff_dist_tendsto_zero
abbrev ComplexDistanceLimit := p005_l27

theorem p005_l32 (z w intermediate : ℂ) :
    ‖z - w‖ ≤ ‖z - intermediate‖ + ‖intermediate - w‖ := by
  simpa only [dist_eq_norm] using dist_triangle z intermediate w
abbrev ComplexTriangle := p005_l32

section Functions
variable {a b : ℝ}

abbrev p006_l27 (functions : ℕ → Icc a b → ℝ) (limit : Icc a b → ℝ) :=
  ∀ t, Tendsto (fun n => functions n t) atTop (𝓝 (limit t))
abbrev PointwiseLimit := @p006_l27

theorem p006_l29 (functions : ℕ → C(Icc a b, ℝ))
    (convergence : ∀ t, ∃ value, Tendsto (fun n => functions n t) atTop (𝓝 value)) :
    ∃! limit, p006_l27 (fun n t => functions n t) limit := by
  let limit := fun t => (convergence t).choose
  refine ⟨limit, fun t => (convergence t).choose_spec, ?_⟩
  intro other also
  exact funext fun t => tendsto_nhds_unique (also t) (convergence t).choose_spec
abbrev AssemblePointwiseLimit := @p006_l29

theorem p006_l31 (functions : ℕ → Icc a b → ℝ) (limit : Icc a b → ℝ) :
    TendstoUniformly functions limit atTop ↔
      ∀ ε > 0, ∃ start, ∀ n ≥ start, ∀ t, |functions n t - limit t| < ε := by
  simp only [Metric.tendstoUniformly_iff, eventually_atTop, Real.dist_eq]
  simp_rw [show ∀ t n, |limit t - functions n t| = |functions n t - limit t| from
    fun _ _ => abs_sub_comm _ _]
abbrev UniformIntervalLimit := @p006_l31

theorem p007_l02 {functions : ℕ → Icc a b → ℝ} {limit : Icc a b → ℝ}
    (continuous : ∀ n, Continuous (functions n))
    (uniform : TendstoUniformly functions limit atTop) : Continuous limit :=
  uniform.continuous (Eventually.of_forall continuous).frequently
abbrev ContinuousUniformLimit := @p007_l02

theorem p007_l04 (first second : Icc a b → ℝ) (maximumError : ℝ) :
    IsLUB (range fun t => |first t - second t|) maximumError ↔
    (∀ t, |first t - second t| ≤ maximumError) ∧
      ∀ ε > 0, ∃ t, maximumError - ε < |first t - second t| := by
  constructor
  · intro leastBound
    refine ⟨fun t => leastBound.1 (mem_range_self t), fun ε positive => ?_⟩
    obtain ⟨_, ⟨t, rfl⟩, close⟩ := (lt_isLUB_iff leastBound).mp (sub_lt_self _ positive)
    exact ⟨t, close⟩
  · rintro ⟨bound, approx⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact bound t
    · intro candidate upper
      by_contra! smaller
      obtain ⟨t, close⟩ := approx _ (sub_pos.mpr smaller)
      linarith [upper (mem_range_self t)]
abbrev ErrorSupremumCriterion := @p007_l04

theorem p007_l12 (functions : ℕ → Icc a b → ℝ) (limit : Icc a b → ℝ)
    (errors : ℕ → ℝ) (least : ∀ n, IsLUB (range fun t => |functions n t - limit t|) (errors n)) :
    TendstoUniformly functions limit atTop ↔ NullSequence errors := by
  rw [p006_l31, NullSequence, p005_l17, Metric.tendsto_nhds]
  constructor
  · intro uniform ε positive
    obtain ⟨start, control⟩ := uniform (ε / 2) (half_pos positive)
    refine eventually_atTop.mpr ⟨start, fun n late => ?_⟩
    have small : errors n ≤ ε / 2 := by
      apply (least n).2
      rintro _ ⟨t, rfl⟩
      exact (control n late t).le
    obtain ⟨t, _⟩ := ((p007_l04 _ _ _).mp (least n)).2 1 one_pos
    have nonnegative := (abs_nonneg _).trans ((least n).1 (mem_range_self t))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg nonnegative]
    exact small.trans_lt (half_lt_self positive)
  · intro convergence ε positive
    obtain ⟨start, small⟩ := eventually_atTop.mp (convergence ε positive)
    refine ⟨start, fun n late t => ((least n).1 (mem_range_self t)).trans_lt ?_⟩
    have bound := small n late
    rw [Real.dist_eq, sub_zero] at bound
    exact (le_abs_self _).trans_lt bound
abbrev UniformIffNullSupErrors := @p007_l12

theorem p007_l14 (first second : C(Icc a b, ℝ)) :
    dist first second = ⨆ t, |first t - second t| := by
  simp only [ContinuousMap.dist_eq_iSup, Real.dist_eq]
abbrev ContinuousFunctionDistance := @p007_l14

theorem p007_l18 (first second third : C(Icc a b, ℝ)) :
    dist first third ≤ dist first second + dist second third :=
  dist_triangle first second third
abbrev SupremumTriangle := @p007_l18

theorem p007_l19 (functions : ℕ → C(Icc a b, ℝ)) (limit : C(Icc a b, ℝ)) :
    TendstoUniformly (fun n t => functions n t) limit atTop ↔
      NullSequence (fun n => dist (functions n) limit) := by
  rw [← ContinuousMap.tendsto_iff_tendstoUniformly]
  exact tendsto_iff_dist_tendsto_zero
abbrev ContinuousMapDistanceLimit := @p007_l19

def p007_l23 (ordered : a ≤ b) (first second : C(Icc a b, ℝ)) : ℝ :=
  Real.sqrt (∫ t in a..b,
    |first (Set.projIcc a b ordered t) - second (Set.projIcc a b ordered t)| ^ 2)
abbrev RootIntegratedSquare := @p007_l23

end Functions
end Copson.MetricSpaces.Chapter01
