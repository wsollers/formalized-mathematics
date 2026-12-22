import Copson.MetricSpaces.Chapter02.RealLines
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

noncomputable section
open Filter Set Topology
namespace Copson.MetricSpaces.Chapter02

def rootCoordinate (x : ℝ) := x / (1 + Real.sqrt (1 + x ^ 2))

private lemma rootInside (x : ℝ) : rootCoordinate x ∈ Ioo (-1 : ℝ) 1 := by
  apply abs_lt.mp
  unfold rootCoordinate
  rw [abs_div, abs_of_pos (by positivity : 0 < 1 + Real.sqrt (1 + x ^ 2))]
  have smaller : |x| < Real.sqrt (1 + x ^ 2) := Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
  exact (div_lt_one (by positivity)).mpr (by linarith)

private lemma rootInjective : Function.Injective rootCoordinate := by
  have recover (x : ℝ) : 2 * rootCoordinate x = x * (1 - rootCoordinate x ^ 2) := by
    unfold rootCoordinate
    field_simp
    linear_combination -x * Real.sq_sqrt (by positivity : 0 ≤ 1 + x ^ 2)
  intro x y same
  have interior := rootInside y
  have nonzero : 0 < 1 - rootCoordinate y ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr interior.2) (sub_pos.mpr interior.1)]
  apply mul_right_cancel₀ nonzero.ne'
  have first := recover x
  rw [same] at first
  exact first.symm.trans (recover y)

theorem exercise_2_5_i : IsMetric (fun x y => |rootCoordinate x - rootCoordinate y|) :=
  realCoordinateMetric _ rootInjective
abbrev RootCoordinateMetric := exercise_2_5_i

def extendedRootDistance (x y : EReal) :=
  |withEndpoints 1 rootCoordinate x - withEndpoints 1 rootCoordinate y|

private lemma rootUpperLimit : Tendsto rootCoordinate atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro lower below
    have gap := sub_pos.mpr below
    filter_upwards [eventually_gt_atTop (2 / (1 - lower))] with x large
    have positive : 0 < x := lt_trans (by positivity) large
    have small : 2 < x * (1 - lower) := (div_lt_iff₀ gap).mp large
    have rootBound : Real.sqrt (1 + x ^ 2) ≤ 1 + x :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    calc
      lower < x / (2 + x) := (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
      _ ≤ rootCoordinate x :=
        div_le_div_of_nonneg_left positive.le (by positivity : 0 < 1 + Real.sqrt (1 + x ^ 2))
          (by linarith)
  · intro upper above
    exact Eventually.of_forall fun x => (rootInside x).2.trans above

private lemma rootLowerLimit : Tendsto rootCoordinate atBot (𝓝 (-1)) := by
  have reverse : Tendsto (fun x : ℝ => -rootCoordinate (-x)) atBot (𝓝 (-1)) :=
    (rootUpperLimit.comp tendsto_neg_atBot_atTop).neg
  exact reverse.congr fun x => by simp [rootCoordinate, neg_div]

theorem exercise_2_5_ii :
    IsMetric extendedRootDistance ∧
    (∀ x y : ℝ, extendedRootDistance x y = |rootCoordinate x - rootCoordinate y|) ∧
    (∀ x : ℝ, Tendsto (fun y : ℝ => extendedRootDistance x y) atTop
      (𝓝 (extendedRootDistance x ⊤))) ∧
    (∀ x : ℝ, Tendsto (fun y : ℝ => extendedRootDistance x y) atBot
      (𝓝 (extendedRootDistance x ⊥))) ∧
    Tendsto (fun pair : ℝ × ℝ => extendedRootDistance pair.1 pair.2) (atTop ×ˢ atBot)
      (𝓝 (extendedRootDistance ⊤ ⊥)) ∧ extendedRootDistance ⊤ ⊥ = 2 := by
  refine ⟨realCoordinateMetric _ (endpointEmbedding one_pos rootInside rootInjective),
    fun _ _ => rfl, fun x => ?_, fun x => ?_, ?_, ?_⟩
  · exact ((tendsto_const_nhds (x := rootCoordinate x)).sub rootUpperLimit).abs
  · exact ((tendsto_const_nhds (x := rootCoordinate x)).sub rootLowerLimit).abs
  · have first : Tendsto (fun pair : ℝ × ℝ => rootCoordinate pair.1) (atTop ×ˢ atBot) (𝓝 1) :=
      rootUpperLimit.comp tendsto_fst
    have second : Tendsto (fun pair : ℝ × ℝ => rootCoordinate pair.2) (atTop ×ˢ atBot) (𝓝 (-1)) :=
      rootLowerLimit.comp tendsto_snd
    exact (first.sub second).abs
  · norm_num [extendedRootDistance, withEndpoints]
abbrev ExtendedRootMetricByLimits := exercise_2_5_ii

end Copson.MetricSpaces.Chapter02
