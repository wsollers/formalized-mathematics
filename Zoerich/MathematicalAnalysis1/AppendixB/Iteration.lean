import Zoerich.MathematicalAnalysis1.ExaminationTopics.Operators
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Zoerich.MathematicalAnalysis1.AppendixB
noncomputable section
open Function Filter Topology Set
open scoped NNReal

variable {X : Type*} [MetricSpace X] {φ : X → X} {q : ℝ≥0}

-- B.2. Quantify the constant; no completeness assumption in the definition.
theorem p587_l15 (g : X → X) :
    (∃ K : ℝ≥0, ContractingWith K g) ↔
      ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x y, dist (g x) (g y) ≤ k * dist x y := by
  constructor
  · rintro ⟨K, h⟩
    exact ⟨K, K.coe_nonneg, NNReal.coe_lt_one.mpr h.1, h.dist_le_mul⟩
  · rintro ⟨k, hk, h, b⟩
    exact ⟨⟨k, hk⟩, ExaminationTopics.topic_2_1_24_contraction.mpr ⟨h, b⟩⟩
abbrev MetricContractionFactor := @p587_l15

theorem p587_l12 {S : Set ℝ} (g : S → S) :
    (∃ K : ℝ≥0, ContractingWith K g) ↔
      ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x y : S,
        |(g x : ℝ) - (g y : ℝ)| ≤ k * |(x : ℝ) - (y : ℝ)| := by
  simp only [p587_l15, Subtype.dist_eq, Real.dist_eq]
abbrev RealSubsetContraction := @p587_l12

theorem p588_l18 (h : ContractingWith q φ) : UniformContinuous φ :=
  h.toLipschitzWith.uniformContinuous
abbrev ContractionUniformContinuity := @p588_l18

theorem p587_l18 (h : ContractingWith q φ) :
    Continuous φ ∧ ∀ x y, IsFixedPt φ x → IsFixedPt φ y → x = y :=
  ⟨(p588_l18 h).continuous, fun _ _ => h.fixedPoint_unique'⟩
abbrev ContractionContinuityAndFixedPointUniqueness := @p587_l18

theorem p587_l25 (h : ContractingWith q φ) (x : X) (n : ℕ) :
    dist (φ^[n+1] x) (φ^[n+2] x) ≤
      (q : ℝ) * dist (φ^[n] x) (φ^[n+1] x) ∧
    dist (φ^[n] x) (φ^[n+1] x) ≤ dist x (φ x) * (q : ℝ)^n := by
  refine ⟨?_, h.toLipschitzWith.dist_iterate_succ_le_geometric x n⟩
  exact (show dist (φ^[n+1] x) (φ^[n+2] x) =
      dist (φ (φ^[n] x)) (φ (φ^[n+1] x)) from
    congrArg₂ dist (iterate_succ_apply' φ n x) (iterate_succ_apply' φ (n+1) x)).le.trans
      (h.dist_le_mul _ _)
abbrev SuccessiveOrbitDistances := @p587_l25

theorem p588_l04 (h : ContractingWith q φ) (x : X) {n m : ℕ} (hnm : n < m) :
    dist (φ^[m] x) (φ^[n] x) ≤
      ∑ i ∈ Finset.Ico n m, dist (φ^[i] x) (φ^[i+1] x) ∧
    (∑ i ∈ Finset.Ico n m, dist (φ^[i] x) (φ^[i+1] x)) ≤
      (∑ i ∈ Finset.Ico n m, (q : ℝ)^i) * dist x (φ x) := by
  constructor
  · rw [dist_comm]
    exact dist_le_Ico_sum_dist (fun i => φ^[i] x) hnm.le
  · rw [mul_comm _ (dist x (φ x)), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (p587_l25 h x i).2
abbrev OrbitPolygonAndGeometricSum := @p588_l04

-- A constant rule allows a stationary start or a nonstationary start with q = 0.
theorem p588_l10_obstruction :
    let I := Icc (0 : ℝ) 1
    let z : I := ⟨0, by constructor <;> norm_num⟩
    let u : I := ⟨1, by constructor <;> norm_num⟩
    let g : I → I := fun _ => z
    ContractingWith 0 g ∧ ContractingWith (1/2 : ℝ≥0) g ∧
      g u ≠ u ∧
      (∑ i ∈ Finset.Ico 1 2, (0:ℝ)^i) * dist u (g u) =
        (0:ℝ)^1 / (1 - 0) * dist u (g u) ∧
      (∑ i ∈ Finset.Ico 1 2, (1/2:ℝ)^i) * dist z (g z) =
        (1/2:ℝ)^1 / (1 - 1/2) * dist z (g z) := by
  intro I z u g
  have hc (K : ℝ≥0) (hk : K < 1) : ContractingWith K g :=
    ⟨hk, lipschitzWith_iff_dist_le_mul.mpr fun x y => by
      change dist z z ≤ _
      rw [dist_self]
      exact mul_nonneg K.coe_nonneg dist_nonneg⟩
  refine ⟨hc 0 (by norm_num), hc (1/2) (by norm_num), ?_, ?_, ?_⟩
  · intro e
    exact zero_ne_one (congrArg (fun t : I => (t : ℝ)) e : (0:ℝ) = 1)
  · rw [show Finset.Ico (1:ℕ) 2 = {1} from Nat.Ico_succ_singleton 1]
    simp
  · simp [g]
abbrev ConstantOrbitSaturatesFiniteBound := @p588_l10_obstruction

theorem p588_l10_corrected (h : ContractingWith q φ) (x : X) {n m : ℕ} (hnm : n < m) :
    (∑ i ∈ Finset.Ico n m, (q : ℝ)^i) * dist x (φ x) ≤
      (q : ℝ)^n / (1 - q) * dist x (φ x) ∧
    (0 < q → φ x ≠ x →
      (∑ i ∈ Finset.Ico n m, (q : ℝ)^i) * dist x (φ x) <
        (q : ℝ)^n / (1 - q) * dist x (φ x)) := by
  have hq := NNReal.coe_lt_one.mpr h.1
  refine ⟨mul_le_mul_of_nonneg_right
    (geom_sum_Ico_le_of_lt_one q.coe_nonneg hq) dist_nonneg, ?_⟩
  intro hpos hmove
  rw [geom_sum_Ico' hq.ne hnm.le]
  exact mul_lt_mul_of_pos_right
    ((div_lt_div_iff_of_pos_right h.one_sub_K_pos).mpr
      (sub_lt_self _ (pow_pos (show (0:ℝ) < q from hpos) _)))
    (dist_pos.mpr (Ne.symm hmove))
abbrev FiniteBoundAndStrictCase := @p588_l10_corrected

theorem p588_l13 (h : ContractingWith q φ) (x : X) :
    CauchySeq (fun n : ℕ => φ^[n] x) :=
  cauchySeq_of_le_geometric (q : ℝ) (dist x (φ x)) (NNReal.coe_lt_one.mpr h.1)
    (fun n => (p587_l25 h x n).2)
abbrev GeometricIncrementsGiveCauchyOrbit := @p588_l13

theorem p588_l15 {a b : ℝ} {g : Icc a b → Icc a b} (h : ContractingWith q g)
    (x : Icc a b) : ∃ y : Icc a b, Tendsto (fun n : ℕ => g^[n] x) atTop (𝓝 y) := by
  letI : CompleteSpace (Icc a b) := isClosed_Icc.completeSpace_coe
  exact cauchySeq_tendsto_of_complete (p588_l13 h x)
abbrev ClosedIntervalOrbitLimit := @p588_l15

theorem p588_l16 (h : ContractingWith q φ) {x y : X}
    (t : Tendsto (fun n : ℕ => φ^[n] x) atTop (𝓝 y)) : IsFixedPt φ y :=
  isFixedPt_of_tendsto_iterate t (p587_l18 h).1.continuousAt
abbrev OrbitLimitIsFixed := @p588_l16

theorem p587_l20 {a b : ℝ} {g : Icc a b → Icc a b} (h : ContractingWith q g)
    (x : Icc a b) : ∃! y : Icc a b, IsFixedPt g y ∧
      Tendsto (fun n : ℕ => g^[n] x) atTop (𝓝 y) := by
  obtain ⟨y, t⟩ := p588_l15 h x
  have hy := p588_l16 h t
  exact ⟨y, ⟨hy, t⟩, fun z hz => (p587_l18 h).2 z y hz.1 hy⟩
abbrev ClosedIntervalIteration := @p587_l20

-- Positive ratio, positive first displacement, equality even after taking the limit.
theorem p588_l20_obstruction :
    let I := Icc (0 : ℝ) 1
    let z : I := ⟨0, by constructor <;> norm_num⟩
    let u : I := ⟨1, by constructor <;> norm_num⟩
    let g : I → I := fun x => ⟨(x : ℝ)/2,
      by constructor <;> linarith [x.property.1, x.property.2]⟩
    ContractingWith (1/2 : ℝ≥0) g ∧ IsFixedPt g z ∧ 0 < dist u (g u) ∧
      Tendsto (fun n : ℕ => g^[n] u) atTop (𝓝 z) ∧
      ∀ n : ℕ, dist (g^[n] u) z = (1/2:ℝ)^n / (1 - 1/2) * dist u (g u) := by
  intro I z u g
  have hc : ContractingWith (1/2 : ℝ≥0) g := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_⟩
    change dist ((x:ℝ)/2) ((y:ℝ)/2) ≤ _ * dist (x:ℝ) (y:ℝ)
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div]
    norm_num
    <;> linarith
  have hz : IsFixedPt g z := Subtype.ext (by change (0:ℝ)/2 = 0; norm_num)
  have step : dist u (g u) = 1/2 := by
    change dist (1:ℝ) (1/2) = 1/2
    norm_num [Real.dist_eq]
  obtain ⟨y, ⟨hy, t⟩, _⟩ := p587_l20 hc u
  rw [hc.fixedPoint_unique' hy hz] at t
  refine ⟨hc, hz, by rw [step]; norm_num, t, ?_⟩
  have val (n : ℕ) : (g^[n] u : ℝ) = (1/2:ℝ)^n := by
    induction n with
    | zero => exact (pow_zero _).symm
    | succ n ih =>
      rw [iterate_succ_apply']
      change (g^[n] u : ℝ)/2 = _
      rw [ih, pow_succ]
      ring
  intro n
  rw [step]
  change dist (g^[n] u : ℝ) (0:ℝ) = _
  rw [Real.dist_eq, val, sub_zero, abs_of_nonneg (by positivity)]
  ring
abbrev HalvingAttainsLimitError := @p588_l20_obstruction

theorem p588_l20_corrected (h : ContractingWith q φ) {x y : X}
    (t : Tendsto (fun n : ℕ => φ^[n] x) atTop (𝓝 y)) (n : ℕ) :
    dist y (φ^[n] x) ≤ (q : ℝ)^n / (1 - q) * dist x (φ x) := by
  apply le_of_tendsto (t.dist (tendsto_const_nhds (x := φ^[n] x)))
  filter_upwards [eventually_gt_atTop n] with m hm
  obtain ⟨triangle, steps⟩ := p588_l04 h x hm
  exact triangle.trans (steps.trans (p588_l10_corrected h x hm).1)
abbrev LimitErrorFromFiniteBounds := @p588_l20_corrected

end
end Zoerich.MathematicalAnalysis1.AppendixB
