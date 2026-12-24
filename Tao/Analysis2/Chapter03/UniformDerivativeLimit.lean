import Tao.Analysis2.Chapter03.IncrementAreas

/-! Theorem 3.7.1 and Exercise 3.7.1 (PDF 70–71). Recover the limit from
one base value, and differentiate the resulting integral. -/

namespace Tao.Analysis2.Chapter03

open Chapter01 Set Filter Topology

variable {a b x₀ L : ℝ} {F D : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

lemma anchoredIncrements (hd : ∀ n, 0 < n → IntervalPrimitive a b (D n) (F n))
    (hc : ∀ n, 0 < n → ContinuousOn (D n) (Icc a b)) (ht : UniformOnSet (Icc a b) D g)
    (x₀ L : ℝ) : IncrementAreas a b g (AnchoredPrimitive a x₀ L g) := by
  intro x hx y hy ordered
  have left : a ∈ Icc a b := ⟨le_rfl, hx.1.trans hx.2⟩
  obtain ⟨area, limit⟩ := limitDerivativeArea hd hc ht hx hy ordered
  have first := convergenceBridge.mp (limitDerivativeArea hd hc ht left hx hx.1).2
  have second := convergenceBridge.mp (limitDerivativeArea hd hc ht left hy hy.1).2
  have difference : Tendsto (fun n => F n y - F n x) atTop
      (𝓝 (lowerDarboux g a y - lowerDarboux g a x)) := by
    simpa only [sub_sub_sub_cancel_right] using second.sub first
  have equal := tendsto_nhds_unique difference (convergenceBridge.mp limit)
  rw [AnchoredPrimitive, p070_l42, p070_l42, add_sub_add_left_eq_sub, equal]
  exact area

theorem theorem_3_7_1 (hd : ∀ n, 0 < n → IntervalPrimitive a b (D n) (F n))
    (hc : ∀ n, 0 < n → ContinuousOn (D n) (Icc a b)) (ht : UniformOnSet (Icc a b) D g)
    (hx₀ : x₀ ∈ Icc a b) (hl : ConvergesIn RealDistance 1 (fun n => F n x₀) L) :
    UniformOnSet (Icc a b) F (AnchoredPrimitive a x₀ L g) ∧
    IntervalPrimitive a b g (AnchoredPrimitive a x₀ L g) := by
  have continuous := p070_l39 hc ht
  have increments := anchoredIncrements hd hc ht x₀ L
  refine ⟨?_, fun x hx => ⟨(hd 1 zero_lt_one x hx).1,
    increments.derivative hx (continuous x hx)⟩⟩
  intro ε positive
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt (half_pos positive) (b-a)
  obtain ⟨N, _, near⟩ := ht δ hδ
  obtain ⟨M, _, base⟩ := hl _ (half_pos positive)
  refine ⟨N + M + 1, by omega, fun n hn x => ?_⟩
  have index : 0 < n := by omega
  have approx : IncrementAreas a b (D n) (F n) := by
    intro p hp q hq ordered
    have area := (hd n index).increment (hc n index) hp hq ordered
    rwa [ClosedIntervalArea, if_pos ordered] at area
  have estimate := approx.compare increments hx₀ x.property (δ := δ)
    (fun z hz => (near n (by omega) ⟨z, ordConnected_Icc.uIcc_subset hx₀ x.property hz⟩).le)
  rw [anchoredValue] at estimate
  have width : |x.val - x₀| ≤ b-a :=
    abs_le.mpr ⟨by linarith [x.property.1, hx₀.2], by linarith [x.property.2, hx₀.1]⟩
  have error := estimate.trans (mul_le_mul_of_nonneg_left width hδ.le)
  have atBase : |F n x₀ - L| ≤ ε/2 := base n (by omega)
  change |F n x - AnchoredPrimitive a x₀ L g x| < ε
  exact abs_lt.mpr ⟨by linarith [(abs_le.mp error).1, (abs_le.mp atBase).1],
    by linarith [(abs_le.mp error).2, (abs_le.mp atBase).2]⟩

abbrev UniformDerivativeLimit := @theorem_3_7_1
abbrev exercise_3_7_1 := @theorem_3_7_1
abbrev VerifyUniformDerivativeLimit := @exercise_3_7_1

end Tao.Analysis2.Chapter03
