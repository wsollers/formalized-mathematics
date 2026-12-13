import Bruckner.ElementaryRealAnalysis.Chapter13.MetricContinuity
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricConvergence
import Bruckner.ElementaryRealAnalysis.Chapter11.ContinuitySeparate

/-! Examples 13.21 and 13.29; Exercises 13.6.7–8 and 12.
Both ratios here are half the corresponding ratios in Chapter 11.
The reciprocal sequences start at one, not at a zero denominator. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter11 Filter Set Topology

private theorem planeCoordinate (i : Fin 2) : Continuous (fun z : Rn 2 => z i) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i

theorem exercise_13_6_12_general {X : Type*} [TopologicalSpace X] (x y : X → ℝ) :
    Continuous (fun t => (!₂[x t, y t] : Rn 2)) ↔ Continuous x ∧ Continuous y := by
  constructor
  · intro h
    exact ⟨(planeCoordinate 0).comp h, (planeCoordinate 1).comp h⟩
  · rintro ⟨hx, hy⟩
    have hc : Continuous (fun t => ![x t, y t]) := by
      apply continuous_pi
      intro i
      fin_cases i
      · exact hx
      · exact hy
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp hc

abbrev PlanarMapContinuousExactlyWhenBothCoordinatesAre := @exercise_13_6_12_general

abbrev p855_l05 (γ : Icc (0 : ℝ) 1 → Rn 2) := Continuous γ

abbrev ContinuousPlaneCurve := p855_l05

theorem exercise_13_6_12 (x y : Icc (0 : ℝ) 1 → ℝ) :
    ContinuousPlaneCurve (fun t => !₂[x t, y t]) ↔ Continuous x ∧ Continuous y :=
  exercise_13_6_12_general x y

abbrev ContinuousUnitIntervalCurveByCoordinates := exercise_13_6_12

def example_13_21 (z : Rn 2) : ℝ := z 0 * z 1 / (z 0 ^ 2 + z 1 ^ 2)

abbrev ProductOverSquaredRadius := example_13_21

theorem p848_l15 : example_13_21 0 = 0 := by simp [example_13_21]

abbrev ProductRatioOriginValue := p848_l15

private theorem reciprocal13_ne (n : ℕ) : unitFraction13 n ≠ 0 := by
  unfold unitFraction13
  positivity

private theorem approachingGraph {g : ℝ → ℝ} (hg : Continuous g) (h0 : g 0 = 0) :
    Tendsto (fun n => (!₂[unitFraction13 n, g (unitFraction13 n)] : Rn 2)) atTop (𝓝 0) := by
  have h := (exercise_13_6_12_general id g).mpr ⟨continuous_id, hg⟩
  have hz : (!₂[id (0 : ℝ), g 0] : Rn 2) = 0 := by
    rw [h0]
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  have ht := (h.tendsto 0).comp unitFraction13_tendsto
  rw [hz] at ht
  exact ht

theorem p851_l17 :
    ContinuousAt example_13_21 0 ↔ ∀ u : ℕ → Rn 2, Tendsto u atTop (𝓝 0) →
      Tendsto (example_13_21 ∘ u) atTop (𝓝 0) := by
  rw [definition_13_26, p848_l15]

abbrev SequenceTestAtTheOriginForProductRatio := p851_l17

theorem p851_l22 :
    let t := fun n : ℕ => 1 / ((n : ℝ) + 1)
    let u := fun n => (!₂[t n, t n] : Rn 2)
    let v := fun n => (!₂[t n, 0] : Rn 2)
    Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) ∧
      (∀ n, u n ≠ 0 ∧ v n ≠ 0) ∧
      Tendsto (example_13_21 ∘ u) atTop (𝓝 (1 / 2)) ∧
      Tendsto (example_13_21 ∘ v) atTop (𝓝 0) := by
  intro t u v
  refine ⟨approachingGraph (g := id) continuous_id rfl,
    approachingGraph (g := fun _ => 0) continuous_const rfl, ?_, ?_, ?_⟩
  · intro n
    exact ⟨fun e => reciprocal13_ne n (congrArg (fun z : Rn 2 => z 0) e),
      fun e => reciprocal13_ne n (congrArg (fun z : Rn 2 => z 0) e)⟩
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    change 1 / 2 = t n * t n / (t n ^ 2 + t n ^ 2)
    have hp := sq_pos_of_ne_zero (show t n ≠ 0 from reciprocal13_ne n)
    rw [eq_div_iff (add_pos hp hp).ne']
    ring
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    change 0 = t n * 0 / (t n ^ 2 + 0 ^ 2)
    simp

abbrev DiagonalAndAxisGiveDifferentSequentialLimits := p851_l22

theorem p851_l23 (g : Rn 2 → ℝ) (h : ∀ z ≠ 0, g z = example_13_21 z) :
    ¬ ContinuousAt g 0 := by
  intro hc
  obtain ⟨hu, hv, hn, ha, hb⟩ := p851_l22
  have e₁ : g 0 = 1 / 2 := tendsto_nhds_unique
    ((hc.tendsto.comp hu).congr' (Eventually.of_forall fun n => h _ (hn n).1)) ha
  have e₂ : g 0 = 0 := tendsto_nhds_unique
    ((hc.tendsto.comp hv).congr' (Eventually.of_forall fun n => h _ (hn n).2)) hb
  linarith

abbrev NoChoiceAtTheOriginRepairsTheProductRatio := p851_l23

theorem example_13_29 :
    (¬ ContinuousAt example_13_21 0) ∧ ∀ z ≠ 0, ContinuousAt example_13_21 z := by
  refine ⟨p851_l23 _ (fun _ _ => rfl), ?_⟩
  intro z hz
  have h₀ := (planeCoordinate 0).continuousAt (x := z)
  have h₁ := (planeCoordinate 1).continuousAt (x := z)
  refine (h₀.mul h₁).div ((h₀.pow 2).add (h₁.pow 2)) ?_
  intro h
  have he := (add_eq_zero_iff_of_nonneg (sq_nonneg (z 0)) (sq_nonneg (z 1))).mp h
  apply hz
  apply PiLp.ext
  intro i
  fin_cases i
  · exact sq_eq_zero_iff.mp he.1
  · exact sq_eq_zero_iff.mp he.2

abbrev ProductRatioDiscontinuousOnlyAtOrigin := example_13_29

def exercise_13_6_7_map (z : Rn 2) : ℝ := z 0 ^ 2 * z 1 / (z 0 ^ 4 + z 1 ^ 2)

abbrev SquaredCoordinateRatio := exercise_13_6_7_map

private theorem halfParabolic (z : Rn 2) : exercise_13_6_7_map z = ParabolicRatio z / 2 := by
  unfold exercise_13_6_7_map ParabolicRatio exercise_11_7_12_map
  simp only [div_eq_mul_inv]
  ring

theorem note_313 :
    (∀ x : ℝ, x ≠ 0 → exercise_13_6_7_map !₂[x, x ^ 2] = 1 / 2) ∧
      ∃ u : ℕ → Rn 2, Tendsto u atTop (𝓝 0) ∧
        (∀ n, u n 1 = u n 0 ^ 2) ∧ ¬ Tendsto (exercise_13_6_7_map ∘ u) atTop (𝓝 0) := by
  have he (x : ℝ) (hx : x ≠ 0) : exercise_13_6_7_map !₂[x, x ^ 2] = 1 / 2 := by
    rw [halfParabolic, note_270_value hx]
  refine ⟨he, fun n => !₂[unitFraction13 n, unitFraction13 n ^ 2],
    approachingGraph (g := fun x => x ^ 2) (continuous_id.pow 2) (by norm_num),
    fun _ => rfl, ?_⟩
  intro h
  have h' : (0 : ℝ) = 1 / 2 := tendsto_nhds_unique h
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (he _ (reciprocal13_ne n)).symm))
  norm_num at h'

abbrev ParabolicSequenceDefeatsTheLineTest := note_313

theorem exercise_13_6_7 :
    exercise_13_6_7_map 0 = 0 ∧
    (∀ m : ℝ, Tendsto (fun x : ℝ => exercise_13_6_7_map !₂[x, m * x]) (𝓝[≠] 0) (𝓝 0)) ∧
    ¬ ContinuousAt exercise_13_6_7_map 0 := by
  have hz : exercise_13_6_7_map 0 = 0 := by simp [exercise_13_6_7_map]
  refine ⟨hz, ?_, ?_⟩
  · intro m
    have h := (exercise_11_7_12_a_param !₂[1, m]).div_const (2 : ℝ)
    rw [exercise_11_7_12_separate.1, zero_div] at h
    refine h.congr' (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [halfParabolic]
    have e : x • (!₂[1, m] : Rn 2) = !₂[x, m * x] := by
      apply PiLp.ext
      intro i
      fin_cases i
      · exact mul_one x
      · exact mul_comm x m
    rw [e]
  · intro h
    obtain ⟨u, hu, _, hn⟩ := note_313.2
    have ht := h.tendsto.comp hu
    rw [hz] at ht
    exact hn ht

abbrev AllLineLimitsZeroButDiscontinuityOnTheParabola := exercise_13_6_7

theorem note_314 (f : Rn 2 → ℝ) (a : ℝ) :
    ((∀ y : ℝ, ContinuousAt (fun x => f !₂[x, y]) a) ↔
      ∀ y : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ ⦃x : ℝ⦄, |x - a| < δ → |f !₂[x, y] - f !₂[a, y]| < ε) ∧
    (EquicontinuousAt (fun y x : ℝ => f !₂[x, y]) a ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y x : ℝ, |x - a| < δ → |f !₂[x, y] - f !₂[a, y]| < ε) := by
  refine ⟨forall_congr' fun _ => Metric.continuousAt_iff, ?_⟩
  exact note_271_b (fun z => f !₂[z 1, z 0]) a

abbrev InterchangeOfQuantifiersForUniformHorizontalControl := note_314

theorem exercise_13_6_8 {f : Rn 2 → ℝ} (hs : SeparatelyContinuousOnPlane f)
    (hu : Equicontinuous (fun x y : ℝ => f !₂[x, y]) ∨
      Equicontinuous (fun y x : ℝ => f !₂[x, y])) : Continuous f := by
  rcases hu with h | h
  · exact exercise_11_7_13_b hs h
  · let swap (z : Rn 2) : Rn 2 := !₂[z 1, z 0]
    have hc : Continuous swap := (exercise_13_6_12_general _ _).mpr
      ⟨planeCoordinate 1, planeCoordinate 0⟩
    have h' : Continuous (f ∘ swap) :=
      exercise_11_7_13_b (f := f ∘ swap) ⟨hs.2, hs.1⟩ h
    refine (h'.comp hc).congr fun z => congrArg f ?_
    change swap (swap z) = z
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl

abbrev SeparateContinuityWithEitherFamilyEquicontinuous := @exercise_13_6_8

end Bruckner.ElementaryRealAnalysis.Chapter13
