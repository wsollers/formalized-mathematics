import Bruckner.ElementaryRealAnalysis.Chapter12.Partials
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §12.4.5. The lines through the origin detect only the prescribed values on
the axis and outside the two parabolas. The linear filling is needed for the
picture and the calculation of the partials, not for this obstruction. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set
open scoped Topology

def p744_l10 (x y : ℝ) : ℝ := max (x ^ 2 - |y|) 0 / x

abbrev ParabolicTent := p744_l10

def p742_l18 (z : Rn 2) : ℝ := ParabolicTent (z 0) (z 1)

abbrev LinearParabolicFilling := p742_l18

namespace DirectionalExamples

theorem tent_outside {x y : ℝ} (h : x ^ 2 ≤ |y|) : ParabolicTent x y = 0 := by
  rw [ParabolicTent, p744_l10, max_eq_right (sub_nonpos.mpr h), zero_div]

theorem tent_inside {x y : ℝ} (h : |y| ≤ x ^ 2) :
    ParabolicTent x y = (x ^ 2 - |y|) / x := by
  rw [ParabolicTent, p744_l10, max_eq_left (sub_nonneg.mpr h)]

theorem tent_axis (x : ℝ) : ParabolicTent x 0 = x := by
  rw [tent_inside (by simpa using sq_nonneg x : |(0 : ℝ)| ≤ x ^ 2), abs_zero, sub_zero]
  by_cases hx : x = 0
  · simp [hx]
  · field_simp <;> ring

theorem tent_bound (x y : ℝ) : |ParabolicTent x y| ≤ |x| := by
  by_cases hx : x = 0
  · simp [hx, ParabolicTent, p744_l10]
  rw [ParabolicTent, p744_l10, abs_div, abs_of_nonneg (le_max_right _ _),
    div_le_iff₀ (abs_pos.mpr hx), ← sq, sq_abs]
  exact max_le (sub_le_self _ (abs_nonneg y)) (sq_nonneg _)

theorem coord (i : Fin 2) : Continuous (fun z : Rn 2 => z i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

theorem pair {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => (!₂[a t, b t] : Rn 2)) := by
  have hp : Continuous (fun t => ![a t, b t]) := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact ha
    · exact hb
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp hp

theorem pair_zero : (!₂[0, 0] : Rn 2) = 0 := by
  ext i
  fin_cases i <;> rfl

theorem continuous_tent {X : Type*} [TopologicalSpace X] {a b : X → ℝ}
    (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun z => ParabolicTent (a z) (b z)) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases hz : a z = 0
  · have h : Tendsto (fun w => |a w|) (𝓝 z) (𝓝 0) := by
      simpa only [hz, abs_zero] using (ha.abs.tendsto z)
    have h₀ : ParabolicTent (a z) (b z) = 0 := by simp [hz, ParabolicTent, p744_l10]
    change Tendsto _ _ (𝓝 (ParabolicTent (a z) (b z)))
    rw [h₀]
    have hn : Tendsto (fun w => -|a w|) (𝓝 z) (𝓝 0) := by simpa using h.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hn h
      (fun w => (abs_le.mp (tent_bound (a w) (b w))).1)
      (fun w => (abs_le.mp (tent_bound (a w) (b w))).2)
  · have hc : Continuous (fun w => max (a w ^ 2 - |b w|) 0) :=
      ((ha.pow 2).sub hb.abs).max continuous_const
    exact hc.continuousAt.div₀ ha.continuousAt hz

theorem unit_sq {u : Rn 2} (hu : ‖u‖ = 1) : u 0 ^ 2 + u 1 ^ 2 = 1 := by
  simpa only [Fin.sum_univ_two] using (note_275 u).mp hu

theorem oblique_unit : ‖(!₂[3 / 5, 4 / 5] : Rn 2)‖ = 1 := by
  rw [note_275, Fin.sum_univ_two]
  change (3 / 5 : ℝ) ^ 2 + (4 / 5) ^ 2 = 1
  norm_num

theorem axes_unit : ‖(!₂[1, 0] : Rn 2)‖ = 1 ∧ ‖(!₂[0, 1] : Rn 2)‖ = 1 := by
  constructor <;> rw [note_275, Fin.sum_univ_two]
  · change (1 : ℝ) ^ 2 + 0 ^ 2 = 1
    norm_num
  · change (0 : ℝ) ^ 2 + 1 ^ 2 = 1
    norm_num

end DirectionalExamples

open DirectionalExamples

theorem exercise_12_4_14 (x y : ℝ) :
    (x ^ 2 ≤ |y| → ParabolicTent x y = 0) ∧
    (y = 0 → ParabolicTent x y = x) ∧
    (0 < y → y < x ^ 2 → ParabolicTent x y = -(1 / x) * (y - x ^ 2)) ∧
    (-(x ^ 2) < y → y < 0 → ParabolicTent x y = (1 / x) * (y + x ^ 2)) := by
  refine ⟨tent_outside, fun hy => by rw [hy, tent_axis], ?_, ?_⟩
  · intro hy h
    rw [tent_inside (by rw [abs_of_pos hy]; exact h.le : |y| ≤ x ^ 2),
      abs_of_pos hy, div_eq_mul_inv, one_div]
    ring
  · intro h hy
    rw [tent_inside (by rw [abs_of_neg hy]; linarith : |y| ≤ x ^ 2),
      abs_of_neg hy, div_eq_mul_inv, one_div]
    ring

abbrev FourBranchesOfTheParabolicFilling := exercise_12_4_14

theorem p742_l21 (a b c : ℝ) (hb : b ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, c * (t * a) ^ 2 ≤ |t * b| := by
  have h : Continuous (fun t : ℝ => c * |t| * a ^ 2) :=
    (continuous_const.mul continuous_id.abs).mul continuous_const
  filter_upwards [(h.tendsto 0).eventually_lt_const
    (show c * |(0 : ℝ)| * a ^ 2 < |b| by simpa using abs_pos.mpr hb)] with t ht
  rw [abs_mul]
  calc
    _ = |t| * (c * |t| * a ^ 2) := by
      rw [mul_pow, ← sq_abs t]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht.le (abs_nonneg _)

abbrev NonhorizontalLineEscapesParabolicStrip := p742_l21

namespace DirectionalExamples

theorem line_rule {F : Rn 2 → ℝ}
    (ha : ∀ x, F !₂[x, 0] = x) (hz : ∀ z : Rn 2, z 0 ^ 2 ≤ |z 1| → F z = 0)
    (u : Rn 2) :
    HasLineDerivAt ℝ F (if u 1 = 0 then u 0 else 0) 0 u := by
  unfold HasLineDerivAt
  simp only [zero_add]
  by_cases h : u 1 = 0
  · rw [if_pos h]
    have hd : HasDerivAt (fun t : ℝ => t * u 0) (u 0) 0 := by
      simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const (u 0)
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    have he : t • u = !₂[t * u 0, 0] := by
      ext i
      fin_cases i
      · rfl
      · change t * u 1 = 0
        rw [h, mul_zero]
    exact (congrArg F he).trans (ha _)
  · rw [if_neg h]
    refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [p742_l21 (u 0) (u 1) 1 h] with t ht
    exact hz _ (by simpa only [one_mul, p667_l09] using ht)

theorem tent_line (a b : ℝ) :
    HasDerivAt (fun t : ℝ => ParabolicTent (t * a) (t * b)) (if b = 0 then a else 0) 0 := by
  have h := line_rule (F := LinearParabolicFilling) tent_axis
    (fun _ h => tent_outside h) !₂[a, b]
  unfold HasLineDerivAt at h
  simp only [zero_add] at h
  exact h

theorem tent_direction (u : Rn 2) (hu : ‖u‖ = 1) :
    HasDirectionalAt LinearParabolicFilling u 0 (if u 1 = 0 then u 0 else 0) :=
  ⟨hu, line_rule (F := LinearParabolicFilling) tent_axis (fun _ h => tent_outside h) u⟩

theorem tent_partials :
    HasPartialAt LinearParabolicFilling 0 0 1 ∧ HasPartialAt LinearParabolicFilling 1 0 0 := by
  constructor
  · apply (exercise_12_2_7 (v := 0)).1.mpr
    simpa using tent_direction !₂[1, 0] axes_unit.1
  · apply (exercise_12_2_7 (v := 0)).2.1.mpr
    simpa using tent_direction !₂[0, 1] axes_unit.2

end DirectionalExamples

theorem p742_l26 {F : Rn 2 → ℝ}
    (ha : ∀ x, F !₂[x, 0] = x) (hz : ∀ z : Rn 2, z 0 ^ 2 ≤ |z 1| → F z = 0) :
    (∀ u : Rn 2, ‖u‖ = 1 → HasDirectionalAt F u 0 (if u 1 = 0 then u 0 else 0)) ∧
    ¬ DifferentiableAt ℝ F 0 := by
  refine ⟨fun u hu => ⟨hu, line_rule ha hz u⟩, ?_⟩
  intro hf
  have he (u : Rn 2) : fderiv ℝ F 0 u = (if u 1 = 0 then u 0 else 0) :=
    (hf.hasFDerivAt.hasLineDerivAt u).unique (line_rule ha hz u)
  have hx : fderiv ℝ F 0 !₂[1, 0] = 1 := by simpa using he !₂[1, 0]
  have hy : fderiv ℝ F 0 !₂[0, 1] = 0 := by simpa using he !₂[0, 1]
  have hd : fderiv ℝ F 0 !₂[1, 1] = 0 := by simpa using he !₂[1, 1]
  have hs : (!₂[1, 1] : Rn 2) = !₂[1, 0] + !₂[0, 1] := by
    ext i
    fin_cases i <;> simp
  rw [hs, map_add, hx, hy, add_zero] at hd
  exact one_ne_zero hd

abbrev EveryFillingHasTheSameNonlinearLineSlopes := @p742_l26

theorem p742_l29 (u : Rn 2) (hu : ‖u‖ = 1) :
    HasDirectionalAt LinearParabolicFilling u 0 (if u 1 = 0 then u 0 else 0) ∧
    (u 1 = 0 ↔ u = !₂[1, 0] ∨ u = !₂[-1, 0]) := by
  refine ⟨tent_direction u hu, ?_, ?_⟩
  · intro hy
    have hs : u 0 ^ 2 = (1 : ℝ) ^ 2 := by simpa [hy] using unit_sq hu
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hx | hx
    · left
      ext i
      fin_cases i
      · exact hx
      · exact hy
    · right
      ext i
      fin_cases i
      · exact hx
      · exact hy
  · rintro (rfl | rfl) <;> rfl

abbrev OnlyHorizontalDirectionsHaveNonzeroSlopes := p742_l29

theorem exercise_12_4_14_a :
    Continuous LinearParabolicFilling ∧
    ∀ u : Rn 2, ‖u‖ = 1 → u ≠ !₂[1, 0] → u ≠ !₂[-1, 0] →
      HasDirectionalAt LinearParabolicFilling u 0 0 := by
  refine ⟨continuous_tent (coord 0) (coord 1), ?_⟩
  intro u hu hp hn
  have h : u 1 ≠ 0 := fun h => ((p742_l29 u hu).2.mp h).elim hp hn
  simpa only [if_neg h] using (p742_l29 u hu).1

abbrev ContinuousFillingAndOffAxisDerivatives := exercise_12_4_14_a

theorem p743_l10 (u : Rn 2) (hu : ‖u‖ = 1) :
    (∑ k, Partial LinearParabolicFilling k 0 * u k) = u 0 ∧
    (HasDirectionalAt LinearParabolicFilling u 0 (u 0) ↔ u 0 = 0 ∨ u 1 = 0) := by
  constructor
  · rw [Fin.sum_univ_two, p713_l18 tent_partials.1, p713_l18 tent_partials.2]
    ring
  · have hd := tent_direction u hu
    constructor
    · intro h
      by_cases hy : u 1 = 0
      · exact Or.inr hy
      · exact Or.inl (by simpa only [if_neg hy] using h.2.unique hd.2)
    · rintro (hx | hy)
      · simpa [hx] using hd
      · simpa [hy] using hd

abbrev PartialFormulaHoldsExactlyOnTheAxes := p743_l10

theorem p744_l06 :
    ∃ u : Rn 2, ‖u‖ = 1 ∧ ¬ HasDirectionalAt LinearParabolicFilling u 0
      (∑ k, Partial LinearParabolicFilling k 0 * u k) := by
  refine ⟨!₂[3 / 5, 4 / 5], oblique_unit, ?_⟩
  rw [(p743_l10 _ oblique_unit).1, (p743_l10 _ oblique_unit).2]
  change ¬ ((3 / 5 : ℝ) = 0 ∨ (4 / 5 : ℝ) = 0)
  norm_num

abbrev DirectionalFormulaNeedsMoreThanPartialExistence := p744_l06

theorem example_12_20 :
    Continuous LinearParabolicFilling ∧
    HasPartialAt LinearParabolicFilling 0 0 1 ∧ HasPartialAt LinearParabolicFilling 1 0 0 ∧
    (∀ u : Rn 2, ‖u‖ = 1 → ∃ a, HasDirectionalAt LinearParabolicFilling u 0 a) ∧
    ¬ DifferentiableAt ℝ LinearParabolicFilling 0 := by
  refine ⟨exercise_12_4_14_a.1, tent_partials.1, tent_partials.2,
    fun u hu => ⟨_, tent_direction u hu⟩, ?_⟩
  obtain ⟨u, hu, h⟩ := p744_l06
  exact fun hf => h (p717_l53 hf hu)

abbrev AllDirectionsWithoutTotalDifferentiability := example_12_20

theorem p742_l12 :
    ∃ F : Rn 2 → ℝ, Continuous F ∧ (∀ k, ∃ d, HasPartialAt F k 0 d) ∧
      (∀ u : Rn 2, ‖u‖ = 1 → ∃ a, HasDirectionalAt F u 0 a) ∧
      ¬ DifferentiableAt ℝ F 0 := by
  refine ⟨LinearParabolicFilling, example_12_20.1, ?_, example_12_20.2.2.2⟩
  intro k
  fin_cases k
  · exact ⟨_, tent_partials.1⟩
  · exact ⟨_, tent_partials.2⟩

abbrev ContinuousCounterexampleWithPartialsAndAllDirections := p742_l12

theorem p742_l14 {F : Rn 2 → ℝ} (h : ¬ ContinuousAt F 0) :
    ¬ DifferentiableAt ℝ F 0 :=
  fun hd => h hd.continuousAt

abbrev DiscontinuityAlreadyObstructsTotalDifferentiability := @p742_l14

theorem figure_12_5 (x s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    LinearParabolicFilling !₂[x, s * x ^ 2] = (1 - s) * x ∧
    LinearParabolicFilling !₂[x, -(s * x ^ 2)] = (1 - s) * x ∧
    (∀ y, x ^ 2 ≤ |y| → LinearParabolicFilling !₂[x, y] = 0) ∧
    Continuous LinearParabolicFilling ∧
    (∀ u : Rn 2, ‖u‖ = 1 → ∃ d, HasDirectionalAt LinearParabolicFilling u 0 d) ∧
    ¬ DifferentiableAt ℝ LinearParabolicFilling 0 := by
  have h : |s * x ^ 2| = s * x ^ 2 := abs_of_nonneg (mul_nonneg hs.1 (sq_nonneg _))
  have he : ParabolicTent x (s * x ^ 2) = (1 - s) * x := by
    have hb : |s * x ^ 2| ≤ x ^ 2 := h.le.trans (mul_le_of_le_one_left (sq_nonneg _) hs.2)
    rw [tent_inside hb, h]
    by_cases hx : x = 0
    · simp [hx]
    · field_simp <;> ring
  refine ⟨he, ?_, fun _ h => tent_outside h, example_12_20.1, example_12_20.2.2.2⟩
  change ParabolicTent x (-(s * x ^ 2)) = _
  simpa only [ParabolicTent, p744_l10, abs_neg] using he

abbrev StraightGeneratorsOfTheTwoSidedTent := figure_12_5

theorem p743_l17 (A B C : ℝ)
    (h : ∀ u : Rn 2, ∀ d, HasDirectionalAt LinearParabolicFilling u 0 d →
      A * u 0 + B * u 1 + C * d = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have hy := h _ _ ((exercise_12_2_7 (v := 0)).2.1.mp tent_partials.2)
  have hx := h _ _ ((exercise_12_2_7 (v := 0)).1.mp tent_partials.1)
  have hd : HasDirectionalAt LinearParabolicFilling !₂[3 / 5, 4 / 5] 0 0 := by
    have hn : (4 / 5 : ℝ) ≠ 0 := by norm_num
    have hd := tent_direction _ oblique_unit
    change HasDirectionalAt _ _ _ (if (4 / 5 : ℝ) = 0 then 3 / 5 else 0) at hd
    rwa [if_neg hn] at hd
  have ho := h _ _ hd
  change A * 0 + B * 1 + C * 0 = 0 at hy
  change A * 1 + B * 0 + C * 1 = 0 at hx
  change A * (3 / 5) + B * (4 / 5) + C * 0 = 0 at ho
  exact ⟨by linarith, by linarith, by linarith⟩

abbrev NoPlaneContainsAllTheGraphTangents := p743_l17

end Bruckner.ElementaryRealAnalysis.Chapter12
