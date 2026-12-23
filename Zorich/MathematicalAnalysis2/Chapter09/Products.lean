import Zorich.MathematicalAnalysis2.Chapter09.Metrics
import Zorich.MathematicalAnalysis1.Chapter07.Distance

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Zorich.MathematicalAnalysis1.Chapter07

variable {X Y : Type*} {d₁ : X → X → ℝ} {d₂ : Y → Y → ℝ}

-- PDF 24:37–25:16. Keep the metrics independent, as each factor may
-- itself carry one of several different distances.
def p025_l05 (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ) (x y : X × Y) :=
  √(d₁ x.1 y.1 ^ 2 + d₂ x.2 y.2 ^ 2)

def p025_l10 (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ) (x y : X × Y) :=
  d₁ x.1 y.1 + d₂ x.2 y.2

-- The printed first comparison uses the second coordinate of y. This
-- can be read literally only when both coordinates have the same type.
def p025_l15_printed (d₁ d₂ : X → X → ℝ) (x y : X × X) :=
  max (d₁ x.1 y.2) (d₂ x.2 y.2)

theorem p025_l15_obstruction :
    ¬ definition_9_1_1 (p025_l15_printed (dist : ℝ → ℝ → ℝ) dist) := by
  intro metric
  have diagonal := (metric.zero (0,1) (0,1)).mpr rfl
  norm_num [p025_l15_printed, Real.dist_eq] at diagonal

def p025_l15_corrected (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ) (x y : X × Y) :=
  max (d₁ x.1 y.1) (d₂ x.2 y.2)

private lemma planarTriangle (a b c d : ℝ) :
    √((a+c)^2 + (b+d)^2) ≤ √(a^2+b^2) + √(c^2+d^2) := by
  have triangle := p430_l34 (!₂[a,b] : Point 2) 0 !₂[-c,-d]
  rw [p430_l08, p430_l08, p430_l08] at triangle
  simpa [Fin.sum_univ_two] using triangle

theorem p025_l16_euclidean (first : definition_9_1_1 d₁) (second : definition_9_1_1 d₂) :
    definition_9_1_1 (p025_l05 d₁ d₂) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold p025_l05
    rw [Real.sqrt_eq_zero (by positivity)]
    constructor
    · intro zero
      exact Prod.ext ((first.zero _ _).mp (by nlinarith [sq_nonneg (d₂ x.2 y.2)]))
        ((second.zero _ _).mp (by nlinarith [sq_nonneg (d₁ x.1 y.1)]))
    rintro rfl
    rw [(first.zero _ _).mpr rfl, (second.zero _ _).mpr rfl]
    norm_num
  · intro x y
    unfold p025_l05
    rw [first.symmetry x.1, second.symmetry x.2]
  intro x y z
  refine (Real.sqrt_le_sqrt ?_).trans (planarTriangle (d₁ x.1 y.1) (d₂ x.2 y.2)
    (d₁ y.1 z.1) (d₂ y.2 z.2))
  exact add_le_add
    (pow_le_pow_left₀ (p018_l25 first _ _) (first.triangle _ _ _) 2)
    (pow_le_pow_left₀ (p018_l25 second _ _) (second.triangle _ _ _) 2)

theorem p025_l16_sum (first : definition_9_1_1 d₁) (second : definition_9_1_1 d₂) :
    definition_9_1_1 (p025_l10 d₁ d₂) := by
  unfold p025_l10
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    rw [add_eq_zero_iff_of_nonneg (p018_l25 first _ _) (p018_l25 second _ _),
      first.zero, second.zero, Prod.ext_iff]
  · intro x y
    rw [first.symmetry x.1, second.symmetry x.2]
  intro x y z
  linarith [first.triangle x.1 y.1 z.1, second.triangle x.2 y.2 z.2]

theorem p025_l16_max (first : definition_9_1_1 d₁) (second : definition_9_1_1 d₂) :
    definition_9_1_1 (p025_l15_corrected d₁ d₂) := by
  unfold p025_l15_corrected
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro zero
      have upper := max_le_iff.mp zero.le
      exact Prod.ext ((first.zero _ _).mp (upper.1.antisymm (p018_l25 first _ _)))
        ((second.zero _ _).mp (upper.2.antisymm (p018_l25 second _ _)))
    rintro rfl
    rw [(first.zero _ _).mpr rfl, (second.zero _ _).mpr rfl, max_self]
  · intro x y
    rw [first.symmetry x.1, second.symmetry x.2]
  intro x y z
  exact max_le ((first.triangle _ _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
    ((second.triangle _ _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))

-- PDF 25:17–21. Each of the three choices is a product metric.
def definition_9_1_10 (d₁ : X → X → ℝ) (d₂ : Y → Y → ℝ) (d : X × Y → X × Y → ℝ) : Prop :=
  d = p025_l05 d₁ d₂ ∨ d = p025_l10 d₁ d₂ ∨ d = p025_l15_corrected d₁ d₂

-- PDF 25:22–25. The usual Euclidean distance picks the first choice.
theorem example_9_1_16 :
    ∃ e : (ℝ × ℝ) ≃ Point 2, ∀ x y, dist (e x) (e y) = p025_l05 dist dist x y := by
  let e : (ℝ × ℝ) ≃ Point 2 :=
    { toFun := fun x => !₂[x.1, x.2]
      invFun := fun x => (x 0, x 1)
      left_inv := fun _ => rfl
      right_inv := fun x => by ext i; fin_cases i <;> rfl }
  exact ⟨e, fun x y => by simp [e, p025_l05, EuclideanSpace.dist_eq, Fin.sum_univ_two]⟩

theorem p025_l24 :
    ∃ e : (Point 2 × ℝ) ≃ Point 3, ∀ x y, dist (e x) (e y) = p025_l05 dist dist x y := by
  let e : (Point 2 × ℝ) ≃ Point 3 :=
    { toFun := fun x => !₂[x.1 0, x.1 1, x.2]
      invFun := fun x => (!₂[x 0, x 1], x 2)
      left_inv := fun x => by
        apply Prod.ext
        · ext i
          fin_cases i <;> rfl
        · rfl
      right_inv := fun x => by ext i; fin_cases i <;> rfl }
  refine ⟨e, fun x y => ?_⟩
  simp [e, p025_l05, EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_two,
    Real.sq_sqrt (by positivity : 0 ≤ dist (x.1 0) (y.1 0)^2 + dist (x.1 1) (y.1 1)^2)]

abbrev EuclideanProductDistance := @p025_l05
abbrev SumProductDistance := @p025_l10
abbrev PrintedMaximumDistance := @p025_l15_printed
abbrev CrossedCoordinates := @p025_l15_obstruction
abbrev MaximumProductDistance := @p025_l15_corrected
abbrev EuclideanProductMetric := @p025_l16_euclidean
abbrev SumProductMetric := @p025_l16_sum
abbrev MaximumProductMetric := @p025_l16_max
abbrev DirectProductMetric := @definition_9_1_10
abbrev PlaneProduct := @example_9_1_16
abbrev SpaceProduct := @p025_l24

end
end Zorich.MathematicalAnalysis2.Chapter09
