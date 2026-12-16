import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.StripReduction
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.StripAveraging

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Set Filter Topology
local notation "P" => (Fin 2 → ℝ)
local notation "e" i:max => (Pi.single (i : Fin 2) (1:ℝ))
local notation "D" => (fun (i : Fin 2) (f : P → ℝ) (x : P) =>
  fderiv ℝ f x (Pi.single i 1))

def helper_strip_mean (ρ f : P → ℝ) : ℝ := ∫ x, ρ x * f x
noncomputable abbrev WeightedMean := @helper_strip_mean

def helper_strip_density (O : Set P) (ρ : P → ℝ) : Prop :=
  ContDiff ℝ 2 ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ O ∧
    (∀ x, 0 ≤ ρ x) ∧ (∫ x, ρ x) = 1
noncomputable abbrev SmoothProbabilityDensity := @helper_strip_density

def helper_strip_transition (O : Set P) (t ε : ℝ) (ρ σ : P → ℝ) : Prop :=
  ∀ (B : ℝ), 0 ≤ B → ∀ g, helper_strip_constraint O B g →
    |(helper_strip_mean σ (D 1 g) - helper_strip_mean ρ (D 1 g)) -
      t * (helper_strip_mean σ (D 0 g) - helper_strip_mean ρ (D 0 g))| ≤ ε*B
noncomputable abbrev DirectionalMeanControl := @helper_strip_transition

local notation "avg" => helper_strip_mean
local notation "den" => helper_strip_density
local notation "step" => helper_strip_transition
local notation "con" => helper_strip_constraint
variable {O : Set P} {ρ σ f g : P → ℝ} {B t ε : ℝ}

theorem helper_weight_congr (p : den O ρ) (h : EqOn f g O) : avg ρ f = avg ρ g := by
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : ρ x = 0
  · simp [hx]
  rw [h (p.2.2.1 (subset_closure (show x ∈ Function.support ρ from hx)))]
noncomputable abbrev MeanOnDensitySupport := @helper_weight_congr

theorem helper_weight_const (p : den O ρ) (b : ℝ) : avg ρ (fun _ => b) = b := by
  unfold helper_strip_mean
  rw [integral_mul_const,p.2.2.2.2,one_mul]
noncomputable abbrev MeanOfConstant := @helper_weight_const

theorem helper_weight_bound (p : den O ρ) (b : ∀ x ∈ O, |g x| ≤ B) :
    |avg ρ g| ≤ B := by
  have eq : (∫ x, ρ x * B) = B := helper_weight_const p B
  apply le_trans _ eq.le
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le
    ((p.1.continuous.integrable_of_hasCompactSupport p.2.1).mul_const B)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (p.2.2.2.1 x)]
  by_cases hx : ρ x = 0
  · simp [hx]
  exact mul_le_mul_of_nonneg_left (b x (p.2.2.1 (subset_closure
    (show x ∈ Function.support ρ from hx)))) (p.2.2.2.1 x)
noncomputable abbrev MeanBound := @helper_weight_bound

theorem helper_weight_add (p : den O ρ) (u : Continuous f) (v : Continuous g) :
    avg ρ (f + g) = avg ρ f + avg ρ g := by
  have i : Integrable (fun x => ρ x * f x) :=
    (p.1.continuous.mul u).integrable_of_hasCompactSupport p.2.1.mul_right
  have j : Integrable (fun x => ρ x * g x) :=
    (p.1.continuous.mul v).integrable_of_hasCompactSupport p.2.1.mul_right
  simp only [helper_strip_mean, Pi.add_apply,mul_add,integral_add i j]
noncomputable abbrev MeanOfSum := @helper_weight_add

theorem helper_weight_direction (p : den O ρ) (h : ContDiff ℝ 1 g) (t : ℝ) :
    avg ρ (fun x => fderiv ℝ g x (e 1 - t • e 0)) =
      avg ρ (D 1 g) - t * avg ρ (D 0 g) := by
  have a (i) : Continuous (D i g) :=
    (h.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have i : Integrable (fun x => ρ x * D 1 g x) :=
    (p.1.continuous.mul (a 1)).integrable_of_hasCompactSupport p.2.1.mul_right
  unfold helper_strip_mean
  rw [← integral_const_mul,← integral_sub i]
  · apply integral_congr_ae
    filter_upwards with x
    rw [map_sub,map_smul,smul_eq_mul]
    ring
  · exact ((p.1.continuous.mul (a 0)).integrable_of_hasCompactSupport
      p.2.1.mul_right).const_mul _
noncomputable abbrev DirectionalMean := @helper_weight_direction

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
