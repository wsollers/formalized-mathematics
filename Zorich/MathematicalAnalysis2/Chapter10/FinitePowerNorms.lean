import Zorich.MathematicalAnalysis2.Chapter10.Norms
import Zorich.MathematicalAnalysis1.Chapter05.Extrema

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology
open Zorich.MathematicalAnalysis2.Chapter09
open Zorich.MathematicalAnalysis1.Chapter05

variable {n : ℕ} {p q : ℝ} {V : Fin n → Type*} [∀ i, NormedAddCommGroup (V i)]

-- PDF 60:28–35 and PDF 61:3–10. The same calculation works for
-- coordinates that are themselves vectors. First collect their lengths.
def formula_10_9 (p : ℝ) (x : ∀ i, V i) := powerLength p (fun i => ‖x i‖)

def formula_10_4 (p : ℝ) (x : Fin n → ℝ) := (∑ i, |x i|^p)^(1/p)

private theorem nonnegative (p : ℝ) (x : ∀ i, V i) : 0 ≤ formula_10_9 p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (x i)) p) _

private theorem power_sum (positive : 0 < p) (x : ∀ i, V i) :
    (formula_10_9 p x)^p = ∑ i, ‖x i‖^p := by
  unfold formula_10_9 powerLength
  rw [one_div, Real.rpow_inv_rpow (Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg (norm_nonneg (x i)) p) positive.ne']

private theorem coordinate_bound (positive : 0 < p) (x : ∀ i, V i) (i : Fin n) :
    ‖x i‖ ≤ formula_10_9 p x := by
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (nonnegative _ _) positive).mp
  rw [power_sum positive]
  exact Finset.single_le_sum (fun j _ => Real.rpow_nonneg (norm_nonneg (x j)) p)
    (Finset.mem_univ i)

-- Apply the scalar Minkowski inequality from Volume I after the
-- triangle inequality in each factor. At p = 1 just add the bounds.
private theorem triangle (hp : 1 ≤ p) (x y : ∀ i, V i) :
    formula_10_9 p (x+y) ≤ formula_10_9 p x + formula_10_9 p y := by
  rcases hp.eq_or_lt with rfl | strict
  · simp only [formula_10_9, powerLength, Pi.add_apply, div_one, Real.rpow_one]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => norm_add_le (x i) (y i)
  have positive := zero_lt_one.trans strict
  let a := fun i => ‖x i‖
  let b := fun i => ‖y i‖
  have left (i) : powerDomain p (a i) := ⟨norm_nonneg _, fun h => (positive.not_gt h).elim⟩
  have right (i) : powerDomain p (b i) := ⟨norm_nonneg _, fun h => (positive.not_gt h).elim⟩
  refine le_trans ?_ ((p261_l18 a b left right positive.ne' strict.ne').1 strict)
  unfold formula_10_9 powerLength
  apply Real.rpow_le_rpow
  · exact Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _
  · exact Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _)
      (norm_add_le (x i) (y i)) positive.le
  positivity

theorem example_10_1_6 (K : Type*) [NormedField K] [∀ i, NormedSpace K (V i)]
    (hp : 1 ≤ p) : definition_10_1_1 K (formula_10_9 (V := V) p) := by
  have positive := zero_lt_one.trans_le hp
  refine ⟨fun x => ?_, fun c x => ?_, triangle hp⟩
  · constructor
    · intro zero
      funext i
      exact norm_eq_zero.mp (le_antisymm ((coordinate_bound positive x i).trans_eq zero)
        (norm_nonneg _))
    rintro rfl
    simp [formula_10_9, powerLength, Real.zero_rpow positive.ne',
      Real.zero_rpow (inv_ne_zero positive.ne')]
  unfold formula_10_9 powerLength
  simp_rw [Pi.smul_apply, norm_smul, Real.mul_rpow (norm_nonneg c) (norm_nonneg _)]
  rw [← Finset.mul_sum, Real.mul_rpow (Real.rpow_nonneg (norm_nonneg c) p)
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (x i)) p),
    one_div, Real.rpow_rpow_inv (norm_nonneg c) positive.ne']

theorem example_10_1_5 (hp : 1 ≤ p) :
    definition_10_1_1 ℝ (formula_10_4 (n := n) p) :=
  example_10_1_6 (V := fun _ : Fin n => ℝ) ℝ hp

-- PDF 60:36–38. Bound the extra power q−p of each coordinate
-- by the corresponding power of the p-norm.
theorem productNormAntitone (hp : 1 ≤ p) (order : p ≤ q) (x : ∀ i, V i) :
    formula_10_9 q x ≤ formula_10_9 p x := by
  have positive := zero_lt_one.trans_le hp
  have larger := positive.trans_le order
  have extra := sub_nonneg.mpr order
  have split (a : ℝ) (ha : 0 ≤ a) : a^q = a^p * a^(q-p) := by
    rw [← Real.rpow_add_of_nonneg ha positive.le extra, add_sub_cancel]
  apply (Real.rpow_le_rpow_iff (nonnegative _ _) (nonnegative _ _) larger).mp
  rw [power_sum larger, split _ (nonnegative _ _), power_sum positive, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [split _ (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (coordinate_bound positive x i) extra)
    (Real.rpow_nonneg (norm_nonneg _) _)

theorem formula_10_5 (hp : 1 ≤ p) (order : p ≤ q) (x : Fin n → ℝ) :
    formula_10_4 q x ≤ formula_10_4 p x :=
  productNormAntitone hp order x

-- PDF 60:39–44. In (9.4)–(9.5) take the second vector to be zero.
def formula_10_7 (x : Fin n → ℝ) := ‖x‖

theorem p060_l43 (hn : 0 < n) (x : Fin n → ℝ) :
    IsGreatest (range fun i => |x i|) (formula_10_7 x) := by
  simpa [formula_10_7] using p020_l18 hn x 0

theorem formula_10_6 (hn : 0 < n) (x : Fin n → ℝ) :
    Tendsto (fun p : ℝ => formula_10_4 p x) atTop (𝓝 (formula_10_7 x)) := by
  simpa [formula_10_4, formula_10_7, p019_l33] using (example_9_1_6 hn).2 x 0

-- PDF 60:45–47 and PDF 61:11–14. Each summand is at most the maximum.
theorem p061_l11 (hp : 1 ≤ p) (x : ∀ i, V i) :
    ‖x‖ ≤ formula_10_9 p x ∧ formula_10_9 p x ≤ formula_10_9 1 x ∧
      formula_10_9 1 x ≤ (n : ℝ) * ‖x‖ := by
  have lower := (pi_norm_le_iff_of_nonneg (nonnegative p x)).mpr
    (coordinate_bound (zero_lt_one.trans_le hp) x)
  refine ⟨lower, productNormAntitone le_rfl hp x, ?_⟩
  simp only [formula_10_9, powerLength, div_one, Real.rpow_one]
  exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => norm_le_pi_norm x i).trans_eq (by simp)

theorem formula_10_8 (hp : 1 ≤ p) (x : Fin n → ℝ) :
    formula_10_7 x ≤ formula_10_4 p x ∧ formula_10_4 p x ≤ formula_10_4 1 x ∧
      formula_10_4 1 x ≤ (n : ℝ) * formula_10_7 x :=
  p061_l11 hp x

theorem p061_l12 (K : Type*) [NormedField K] [∀ i, NormedSpace K (V i)] :
    definition_10_1_1 K (fun x : ∀ i, V i => ‖x‖) :=
  definition_10_1_1.ofNormedSpace K _

-- PDF 60:48–49. A p-Cauchy sequence is maximum-norm Cauchy.
-- Apply the other half of (10.8) to its limit in the maximum metric.
theorem p060_l48 (n : ℕ) (hp : 1 ≤ p) :
    definition_10_1_4 (example_10_1_5 (n := n) hp) := by
  apply (banachCriterion _).mpr
  intro u cauchy
  have maximum : CauchySeq u := by
    apply (definition_9_5_1 _).mpr
    intro ε positive
    obtain ⟨N, tail⟩ := cauchy ε positive
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    exact (formula_10_8 hp _).1.trans_lt (tail i hi j hj)
  obtain ⟨x, limit⟩ := (definition_9_5_3 _).mp (example_9_5_3 n 1).1 u maximum
  have small := ((definition_9_5_2 u x).mp limit).const_mul (n : ℝ)
  rw [mul_zero] at small
  refine ⟨x, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small
    (fun i => (p059_l33 (example_10_1_5 hp) _).1) (fun i => ?_)⟩
  rw [dist_eq_norm]
  exact (formula_10_8 hp _).2.1.trans (formula_10_8 hp _).2.2

abbrev CoordinatePowerNorm := @formula_10_4
abbrev CoordinatePowerNormAxioms := @example_10_1_5
abbrev LargerExponentSmallerNorm := @formula_10_5
abbrev PowerNormLimitAtInfinity := @formula_10_6
abbrev MaximumNorm := @formula_10_7
abbrev LargestAbsoluteCoordinate := @p060_l43
abbrev FiniteNormBounds := @formula_10_8
abbrev FinitePowerNormCompleteness := @p060_l48
abbrev ProductPowerNorm := @formula_10_9
abbrev ProductPowerNormAxioms := @example_10_1_6
abbrev FiniteProductNormBounds := @p061_l11
abbrev ProductMaximumNormAxioms := @p061_l12

end
end Zorich.MathematicalAnalysis2.Chapter10
