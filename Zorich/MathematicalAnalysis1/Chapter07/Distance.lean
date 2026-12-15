import Zorich.MathematicalAnalysis1.Chapter05.Extrema
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Zorich.MathematicalAnalysis1.Chapter07
noncomputable section
open Set Filter Topology MeasureTheory

-- 429:27-430:5 definition Point | An ordered real tuple with Euclidean distance.
abbrev p429_l27 (m : ℕ) := EuclideanSpace ℝ (Fin m)

variable {m : ℕ}

-- 429:7-13 definition ScalarField | A numerical response to an ordered tuple of factors.
abbrev p429_l07 (m : ℕ) := p429_l27 m → ℝ

-- 429:14-14 example RectangleArea | Two side differences multiply to give area.
theorem p429_l14 (a b : Fin 2 → ℝ) (h : a ≤ b) :
    (volume (Icc a b)).toReal = (b 0 - a 0) * (b 1 - a 1) := by
  rw [Real.volume_Icc_pi_toReal h, Fin.prod_univ_two]

-- 429:14-20 example GasVolume | For positive mass, temperature and pressure the gas equation uniquely determines the volume.
theorem p429_l15 (R : ℝ) (x : p429_l27 3) (hx : ∀ i, 0 < x i) (V : ℝ) :
    x 2 * V = R * x 0 * x 1 ↔ V = R * (x 0 * x 1) / x 2 := by
  rw [eq_div_iff (hx 2).ne', mul_comm (x 2), mul_assoc R]

-- 430:6-7 definition Coordinate | Book coordinate i+1 is slot i.
abbrev p430_l06 (i : Fin m) (x : p429_l27 m) := x i

-- 430:8-30 formula EuclideanDistance | (7.1) Distance in real coordinates.
theorem p430_l08 (x y : p429_l27 m) :
    dist x y = Real.sqrt (∑ i, (x i - y i)^2) := by
  simp only [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]

-- 430:31-31 property DistanceNonnegative | The distance is nonnegative.
theorem p430_l31 (x y : p429_l27 m) : 0 ≤ dist x y := dist_nonneg

-- 430:32-32 property DistanceSeparation | Zero distance is equivalent to coincidence.
theorem p430_l32 (x y : p429_l27 m) : dist x y = 0 ↔ x = y := dist_eq_zero

-- 430:33-33 property DistanceSymmetry | Reversal preserves distance.
theorem p430_l33 (x y : p429_l27 m) : dist x y = dist y x := dist_comm x y

-- 430:34-36 property EuclideanTriangle | Apply Minkowski at exponent two to the two arrays of unsigned differences.
theorem p430_l34 (x y z : p429_l27 m) : dist x z ≤ dist x y + dist y z := by
  have h := Chapter05.p261_l17 (fun i => dist (x i) (y i)) (fun i => dist (y i) (z i))
    (fun _ => dist_nonneg) (fun _ => dist_nonneg) (p := 2) (by norm_num)
  simp only [EuclideanSpace.dist_eq]
  refine le_trans (b := Real.sqrt (∑ i, (dist (x i) (y i) + dist (y i) (z i))^2))
    (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ dist_nonneg (dist_triangle _ _ _) 2)) ?_
  simpa [Real.sqrt_eq_rpow, Real.rpow_two] using h

-- 430:37-39 definition MetricFromLaws | Construct a metric space from the four laws on a type.
def p430_l37 {X : Type*} (d : X → X → ℝ) (_ : ∀ x y, 0 ≤ d x y)
    (sep : ∀ x y, d x y = 0 ↔ x = y) (sym : ∀ x y, d x y = d y x)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) : MetricSpace X where
  dist := d
  dist_self x := (sep x x).mpr rfl
  dist_comm := sym
  dist_triangle := tri
  eq_of_dist_eq_zero := (sep _ _).mp

-- 430:40-41 claim TupleMetric | The metric obtained this way is the standard one.
theorem p430_l40 : p430_l37 (dist : p429_l27 m → _ → ℝ) p430_l31 p430_l32
    p430_l33 p430_l34 = (inferInstance : MetricSpace (p429_l27 m)) := MetricSpace.ext rfl

-- 430:49-59 formula EuclideanCoordinateBounds | (7.2) Each coordinate distance is bounded by the full distance, itself bounded by √m times an attained maximum.
theorem p430_l49 (x y : p429_l27 m) (i : Fin m) :
    |x i - y i| ≤ dist x y ∧ ∃ j, (∀ k, |x k - y k| ≤ |x j - y j|) ∧
      dist x y ≤ Real.sqrt m * |x j - y j| := by
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun k => |x k - y k|)
    ⟨i, Finset.mem_univ _⟩
  refine ⟨by simpa [Real.dist_eq] using PiLp.dist_apply_le x y i, j,
    fun k => hj k (Finset.mem_univ k), ?_⟩
  rw [EuclideanSpace.dist_eq]
  calc
    _ ≤ Real.sqrt (∑ _ : Fin m, |x j - y j| ^ 2) := by
      apply Real.sqrt_le_sqrt
      exact Finset.sum_le_sum fun k hk => by
        rw [Real.dist_eq]
        exact pow_le_pow_left₀ (abs_nonneg _) (hj k hk) _
    _ = _ := by simp [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq_eq_abs]

-- 430:60-61 claim CoordinateCloseness | Two moving tuples approach one another exactly when each pair of coordinates does.
theorem p430_l60 {X : Type*} {l : Filter X} (x y : X → p429_l27 m) :
    Tendsto (fun t => dist (x t) (y t)) l (𝓝 0) ↔
    ∀ i, Tendsto (fun t => dist (x t i) (y t i)) l (𝓝 0) := by
  constructor
  · exact fun h i => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun _ => dist_nonneg) (fun t => PiLp.dist_apply_le (x t) (y t) i)
  intro h
  simpa [EuclideanSpace.dist_eq] using
    (tendsto_finsetSum Finset.univ (fun i _ => (h i).pow 2)).sqrt

-- 430:62-64 claim RealLineIdentification | Evaluation in the only slot is bijective and preserves real distance.
theorem p430_l62 : Function.Bijective (p430_l06 (m := 1) 0) ∧
    ∀ x y : p429_l27 1, dist x y = |x 0 - y 0| := by
  refine ⟨⟨?_,fun a => ⟨WithLp.toLp 2 (fun _ => a), rfl⟩⟩, fun x y => ?_⟩
  · intro x y h
    ext i
    rw [Fin.eq_zero i]
    exact h
  · simp [p430_l08, Real.sqrt_sq_eq_abs]

abbrev Point := @p429_l27
abbrev ScalarField := @p429_l07
abbrev RectangleArea := @p429_l14
abbrev GasVolume := @p429_l15
abbrev Coordinate := @p430_l06
abbrev EuclideanDistance := @p430_l08
abbrev DistanceNonnegative := @p430_l31
abbrev DistanceSeparation := @p430_l32
abbrev DistanceSymmetry := @p430_l33
abbrev EuclideanTriangle := @p430_l34
abbrev MetricFromLaws := @p430_l37
abbrev TupleMetric := @p430_l40
abbrev EuclideanCoordinateBounds := @p430_l49
abbrev CoordinateCloseness := @p430_l60
abbrev RealLineIdentification := @p430_l62

end
end Zorich.MathematicalAnalysis1.Chapter07
