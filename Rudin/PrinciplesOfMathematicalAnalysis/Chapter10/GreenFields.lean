import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.VectorStokes

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
open scoped Matrix
local notation "R" n:max => Fin n → ℝ
local notation "v" i:max => (Pi.single i (1:ℝ))
variable {n : ℕ} {E : Set (R n)} {g h : (R n) → ℝ} {x : R n}

def helper_nabla (h : (R n) → ℝ) (x : R n) (i : Fin n) := fderiv ℝ h x (v i)
noncomputable abbrev CoordinateGradient := @helper_nabla

def helper_div (f : (R n) → R n) (x : R n) := ∑ i, fderiv ℝ (fun z => f z i) x (v i)
noncomputable abbrev CoordinateDivergence := @helper_div

def helper_weighted (g h : (R n) → ℝ) (x : R n) := g x • helper_nabla h x
noncomputable abbrev WeightedGradient := @helper_weighted

def helper_skew_field (g h : (R n) → ℝ) := helper_weighted g h - helper_weighted h g
noncomputable abbrev GreenDifferenceField := @helper_skew_field

local notation "G" => helper_nabla
local notation "D" => helper_div
local notation "W" => helper_weighted
local notation "A" => helper_skew_field

theorem helper_nabla_c1 (o : IsOpen E) (a : ContDiffOn ℝ 2 h E) :
    ContDiffOn ℝ 1 (G h) E := by
  intro y hy
  exact (contDiffAt_pi.mpr fun i =>
    ((a.contDiffAt (o.mem_nhds hy)).fderiv_right (m := 1) le_rfl).clm_apply
      contDiffAt_const).contDiffWithinAt
noncomputable abbrev CoordinateGradientSmooth := @helper_nabla_c1

theorem helper_weighted_c1 (o : IsOpen E) (a : ContDiffOn ℝ 2 g E)
    (b : ContDiffOn ℝ 2 h E) : ContDiffOn ℝ 1 (W g h) E :=
  (a.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).smul (helper_nabla_c1 o b)
noncomputable abbrev WeightedGradientSmooth := @helper_weighted_c1

theorem exercise_10_31 (o : IsOpen E) (a : ContDiffOn ℝ 2 g E)
    (b : ContDiffOn ℝ 2 h E) (m : x ∈ E) :
    D (W g h) x = g x * D (G h) x + G g x ⬝ᵥ G h x := by
  unfold helper_div dotProduct
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have u := ((a.contDiffAt (o.mem_nhds m)).differentiableAt (by norm_num)).hasFDerivAt
  have l := (((contDiffOn_pi.mp (helper_nabla_c1 o b) i).contDiffAt
    (o.mem_nhds m)).differentiableAt one_ne_zero).hasFDerivAt
  have d : fderiv ℝ (fun z => W g h z i) x = _ := (u.mul l).fderiv
  rw [d]
  simp [helper_nabla];ring
noncomputable abbrev WeightedGradientDivergence := @exercise_10_31

theorem helper_skew_div (o : IsOpen E) (a : ContDiffOn ℝ 2 g E)
    (b : ContDiffOn ℝ 2 h E) (m : x ∈ E) :
    D (A g h) x = g x * D (G h) x - h x * D (G g) x := by
  trans D (W g h) x - D (W h g) x
  · unfold helper_div
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have u := (((contDiffOn_pi.mp (helper_weighted_c1 o a b) i).contDiffAt
      (o.mem_nhds m)).differentiableAt one_ne_zero).hasFDerivAt
    have l := (((contDiffOn_pi.mp (helper_weighted_c1 o b a) i).contDiffAt
      (o.mem_nhds m)).differentiableAt one_ne_zero).hasFDerivAt
    have d : fderiv ℝ (fun z => A g h z i) x = _ := (u.sub l).fderiv
    rw [d]; rfl
  rw [exercise_10_31 o a b m,exercise_10_31 o b a m,dotProduct_comm]
  ring
noncomputable abbrev GreenDifferenceDivergence := @helper_skew_div

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
