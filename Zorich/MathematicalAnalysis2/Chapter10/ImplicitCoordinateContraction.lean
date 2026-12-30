import Zorich.MathematicalAnalysis2.Chapter10.ImplicitCoordinateEstimate
import Zorich.MathematicalAnalysis2.Chapter10.ImplicitMatrixContinuity
import Zorich.MathematicalAnalysis2.Chapter10.ImplicitMatrixInvertibility
import Mathlib.Analysis.Calculus.Deriv.Prod

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Metric Set

variable {m n : ℕ}
local notation:max "E" d:arg => EuclideanSpace ℝ (Fin d)
local notation "axis" => EuclideanSpace.basisFun (Fin n) ℝ

-- Encode the array of scalar partials as a field of linear maps B.
-- We do not suppose that F has a differential in y throughout the rectangle.
def scalarPartialsNear (p : E m × E n) (F : E m × E n → E n)
    (B : E m × E n → E n →L[ℝ] E n) :=
  ∀ᶠ q in 𝓝 p, ∀ i j, HasDerivAt
    (fun t : ℝ => implicitComponent F i (q.1, q.2 + t • axis j))
    (euclideanOperatorMatrix (B q) i j) 0

variable {p : E m × E n} {F : E m × E n → E n} {B : E m × E n → E n →L[ℝ] E n}

-- Each column gives the derivative of F along the corresponding axis.
-- Subtract its image under the fixed inverse, as in (10.95).
private theorem coordinateIterationDerivatives (derivatives : scalarPartialsNear p F B)
    (C : E n →L[ℝ] E n) :
    ∀ᶠ q in 𝓝 p, ∀ j, HasDerivAt
      (fun t : ℝ => (q.2 + t • axis j) - C (F (q.1, q.2 + t • axis j)))
      (axis j - C (B q (axis j))) 0 := by
  filter_upwards [derivatives] with q columns
  intro j
  let line := fun t : ℝ => F (q.1, q.2 + t • axis j)
  have entries : HasDerivAt (fun t => (line t).ofLp) (B q (axis j)).ofLp 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    have entry := columns i j
    rw [euclideanOperatorMatrix_entry] at entry
    exact entry
  let pack := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap
  have vector : HasDerivAt line (B q (axis j)) 0 :=
    pack.hasFDerivAt.comp_hasDerivAt 0 entries
  have shift : HasDerivAt (fun t : ℝ => q.2 + t • axis j) (axis j) 0 := by
    simpa only [zero_add, one_smul, Pi.add_def] using
      (hasDerivAt_const (x := (0 : ℝ)) q.2).add ((hasDerivAt_id' 0).smul_const (axis j))
  exact shift.sub (C.hasFDerivAt.comp_hasDerivAt 0 vector)

-- PDF 119:55–120:44. Each axis derivative of g vanishes at p.
-- Make every column small enough to absorb the factor n in the axis estimate.
theorem coordinateContraction (derivatives : scalarPartialsNear p F B)
    (continuous : ContinuousAt B p) {C : E n →L[ℝ] E n} (left : Function.LeftInverse C (B p)) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ ball p.1 r, ∀ y ∈ closedBall p.2 r, ∀ z ∈ closedBall p.2 r,
      dist (z - C (F (x,z))) (y - C (F (x,y))) ≤ (1 / 2 : ℝ) * dist z y := by
  let D := fun (q : E m × E n) (j : Fin n) => axis j - C (B q (axis j))
  let L := (1 / 2 : ℝ) / (n + 1)
  have positive : 0 < L := by unfold L; positivity
  have small : ∀ᶠ q in 𝓝 p, ∀ j, ‖D q j‖ ≤ L := by
    apply eventually_all.mpr
    intro j
    have tends : ContinuousAt (fun q => D q j) p :=
      continuousAt_const.sub (C.continuous.continuousAt.comp
        (continuous.clm_apply continuousAt_const))
    have zero : D p j = 0 := sub_eq_zero.mpr (left (axis j)).symm
    exact (tends.norm.eventually (gt_mem_nhds (by simpa only [zero, norm_zero] using positive :
      ‖D p j‖ < L))).mono fun _ h => h.le
  obtain ⟨R, pos, control⟩ := Metric.mem_nhds_iff.mp
    ((coordinateIterationDerivatives derivatives C).and small)
  let r := R / (2 * n + 2 : ℝ)
  have radius : 0 < r := by unfold r; positivity
  have wide : (2 * n + 1 : ℝ) * r < R := by
    have eq : (2 * n + 2 : ℝ) * r = R := mul_div_cancel₀ R (by positivity)
    linarith
  have smaller : r < R := by nlinarith [(Nat.cast_nonneg (α := ℝ) n)]
  have factor : n * L ≤ (1 / 2 : ℝ) := by
    have eq : (n + 1 : ℝ) * L = 1 / 2 := mul_div_cancel₀ _ (by positivity)
    linarith
  refine ⟨r, radius, ?_⟩
  intro x hx y hy z hz
  have near (v : E n) (hv : v ∈ ball p.2 R) : (x,v) ∈ ball p R := by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (lt_trans (mem_ball.mp hx) smaller) hv
  rw [dist_eq_norm, dist_eq_norm]
  have estimate := estimateFromAxisDerivatives (fun u => u - C (F (x,u)))
    (fun v => D (x,v)) wide positive.le (fun v hv => (control (near v hv)).1)
    (fun v hv => (control (near v hv)).2) hy hz
  exact estimate.trans (mul_le_mul_of_nonneg_right factor (norm_nonneg _))

end
end Zorich.MathematicalAnalysis2.Chapter10
