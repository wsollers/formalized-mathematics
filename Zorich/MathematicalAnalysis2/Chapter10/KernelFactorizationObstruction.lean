import Zorich.MathematicalAnalysis2.Chapter10.KernelFactorization
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Metric

namespace EndpointFactor

abbrev Interval := Icc (0 : ℝ) 1
abbrev Curves := C(Interval,ℝ)
def left : Interval := ⟨0, le_rfl, zero_le_one⟩
def coordinate : Curves := ⟨Subtype.val, continuous_subtype_val⟩

-- Multiply by the coordinate, and evaluate at the left endpoint.
def multiply : Curves →L[ℝ] Curves where
  toFun x := coordinate * x
  map_add' x y := mul_add coordinate x y
  map_smul' c x := mul_smul_comm c coordinate x
  cont := continuous_const.mul continuous_id
def evaluate : Curves →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ left

theorem productValue (x : Curves) (t : Interval) : multiply x t = t.val * x t := rfl

-- A function annihilated by multiplication vanishes at positive
-- arguments. Continuity at the left endpoint forces its value there.
theorem kernel : LinearMap.ker multiply.toLinearMap < LinearMap.ker evaluate.toLinearMap := by
  constructor
  · intro x member
    change multiply x = 0 at member
    change x left = 0
    by_contra different
    have positive := dist_pos.mpr different
    obtain ⟨δ, width, close⟩ := Metric.continuousAt_iff.mp (x.continuous.continuousAt (x := left))
      (dist (x left) 0) positive
    let s := min 1 (δ/2)
    have pos : 0 < s := lt_min zero_lt_one (half_pos width)
    let t : Interval := ⟨s,pos.le,min_le_left _ _⟩
    have near : dist t left < δ := by
      change dist s (0 : ℝ) < δ
      rw [Real.dist_eq, sub_zero, abs_of_pos pos]
      exact (min_le_right _ _).trans_lt (half_lt_self width)
    have zero : s * x t = 0 := DFunLike.congr_fun member t
    have impossible := close near
    rw [(mul_eq_zero.mp zero).resolve_left pos.ne', dist_comm] at impossible
    exact (lt_irrefl _) impossible
  · intro reverse
    have vanishes : coordinate ∈ LinearMap.ker evaluate.toLinearMap := rfl
    have zero : multiply coordinate = 0 := reverse vanishes
    let right : Interval := ⟨1,zero_le_one,le_rfl⟩
    have impossible : (1 : ℝ) * 1 = 0 := DFunLike.congr_fun zero right
    norm_num at impossible

-- The test function xε(t) = ε/(ε+t) has xε(0) = 1,
-- whereas the product t xε(t) never exceeds ε.
def test (ε : ℝ) (positive : 0 < ε) : Curves :=
  ⟨fun t => ε / (ε + t.val), continuous_const.div (continuous_const.add continuous_subtype_val)
    (fun t => (add_pos_of_pos_of_nonneg positive t.property.1).ne')⟩

theorem noFactor : ¬ ∃ L : Curves →L[ℝ] ℝ, evaluate = L.comp multiply := by
  rintro ⟨L, factor⟩
  let ε := 1 / (‖L‖ + 1)
  have positive : 0 < ε := by unfold ε; positivity
  let x := test ε positive
  have value : evaluate x = 1 := by
    change ε / (ε + 0) = 1
    rw [add_zero, div_self positive.ne']
  have size : ‖multiply x‖ ≤ ε := by
    apply (ContinuousMap.norm_le _ positive.le).mpr
    intro t
    rw [productValue]
    have nonnegative := t.property.1
    have denominator := add_pos_of_pos_of_nonneg positive nonnegative
    change ‖t.val * (ε / (ε + t.val))‖ ≤ ε
    rw [Real.norm_of_nonneg (by positivity), ← mul_div_assoc, div_le_iff₀ denominator]
    nlinarith
  have bound := (L.le_opNorm (multiply x)).trans (mul_le_mul_of_nonneg_left size (norm_nonneg L))
  have image : L (multiply x) = 1 := (DFunLike.congr_fun factor x).symm.trans value
  rw [image, norm_one] at bound
  have small : ‖L‖ * ε < 1 := by
    unfold ε
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ (by positivity : 0 < ‖L‖ + 1)]
    linarith
  exact (not_lt_of_ge bound) small

end EndpointFactor
open EndpointFactor

-- PDF 122:46–50. From printed page 57 on, ℒ denotes continuous
-- transformations. Even strict kernel inclusion does not suffice.
theorem exercise_10_7_6_a_obstruction :
    ∃ (A : Curves →L[ℝ] Curves) (B : Curves →L[ℝ] ℝ),
      LinearMap.ker A.toLinearMap < LinearMap.ker B.toLinearMap ∧
      ¬ ∃ L : Curves →L[ℝ] ℝ, B = L.comp A :=
  ⟨multiply,evaluate,kernel,noFactor⟩

abbrev KernelInclusionDoesNotGiveContinuousFactor := exercise_10_7_6_a_obstruction

end
end Zorich.MathematicalAnalysis2.Chapter10
