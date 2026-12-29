import Zorich.MathematicalAnalysis2.Chapter10.CycloidComparison
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real Filter Topology

variable {g r a b u : ℝ} {p : descentTrack}

theorem firstArchCoordinates (r θ : ℝ) :
    descentCycloid r (2 * θ) =
      (2 * r * sin θ ^ 2, 2 * r * θ - 2 * r * sin θ * cos θ) := by
  rw [descentCycloid, cos_two_mul_eq_one_sub, sin_two_mul]
  congr 1 <;> ring

theorem differenceOnFirstArch (r : ℝ) {θ : ℝ} (inside : θ ∈ Ioo 0 π) :
    cycloidDifference r θ (descentCycloid r (2 * θ)) = 0 := by
  have positive := sin_pos_of_pos_of_lt_pi inside.1 inside.2
  rw [firstArchCoordinates, cycloidDifference, phaseCotangent]
  dsimp
  field_simp
  ring

-- For Problem 5(d) and Problem 6(a) choose the offset so that the comparison
-- angle reaches θ at the endpoint. A point on or beyond the
-- supporting line cannot be reached any earlier.
theorem supportTimeBound {θ : ℝ}
    (gravity : 0 < g) (radius : 0 < r) (ordered : a ≤ b)
    (path : AdmissibleDescent g a b p) (origin : p a = (0,0))
    (inside : θ ∈ Ioo 0 π) (beyond : cycloidDifference r θ (p b) ≤ 0) :
    θ ≤ descentPhase g r a p b := by
  by_contra! early
  let δ := θ - descentPhase g r a p b
  have positive : 0 < δ := sub_pos.mpr early
  have last : descentPhase g r a p b + δ = θ := by unfold δ; ring
  have compare := cycloidComparison gravity radius path
    (left_mem_Icc.mpr ordered) (right_mem_Icc.mpr ordered) ordered (δ := δ)
    (by rw [phaseStart, zero_add]; exact positive) (by rw [last]; exact inside.2)
  rw [last, phaseStart, zero_add, origin] at compare
  have start := compare.trans beyond
  simp only [cycloidDifference, zero_mul, sub_zero] at start
  exact (by positivity : 0 < 2 * r * δ).not_ge start

-- PDF 112:53–113:5. Arriving before the first arch is impossible.
-- With offset equal to the purported time gain, the difference
-- would start strictly positive and end at zero.
theorem noEarlierArrival (gravity : 0 < g) (radius : 0 < r)
    (path : AdmissibleDescent g a b p) (origin : p a = (0,0))
    (ordered : a ≤ b) {θ : ℝ} (inside : θ ∈ Ioo 0 π)
    (finish : descentCycloid r (2 * θ) = p b) :
    θ ≤ descentPhase g r a p b := by
  apply supportTimeBound gravity radius ordered path origin inside
  rw [← finish, differenceOnFirstArch r inside]

-- The lower bound and monotonicity force equality at every
-- intermediate parameter of a track attaining the first-arch time.
theorem differenceVanishes (gravity : 0 < g) (radius : 0 < r)
    (path : AdmissibleDescent g a b p) (origin : p a = (0,0))
    (member : u ∈ Ioc a b) (last : descentPhase g r a p b < π)
    (zero : cycloidDifference r (descentPhase g r a p b) (p b) = 0) :
    cycloidDifference r (descentPhase g r a p u) (p u) = 0 := by
  have mid := Ioc_subset_Icc_self member
  have right := right_mem_Icc.mpr (mid.1.trans mid.2)
  have positive := phasePositive gravity radius path origin member
  have upper := (phaseMonotone path r mid right mid.2).trans_lt last
  have compare := cycloidComparison gravity radius path mid right mid.2 (δ := 0)
    (by rwa [add_zero]) (by rwa [add_zero])
  rw [add_zero, add_zero, zero] at compare
  refine le_antisymm compare ?_
  have sine := sin_pos_of_pos_of_lt_pi positive upper
  have lower := (div_le_iff₀ sine).mpr (phaseLowerBound gravity radius path origin mid upper)
  rw [cycloidDifference, phaseCotangent, ← mul_div_assoc]
  linarith

-- Vary the phase offset on the remaining arc. At equality its
-- total increment has a minimum at offset zero. Differentiating
-- there determines the depth, including at the deepest point.
theorem differenceOffsetDerivative (r θ : ℝ) (P : ℝ × ℝ) (inside : θ ∈ Ioo 0 π) :
    HasDerivAt (fun δ => cycloidDifference r (θ + δ) P)
      (2 * r + P.1 / sin θ ^ 2) 0 := by
  have rate : HasDerivAt (fun δ : ℝ => θ + δ) 1 0 := (hasDerivAt_id' 0).const_add θ
  have cotangent := phaseCotangentRate rate (by
    rw [add_zero]; exact sin_pos_of_pos_of_lt_pi inside.1 inside.2)
  have derivative := (((rate.const_mul (2 * r)).sub (cotangent.const_mul P.1)).sub_const P.2)
  rw [add_zero, mul_one, neg_div, mul_neg, sub_neg_eq_add, ← mul_div_assoc, mul_one] at derivative
  exact derivative

end
end Zorich.MathematicalAnalysis2.Chapter10
