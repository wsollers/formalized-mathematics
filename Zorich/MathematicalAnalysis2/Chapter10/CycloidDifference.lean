import Zorich.MathematicalAnalysis2.Chapter10.DescentPhase

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Real

-- PDF 112:53–113:5. The direction (cos θ,sin θ) in (10.88)
-- makes sense on the whole first arch. A track need not point
-- in this direction, so we bound its projection on this line.
theorem descentProjection {r x d θ v w : ℝ}
    (radius : 0 < r) (depth : 0 < x) (forward : 0 ≤ d)
    (speed : v ^ 2 + w ^ 2 = 8 * r * x * d ^ 2) (positive : 0 < sin θ) :
    0 ≤ 2 * r * d - (v * (cos θ / sin θ) + x * (-d / sin θ ^ 2)) - w := by
  have projection : (v * cos θ + w * sin θ) ^ 2 ≤ v ^ 2 + w ^ 2 := by
    have squares : (v * cos θ + w * sin θ) ^ 2 + (v * sin θ - w * cos θ) ^ 2 =
        v ^ 2 + w ^ 2 := by
      linear_combination (v ^ 2 + w ^ 2) * sin_sq_add_cos_sq θ
    exact squares ▸ le_add_of_nonneg_right (sq_nonneg _)
  have bound : v ^ 2 + w ^ 2 ≤ ((2 * r * sin θ + x / sin θ) * d) ^ 2 := by
    rw [speed]
    have identity : ((2 * r * sin θ + x / sin θ) * d) ^ 2 - 8 * r * x * d ^ 2 =
        ((2 * r * sin θ - x / sin θ) * d) ^ 2 := by
      field_simp
      ring
    exact sub_nonneg.mp (identity.symm ▸ sq_nonneg _)
  have estimate := le_of_sq_le_sq (projection.trans bound) (by positivity)
  field_simp at estimate ⊢
  linarith

def phaseCotangent (θ : ℝ) := cos θ / sin θ

theorem phaseCotangentRate {s : ℝ → ℝ} {t d : ℝ}
    (rate : HasDerivAt s d t) (positive : 0 < sin (s t)) :
    HasDerivAt (phaseCotangent ∘ s) (-d / sin (s t) ^ 2) t := by
  have derivative := rate.cos.div rate.sin positive.ne'
  have identity : -sin (s t) * d * sin (s t) - cos (s t) * (cos (s t) * d) = -d := by
    linear_combination -d * sin_sq_add_cos_sq (s t)
  rw [identity] at derivative
  exact derivative

-- This expression vanishes on the cycloid of scale r when
-- θ is half its parameter. On every competing arc it can only
-- increase as θ advances with elapsed time.
def cycloidDifference (r θ : ℝ) (P : ℝ × ℝ) :=
  2 * r * θ - P.1 * phaseCotangent θ - P.2

theorem cycloidDifferenceRate {r t d : ℝ} {p : descentTrack} {s : ℝ → ℝ}
    (radius : 0 < r) (depth : 0 < (p t).1) (smooth : ContDiffAt ℝ 1 p t)
    (rate : HasDerivAt s d t) (forward : 0 ≤ d)
    (speed : (deriv p t).1 ^ 2 + (deriv p t).2 ^ 2 = 8 * r * (p t).1 * d ^ 2)
    (inside : s t ∈ Ioo 0 π) :
    ∃ e : ℝ, HasDerivAt (fun u => cycloidDifference r (s u) (p u)) e t ∧ 0 ≤ e := by
  have positive := sin_pos_of_pos_of_lt_pi inside.1 inside.2
  have velocity := (smooth.differentiableAt one_ne_zero).hasDerivAt
  have y : HasDerivAt (fun u => (p u).2) (deriv p t).2 t := velocity.snd
  have x : HasDerivAt (fun u => (p u).1) (deriv p t).1 t := velocity.fst
  exact ⟨_, ((rate.const_mul (2 * r)).sub
    (x.mul (phaseCotangentRate rate positive))).sub y,
    descentProjection radius depth forward speed positive⟩

end
end Zorich.MathematicalAnalysis2.Chapter10
