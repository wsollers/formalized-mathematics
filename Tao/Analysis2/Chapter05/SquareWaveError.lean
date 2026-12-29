import Tao.Analysis2.Chapter05.MeanSquareMetric
import Tao.Analysis2.Chapter05.NormComparison

/-! Exercise 5.2.5 (PDF 113). Use the Riemann integral also for
the discontinuous target. Dropping the right endpoint of each
half-period makes the two integrands continuous on the pieces.
The final singleton contributes zero. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open Set Chapter03

variable {f g h : ℝ → ℂ}

def squaredError (f g : ℝ → ℂ) (x : ℝ) := ‖f x - g x‖^2

def leftError (f : ℝ → ℂ) := ∫ t in (0:ℝ)..(1/2), ‖f t - 1‖^2

def rightError (f : ℝ → ℂ) := ∫ t in (1/2:ℝ)..1, ‖f t‖^2

def waveError (f : ℝ → ℂ) := leftError f + rightError f

theorem leftErrorIntegral (hf : Continuous f) :
    RiemannArea (fun t => ‖f t - 1‖^2) 0 (1/2) (leftError f) :=
  continuousComponentArea (by norm_num)
    (show Continuous (fun t => ‖f t - 1‖^2) by fun_prop)

theorem rightErrorIntegral (hf : Continuous f) :
    RiemannArea (fun t => ‖f t‖^2) (1/2) 1 (rightError f) :=
  continuousComponentArea (by norm_num) (hf.norm.pow 2)

/-- Join the two half-periods. Keep the actual value at 1 in both
step bounds. This singleton has zero area in every subdivision. -/
theorem halfPeriodArea {u v w : ℝ → ℝ} {A B : ℝ}
    (first : RiemannArea u 0 (1/2) A) (last : RiemannArea v (1/2) 1 B)
    (left : EqOn w u (Ico 0 (1/2))) (right : EqOn w v (Ico (1/2) 1)) :
    RiemannArea w 0 1 (A+B) := by
  have bounded : ∃ M, ∀ t ∈ Icc (0 : ℝ) 1, |w t| ≤ M := by
    obtain ⟨L, firstBound⟩ := first.bounded
    obtain ⟨R, lastBound⟩ := last.bounded
    refine ⟨max (max L R) |w 1|, fun t ht => ?_⟩
    rcases ht.2.eq_or_lt with rfl | inside
    · exact le_max_right ..
    refine le_max_of_le_left ?_
    rcases lt_or_ge t (1/2) with before | after
    · rw [left ⟨ht.1, before⟩]
      exact le_max_of_le_left (firstBound t ⟨ht.1, before.le⟩)
    · rw [right ⟨after, inside⟩]
      exact le_max_of_le_right (lastBound t ⟨after, ht.2⟩)
  obtain ⟨lower, upper, order⟩ := darbouxBounds zero_le_one bounded
  let joined (p q : ℝ → ℝ) (t : ℝ) := if t < 1/2 then p t else if t < 1 then q t else w t
  have step {p q : ℝ → ℝ} {s t : ℝ}
      (start : StepArea p 0 (1/2) s) (finish : StepArea q (1/2) 1 t) :
      StepArea (joined p q) 0 1 (s+t) := by
    refine (start.congrOpen ?_).join (finish.congrOpen ?_)
    · exact fun x hx => (if_pos hx.2).symm
    · intro x hx
      simp only [joined, if_neg hx.1.not_gt, if_pos hx.2]
  have comparison (relation : ℝ → ℝ → Prop) (refl : ∀ t, relation t t)
      {p q : ℝ → ℝ} (start : ∀ x ∈ Icc 0 (1/2), relation (p x) (u x))
      (finish : ∀ x ∈ Icc (1/2) 1, relation (q x) (v x)) :
      ∀ x ∈ Icc 0 1, relation (joined p q x) (w x) := by
    intro x hx
    unfold joined
    split
    next before =>
      rw [left ⟨hx.1, before⟩]
      exact start x ⟨hx.1, before.le⟩
    next after =>
      split
      next inside =>
        rw [right ⟨le_of_not_gt after, inside⟩]
        exact finish x ⟨le_of_not_gt after, inside.le⟩
      next => exact refl _
  have below : A + B ≤ lowerDarboux w 0 1 := by
    apply le_sub_iff_add_le.mp
    apply first.lower.2
    rintro s ⟨p, start, small⟩
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    apply last.lower.2
    rintro t ⟨q, finish, smaller⟩
    rw [le_sub_iff_add_le, add_comm]
    exact lower.1 ⟨_, step start finish, comparison (· ≤ ·) le_refl small smaller⟩
  have above : upperDarboux w 0 1 ≤ A + B := by
    apply sub_le_iff_le_add.mp
    apply first.upper.2
    rintro s ⟨p, start, large⟩
    rw [sub_le_iff_le_add, add_comm s, ← sub_le_iff_le_add]
    apply last.upper.2
    rintro t ⟨q, finish, larger⟩
    rw [sub_le_iff_le_add, add_comm t]
    exact upper.1 ⟨_, step start finish, comparison (· ≥ ·) le_refl large larger⟩
  rw [le_antisymm (order.trans above) below] at lower
  rw [le_antisymm above (below.trans order)] at upper
  exact ⟨zero_le_one, bounded, lower, upper⟩

theorem waveErrorIntegral (hf : Continuous f) :
    RiemannArea (squaredError f squareWave) 0 1 (waveError f) := by
  obtain ⟨high, low⟩ := example_5_1_4_square.2 0
  rw [Int.cast_zero, zero_add] at high
  rw [Int.cast_zero, zero_add, zero_add] at low
  apply halfPeriodArea (leftErrorIntegral hf) (rightErrorIntegral hf)
  · intro t ht
    simp only [squaredError, high t ht]
  · intro t ht
    simp only [squaredError, low t ht, sub_zero]

theorem waveErrorPositive (hf : Continuous f) : 0 < waveError f := by
  have hl := (RiemannArea.zero (by norm_num : (0:ℝ) ≤ 1/2)).mono (leftErrorIntegral hf) (fun _ _ => sq_nonneg _)
  have hr := (RiemannArea.zero (by norm_num : (1:ℝ)/2 ≤ 1)).mono (rightErrorIntegral hf) (fun _ _ => sq_nonneg _)
  by_cases h : f (1/2) = 0
  · have hp : 0 < leftError f := by
      apply intervalIntegral.integral_pos (by norm_num)
        (show ContinuousOn (fun x => ‖f x - 1‖^2) _ by fun_prop)
        (fun _ _ => sq_nonneg _)
      exact ⟨1/2,⟨by norm_num,le_rfl⟩,by rw [h]; simp⟩
    exact add_pos_of_pos_of_nonneg hp hr
  · have hp : 0 < rightError f :=
      intervalIntegral.integral_pos (by norm_num) (hf.norm.pow 2).continuousOn
        (fun _ _ => sq_nonneg _) ⟨1/2,⟨le_rfl,by norm_num⟩,pow_pos (norm_pos_iff.mpr h) 2⟩
    exact add_pos_of_nonneg_of_pos hl hp

theorem squaredTriangle (x y z : ℂ) :
    ‖x-z‖^2 ≤ 2 * ‖x-y‖^2 + 2 * ‖y-z‖^2 := by
  have ht := dist_triangle x y z
  simp only [dist_eq_norm] at ht
  have h := pow_le_pow_left₀ (norm_nonneg _) ht 2
  nlinarith [sq_nonneg (‖x-y‖ - ‖y-z‖)]

theorem meanDistanceIntegral (f g : PeriodicMap) :
    RiemannArea (squaredError (values f) (values g)) 0 1 (MeanSquareDistance f g ^ 2) :=
  meanSquareDistanceArea f g

theorem compareWaveErrors (f g : PeriodicMap) :
    MeanSquareDistance f g ^ 2 ≤ 2 * waveError (values f) + 2 * waveError (values g) ∧
    waveError (values g) ≤ 2 * MeanSquareDistance f g ^ 2 + 2 * waveError (values f) := by
  have hf := waveErrorIntegral (show Continuous (values f) from f.property.2)
  have hg := waveErrorIntegral (show Continuous (values g) from g.property.2)
  have hd := meanDistanceIntegral f g
  constructor
  · apply hd.mono ((hf.scale 2).add (hg.scale 2))
    intro t _
    have h := squaredTriangle (values f t) (squareWave t) (values g t)
    rwa [norm_sub_rev (squareWave t)] at h
  · apply hg.mono ((hd.scale 2).add (hf.scale 2))
    intro t _
    have h := squaredTriangle (values g t) (values f t) (squareWave t)
    rwa [norm_sub_rev (values g t) (values f t)] at h

end

end Tao.Analysis2.Chapter05
