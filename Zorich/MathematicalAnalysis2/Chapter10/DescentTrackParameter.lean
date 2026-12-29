import Zorich.MathematicalAnalysis2.Chapter10.InitialDescentTrack
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set MeasureTheory

variable {a b c d g u v : ℝ} {p : descentTrack}

-- PDF 112:50–52. A competitor may come with its own parameter
-- interval. Put it on the interval of the arc by an increasing
-- affine change of parameter. The time integral is unchanged.
theorem affineDescentDensity (scale : 0 < c) (g d : ℝ) (p : descentTrack) (t : ℝ) :
    descentTimeElement g (fun s => p (c * s + d)) t =
      c * descentTimeElement g p (c * t + d) := by
  have change : deriv (fun s => p (c * s + d)) t = c • deriv p (c * t + d) := by
    rw [deriv_comp_mul_left c (fun r => p (r + d)) t, deriv_comp_add_const]
  rw [descentTimeElement, descentTimeElement, change]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_pow, ← mul_add,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq scale.le, mul_div_assoc]

theorem affineDescentParameter (scale : 0 < c) (left : c * a + d = u) (right : c * b + d = v)
    (path : AdmissibleDescent g u v p) :
    let q : descentTrack := fun t => p (c * t + d)
    AdmissibleDescent g a b q ∧ q a = p u ∧ q b = p v ∧
      descentTrackTime g a b q = descentTrackTime g u v p := by
  intro q
  let r := fun t => c * t + d
  have smooth : ContDiff ℝ 1 r := (contDiff_const.mul contDiff_id).add contDiff_const
  have increasing : StrictMono r := fun _ _ lt =>
    add_lt_add_left (mul_lt_mul_of_pos_left lt scale) _
  have image : MapsTo r (Icc a b) (Icc u v) := fun t inside =>
    ⟨left ▸ increasing.monotone inside.1, right ▸ increasing.monotone inside.2⟩
  have element : descentTimeElement g q = fun t => c * descentTimeElement g p (c * t + d) :=
    funext (affineDescentDensity scale g d p)
  refine ⟨⟨path.continuous.comp smooth.continuous.continuousOn image,
      fun t ht => path.depth _ (image ht), ?_, ?_⟩,
    congrArg p left, congrArg p right, ?_⟩
  · obtain ⟨E, finite, regular⟩ := path.smooth
    refine ⟨r ⁻¹' E, finite.preimage increasing.injective.injOn, ?_⟩
    intro t member good
    have inside : r t ∈ Ioo u v := ⟨left ▸ increasing member.1, right ▸ increasing member.2⟩
    obtain ⟨depth, motion⟩ := regular (r t) inside good
    exact ⟨depth, motion.comp t smooth.contDiffAt⟩
  · have integral := (path.finiteTime.comp_add_right d).comp_mul_left (c := c)
    have first : (u - d) / c = a := by rw [← left, add_sub_cancel_right]; field_simp
    have last : (v - d) / c = b := by rw [← right, add_sub_cancel_right]; field_simp
    rw [first, last] at integral
    rw [element]
    exact integral.const_mul c
  rw [descentTrackTime, element, intervalIntegral.integral_const_mul, ← smul_eq_mul,
    intervalIntegral.smul_integral_comp_mul_add, left, right]
  rfl

-- The initial arc minimizes against every competitor from
-- p(a) to p(z), regardless of the competitor's parameter length.
theorem initialTrackComparison (path : AdmissibleDescent g a b p)
    (minimum : IsMinOn (descentTrackTime g a b) (descendingTracks g a b (p a) (p b)) p)
    {z : ℝ} (member : z ∈ Icc a b) {q : descentTrack} (ordered : u < v)
    (candidate : q ∈ descendingTracks g u v (p a) (p z)) :
    descentTrackTime g a z p ≤ descentTrackTime g u v q := by
  obtain ⟨admissible, start, finish⟩ := candidate
  rcases member.1.eq_or_lt with zero | longer
  · rw [← zero, descentTrackTime, intervalIntegral.integral_same]
    exact intervalIntegral.integral_nonneg ordered.le (fun _ _ =>
      div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  let c := (v - u) / (z - a)
  let d := u - c * a
  have positive : 0 < c := div_pos (sub_pos.mpr ordered) (sub_pos.mpr longer)
  have left : c * a + d = u := by unfold d; ring
  have right : c * z + d = v := by
    have slope : c * (z - a) = v - u := div_mul_cancel₀ _ (sub_pos.mpr longer).ne'
    unfold d
    linarith
  obtain ⟨joined, first, last, same⟩ := affineDescentParameter positive left right admissible
  rw [← same]
  exact (initialTrackMinimum path minimum member).2
    (show (fun t => q (c * t + d)) ∈ descendingTracks g a z (p a) (p z) from
      ⟨joined, first.trans start, last.trans finish⟩)

end
end Zorich.MathematicalAnalysis2.Chapter10
