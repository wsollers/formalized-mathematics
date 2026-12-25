import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.RealIntegral
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter01
open AppendixB Set Complex

namespace Riemann

/-- Recombine two real components, in the order used on p. 12. -/
def pair (u v : ℝ) : ℂ := (u : ℂ) + I * v

@[simp] lemma realPart (u v : ℝ) : (pair u v).re = u := by simp [pair]
@[simp] lemma imaginaryPart (u v : ℝ) : (pair u v).im = v := by simp [pair]

lemma addPair (u v x y : ℝ) : pair (u + x) (v + y) = pair u v + pair x y := by
  apply Complex.ext <;> simp

/-- Two cuts may occur at different places. Split the second step
function at the cuts of the first and add the resulting complex sums.
On a common cell any interior tag gives the same weighted value. -/
lemma stepTriangle {u v : ℝ → ℝ} {a b x y : ℝ}
    (realStep : Step u a b x) (imagStep : Step v a b y) :
    ∃ w, Step (fun t => ‖pair (u t) (v t)‖) a b w ∧ ‖pair x y‖ ≤ w := by
  induction realStep generalizing y with
  | @flat a b c le hu =>
    clear le
    induction imagStep with
    | @flat a b d le hv =>
      refine ⟨‖pair c d‖ * (b-a), .flat le (fun t ht => by rw [hu t ht, hv t ht]), ?_⟩
      have eq : pair (c * (b-a)) (d * (b-a)) = pair c d * ((b-a : ℝ) : ℂ) := by
        simp only [pair, ofReal_mul]
        ring
      rw [eq, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr le)]
    | @join a m b x y l r ih jh =>
      obtain ⟨_, p, hp⟩ := ih fun t ht => hu t ⟨ht.1, ht.2.trans_le r.ordered⟩
      obtain ⟨_, q, hq⟩ := jh fun t ht => hu t ⟨l.ordered.trans_lt ht.1, ht.2⟩
      refine ⟨_, p.join q, ?_⟩
      rw [show c * (b - a) = c * (m - a) + c * (b - m) by ring, addPair]
      exact (norm_add_le _ _).trans (add_le_add hp hq)
  | join l r ih jh =>
    obtain ⟨_, _, p, q⟩ := imagStep.splitAt ⟨l.ordered, r.ordered⟩
    obtain ⟨_, left, le⟩ := ih p
    obtain ⟨_, right, re⟩ := jh q
    have sum := (p.join q).value.2.symm.trans imagStep.value.2
    refine ⟨_, left.join right, ?_⟩
    rw [← sum, addPair]
    exact (norm_add_le _ _).trans (add_le_add le re)

lemma combineError {z : ℂ} {u v x y : ℝ} (hu : u ≤ z.re) (hv : v ≤ z.im)
    (hx : z.re ≤ x) (hy : z.im ≤ y) :
    |‖z‖ - ‖pair u v‖| ≤ (x-u) + (y-v) := by
  refine (abs_norm_sub_norm_le z (pair u v)).trans ((norm_le_abs_re_add_abs_im _).trans ?_)
  rw [sub_re, sub_im, realPart, imaginaryPart, abs_of_nonneg (sub_nonneg.mpr hu),
    abs_of_nonneg (sub_nonneg.mpr hv)]
  exact add_le_add (by linarith) (by linarith)

/-- Componentwise Riemann integrability as in p. 12, using the step
envelopes on p. 270 for each of the two real integrals. -/
def componentwise (f : ℝ → ℂ) (a b : ℝ) :=
  Integrable (fun t => (f t).re) a b ∧ Integrable (fun t => (f t).im) a b

/-- The Cartesian combination of the two real Riemann integrals. -/
def integral (f : ℝ → ℂ) (a b : ℝ) :=
  pair (area (fun t => (f t).re) a b) (area (fun t => (f t).im) a b)

/-- The gap for each of the simultaneous step approximations controls
both the modulus of the integrand and the modulus of the integral. -/
lemma approximate {f : ℝ → ℂ} {a b : ℝ} (h : componentwise f a b) {ε : ℝ} (pos : 0 < ε) :
    ∃ l u x y, Step l a b x ∧ Step u a b y ∧
      (∀ t ∈ Icc a b, l t ≤ ‖f t‖ ∧ ‖f t‖ ≤ u t) ∧ y - x < ε ∧
      ‖integral f a b‖ ≤ x + ε := by
  obtain ⟨l, r, i, j, sl, sr, realBounds, realGap⟩ := h.1 (ε / 4) (by positivity)
  obtain ⟨m, s, k, q, sm, ss, imagBounds, imagGap⟩ := h.2 (ε / 4) (by positivity)
  obtain ⟨w, normStep, triangle⟩ := stepTriangle sl sm
  have width := (sr.minus sl).plus (ss.minus sm)
  refine ⟨_, _, _, _, normStep.minus width, normStep.plus width, ?_, by linarith, ?_⟩
  · intro t ht
    obtain ⟨low, high⟩ := realBounds t ht
    obtain ⟨below, above⟩ := imagBounds t ht
    obtain ⟨left, right⟩ := abs_le.mp (combineError (z := f t) low below high above)
    constructor <;> linarith
  · have bounds : |‖integral f a b‖ - ‖pair i k‖| ≤ (j-i) + (q-k) := by
      apply combineError
      · rw [integral, realPart]
        exact lower h.1 sl fun t ht => (realBounds t ht).1
      · rw [integral, imaginaryPart]
        exact lower h.2 sm fun t ht => (imagBounds t ht).1
      · rw [integral, realPart]
        exact upper h.1 sr fun t ht => (realBounds t ht).2
      · rw [integral, imaginaryPart]
        exact upper h.2 ss fun t ht => (imagBounds t ht).2
    linarith [(abs_le.mp bounds).2]

end Riemann

/-- Lebl's Proposition 1.1.4, with the hint of Exercise 1.1.4.
The narrow step enclosures first give integrability of the modulus.
The triangle inequality for the common Riemann sum then gives the
bound on passing to the lower envelope. -/
theorem proposition_1_1_4 {f : ℝ → ℂ} {a b : ℝ} (h : Riemann.componentwise f a b) :
    Riemann.Integrable (fun t => ‖f t‖) a b ∧
      ‖Riemann.integral f a b‖ ≤ Riemann.area (fun t => ‖f t‖) a b := by
  have normIntegrable : Riemann.Integrable (fun t => ‖f t‖) a b := by
    intro ε pos
    obtain ⟨l, u, x, y, sl, su, both, gap, _⟩ := Riemann.approximate h pos
    exact ⟨l, u, x, y, sl, su, both, gap⟩
  refine ⟨normIntegrable, le_of_forall_pos_le_add fun ε pos => ?_⟩
  obtain ⟨l, _, _, _, sl, _, both, _, estimate⟩ := Riemann.approximate h pos
  have lower := Riemann.lower normIntegrable sl fun t ht => (both t ht).1
  exact estimate.trans (add_le_add_left lower _)

abbrev ComplexIntegralTriangle := @proposition_1_1_4

theorem exercise_1_1_4 {f : ℝ → ℂ} {a b : ℝ} (h : Riemann.componentwise f a b) :
    Riemann.Integrable (fun t => ‖f t‖) a b ∧
      ‖Riemann.integral f a b‖ ≤ Riemann.area (fun t => ‖f t‖) a b :=
  proposition_1_1_4 h

abbrev EstimateIntegratedComponents := @exercise_1_1_4

end Lebl.GuideToCultivatingComplexAnalysis.Chapter01
