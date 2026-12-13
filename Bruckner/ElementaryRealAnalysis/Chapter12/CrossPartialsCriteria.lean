import Bruckner.ElementaryRealAnalysis.Chapter12.CrossPartialsLimits
import Bruckner.ElementaryRealAnalysis.Chapter12.Mixed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! PDF 722:28–30. For a single continuous mixed derivative use
rectangles; when the first partials are differentiable only at the
center, use squares so the first-order errors are small enough. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set
open scoped Topology

namespace CrossProof

variable {f : Rn 2 → ℝ} {z : Rn 2} {i j : Fin 2}

private theorem slice {s a : ℝ} (hd : HasPartialAt f i (z + s • Axis i) a) :
    HasDerivAt (fun t : ℝ => f (z + t • Axis i)) a s := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simpa only [smul_eq_mul, div_eq_inv_mul, add_smul, add_assoc] using p713_l12.mp hd

private theorem slope {u v : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hd : ∀ r ∈ Icc 0 t, HasDerivAt u (v r) r) :
    ∃ r ∈ Ioo 0 t, v r = (u t - u 0) / t := by
  simpa only [sub_zero] using exists_hasDerivAt_eq_slope u v ht
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    (fun r hr => hd r (Ioo_subset_Icc_self hr))

private theorem stepBound (i j : Fin 2) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ‖s • Axis i + t • Axis j‖ ≤ s + t := by
  refine (norm_add_le _ _).trans ?_
  simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, abs_of_nonneg ht,
    Axis, p713_l04, EuclideanSpace.norm_single]

private theorem box (i j : Fin 2) {P : Rn 2 → Prop} (hP : ∀ᶠ w in 𝓝 z, P w) :
    ∃ δ > (0 : ℝ), ∀ s ∈ Icc 0 δ, ∀ t ∈ Icc 0 δ, P (z + s • Axis i + t • Axis j) := by
  obtain ⟨d, hd, h⟩ := Metric.eventually_nhds_iff.mp hP
  refine ⟨d / 3, by linarith, fun s hs t ht => h ?_⟩
  rw [add_assoc, dist_eq_norm, add_sub_cancel_left]
  exact (stepBound i j hs.1 ht.1).trans_lt (by linarith [hs.2, ht.2])

def rect (f : Rn 2 → ℝ) (z : Rn 2) (i j : Fin 2) (h k : ℝ) : ℝ :=
  ((f (z + h • Axis i + k • Axis j) - f (z + h • Axis i)) -
    (f (z + k • Axis j) - f z)) / h / k

private theorem reduceRect {h k : ℝ} (hh : 0 < h)
    (hd : ∀ s ∈ Icc 0 h, (∃ a, HasPartialAt f i (z + s • Axis i + k • Axis j) a) ∧
      ∃ a, HasPartialAt f i (z + s • Axis i) a) :
    ∃ s ∈ Ioo 0 h, rect f z i j h k =
      (Partial f i (z + s • Axis i + k • Axis j) - Partial f i (z + s • Axis i)) / k := by
  let u (s : ℝ) := f (z + s • Axis i + k • Axis j) - f (z + s • Axis i)
  let v (s : ℝ) := Partial f i (z + s • Axis i + k • Axis j) - Partial f i (z + s • Axis i)
  have hd' (s : ℝ) (hs : s ∈ Icc 0 h) : HasDerivAt u (v s) s := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hd s hs
    dsimp only [u, v]
    rw [p713_l18 ha, p713_l18 hb]
    rw [add_right_comm z (s • Axis i)] at ha
    have h₁ := slice (z := z + k • Axis j) ha
    have he' : (fun t : ℝ => f (z + t • Axis i + k • Axis j)) =
        (fun t : ℝ => f (z + k • Axis j + t • Axis i)) := by
      funext t
      rw [add_right_comm]
    rw [← he'] at h₁
    exact h₁.fun_sub (slice hb)
  obtain ⟨s, hs, he⟩ := slope hh hd'
  refine ⟨s, hs, ?_⟩
  change rect f z i j h k = v s / k
  rw [he]
  simp only [rect, u, zero_smul, add_zero]

theorem ofJoint {L b : ℝ}
    (h : Tendsto (fun p : ℝ × ℝ => MixedRectangleIncrement f i j z p.1 p.2 / (p.1 * p.2))
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 L)) (hji : HasSecondPartialAt f j i z b) : L = b := by
  obtain ⟨hu, hb⟩ := p721_l22 hji
  refine tendsto_nhds_unique (iterated
    (q := fun s t => MixedRectangleIncrement f j i z t s / (t * s)) ?_ hu) hb
  refine h.congr fun p => ?_
  rw [p721_l33, mul_comm p.1 p.2]

theorem oneContinuous
    (hi : ∀ᶠ w in 𝓝 z, ∃ a, HasPartialAt f i w a)
    (hij : ∀ᶠ w in 𝓝 z, ∃ a, HasPartialAt (Partial f i) j w a)
    (hc : ContinuousAt (Partial (Partial f i) j) z)
    {b : ℝ} (hji : HasSecondPartialAt f j i z b) :
    Partial (Partial f i) j z = b := by
  have ht : Tendsto (fun p : ℝ × ℝ => z + p.1 • Axis i + p.2 • Axis j)
      (𝓝 (0, 0)) (𝓝 z) := by
    have H : Continuous (fun p : ℝ × ℝ => z + p.1 • Axis i + p.2 • Axis j) := by fun_prop
    simpa using H.tendsto (0, 0)
  exact ofJoint (p721_l38 hi hij (hc.tendsto.comp ht)) hji

private theorem square
    (hi : ∀ᶠ w in 𝓝 z, ∃ a, HasPartialAt f i w a)
    (hd : DifferentiableAt ℝ (Partial f i) z) (j : Fin 2) :
    Tendsto (fun t : ℝ => rect f z i j t t) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (Partial f i) z (Axis j))) := by
  let D := fderiv ℝ (Partial f i) z
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have herr : ∀ᶠ w in 𝓝 z,
      ‖Partial f i w - Partial f i z - D (w - z)‖ ≤ ε / 4 * ‖w - z‖ :=
    (hasFDerivAt_iff_isLittleO.mp hd.hasFDerivAt).bound (by linarith : 0 < ε / 4)
  obtain ⟨δ, hδ, hb⟩ := box i j (hi.and herr)
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have hb' (s : ℝ) (hs : s ∈ Icc 0 t) := hb s ⟨hs.1, hs.2.trans ht.2.le⟩
  obtain ⟨s, hs, he⟩ := reduceRect (f := f) (z := z) (i := i) (j := j) (k := t) ht.1 (by
    intro r hr
    exact ⟨(hb' r hr t (Ioo_subset_Icc_self ht)).1,
      by simpa only [zero_smul, add_zero] using (hb' r hr 0 ⟨le_rfl, hδ.le⟩).1⟩)
  have hs' := Ioo_subset_Icc_self hs
  have H (r : ℝ) (hr : r ∈ Icc 0 t) :
      |Partial f i (z + s • Axis i + r • Axis j) - Partial f i z -
        (s * D (Axis i) + r * D (Axis j))| ≤ ε / 4 * (s + r) := by
    have h := (hb' s hs' r ⟨hr.1, hr.2.trans ht.2.le⟩).2
    rw [add_assoc, add_sub_cancel_left, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      Real.norm_eq_abs] at h
    rw [add_assoc z]
    exact h.trans (mul_le_mul_of_nonneg_left (stepBound i j hs.1.le hr.1) (by linarith))
  have h₀ := H 0 ⟨le_rfl, ht.1.le⟩
  have h₁ := H t ⟨ht.1.le, le_rfl⟩
  simp only [zero_smul, add_zero, zero_mul] at h₀
  rw [he, Real.dist_eq, div_sub' ht.1.ne', abs_div, abs_of_pos ht.1, div_lt_iff₀ ht.1]
  change |Partial f i (z + s • Axis i + t • Axis j) - Partial f i (z + s • Axis i) -
    t * D (Axis j)| < ε * t
  rw [abs_le] at h₀ h₁
  have hst := mul_lt_mul_of_pos_left hs.2 hε
  have het := mul_pos hε ht.1
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem differentiablePartials
    (hi : ∀ᶠ w in 𝓝 z, ∃ a, HasPartialAt f i w a)
    (hj : ∀ᶠ w in 𝓝 z, ∃ a, HasPartialAt f j w a)
    (di : DifferentiableAt ℝ (Partial f i) z)
    (dj : DifferentiableAt ℝ (Partial f j) z) :
    ∃ a, HasSecondPartialAt f i j z a ∧ HasSecondPartialAt f j i z a := by
  have he := tendsto_nhds_unique_of_eventuallyEq (square hi di j) (square hj dj i)
    (Eventually.of_forall fun t => by
      unfold rect
      dsimp only
      rw [add_right_comm z (t • Axis i)]
      ring)
  refine ⟨fderiv ℝ (Partial f i) z (Axis j), ⟨hi, di.hasFDerivAt.hasLineDerivAt (Axis j)⟩,
    ⟨hj, ?_⟩⟩
  rw [he]
  exact dj.hasFDerivAt.hasLineDerivAt (Axis i)

end CrossProof

variable {f : Rn 2 → ℝ} {z : Rn 2}

theorem p722_l28
    (h₁₂ : ∀ᶠ w in 𝓝 z, ∃ a, HasSecondPartialAt f 0 1 w a)
    (h₂₁ : ∀ᶠ w in 𝓝 z, ∃ a, HasSecondPartialAt f 1 0 w a)
    (hc : ContinuousAt (Partial (Partial f 0) 1) z ∨ ContinuousAt (Partial (Partial f 1) 0) z) :
    Partial (Partial f 0) 1 z = Partial (Partial f 1) 0 z := by
  obtain ⟨a, ha⟩ := h₁₂.self_of_nhds
  obtain ⟨b, hb⟩ := h₂₁.self_of_nhds
  rcases hc with hc | hc
  · rw [p714_l54 hb]
    exact CrossProof.oneContinuous ha.1
      (h₁₂.mono fun _ h => h.imp fun _ h' => h'.2) hc hb
  · rw [p714_l54 ha]
    exact (CrossProof.oneContinuous hb.1
      (h₂₁.mono fun _ h => h.imp fun _ h' => h'.2) hc ha).symm

abbrev EitherContinuousMixedPartialSuffices := @p722_l28

theorem p722_l30
    (h₁ : ∀ᶠ w in 𝓝 z, ∃ a, HasPartialAt f 0 w a)
    (h₂ : ∀ᶠ w in 𝓝 z, ∃ a, HasPartialAt f 1 w a)
    (d₁ : DifferentiableAt ℝ (Partial f 0) z) (d₂ : DifferentiableAt ℝ (Partial f 1) z) :
    ∃ a, HasSecondPartialAt f 0 1 z a ∧ HasSecondPartialAt f 1 0 z a :=
  CrossProof.differentiablePartials h₁ h₂ d₁ d₂

abbrev DifferentiableFirstPartialsGiveACommonMixedDerivative := @p722_l30

end Bruckner.ElementaryRealAnalysis.Chapter12
