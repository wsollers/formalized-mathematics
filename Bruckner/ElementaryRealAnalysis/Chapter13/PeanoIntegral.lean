import Bruckner.ElementaryRealAnalysis.Chapter13.PeanoEstimates
import Bruckner.ElementaryRealAnalysis.Chapter08.FiniteDiscontinuities
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannLebesgue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Tactic.Positivity

/-! §13.12.6, (36). At the vertices any finite real values work in the
ordinary tagged sums. In particular the residual can be made zero there
before passing to a uniform limit. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter04 Chapter08 Filter MeasureTheory Set Topology
open scoped NNReal

variable {f : ℝ × ℝ → ℝ} {c y r M ε x : ℝ} {k : ℝ → ℝ}

structure Peano.Approx (f : ℝ × ℝ → ℝ) (c y r M ε : ℝ) (k : ℝ → ℝ) : Prop where
  polygon : ∃ n u, IntervalPartition c (c + r) n u ∧
    (∀ j, u (j + 1) - u j = (c + r - c) / n) ∧ k = EulerPolygon f y u n
  cont : Continuous k
  initial : k c = y
  graph : ∀ t ∈ Icc c (c + r), (t, k t) ∈ PeanoWedge c y r M
  slope : ∀ s ∈ Icc c (c + r), ∀ t ∈ Icc c (c + r), |k s - k t| ≤ M * |s - t|
  regular : ∃ S : Set ℝ, S.Finite ∧ ∀ t ∈ Icc c (c + r), t ∉ S →
    HasDerivAt k (deriv k t) t ∧ ContinuousAt (deriv k) t ∧ |deriv k t - f (t, k t)| < ε

theorem p925_l26 (h : Peano.Box f c y r M) (hε : 0 < ε) :
    ∃ k, Peano.Approx f c y r M ε k := by
  obtain ⟨δ, hδ, hu⟩ := p925_l22 h hε
  obtain ⟨n, u, hp, hw, hm⟩ := p925_l24 h.right hδ.1 h.one
  obtain ⟨hc, h0, _⟩ := p924_l17 hp f y
  obtain ⟨hg, hs⟩ := p926_l32_corrected h hp
  exact ⟨EulerPolygon f y u n, ⟨⟨n, u, hp, hw, rfl⟩, hc, h0, hg, hs,
    ⟨u '' Iic n, (finite_Iic n).image u, fun _ ht hn => p927_l05 h hp hm hu ht hn⟩⟩⟩

abbrev EulerApproximationForEachTolerance := @p925_l26

namespace Peano

theorem Approx.lipschitz (ha : Approx f c y r M ε k) (h : Box f c y r M) :
    LipschitzOnWith ⟨M, h.pos.le⟩ k (Icc c (c + r)) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
  rw [Real.dist_eq, Real.dist_eq]
  exact ha.slope s hs t ht

theorem Approx.integral (ha : Approx f c y r M ε k) (h : Box f c y r M)
    (hx : x ∈ Icc c (c + r)) : (∫ t in c..x, deriv k t) = k x - y := by
  have hl : LipschitzOnWith ⟨M, h.pos.le⟩ k (uIcc c x) := by
    rw [uIcc_of_le hx.1]
    exact (ha.lipschitz h).mono (Icc_subset_Icc le_rfl hx.2)
  rw [hl.absolutelyContinuousOnInterval.integral_deriv_eq_sub, ha.initial]

end Peano

theorem p927_l26 (h : Peano.Box f c y r M) (ha : Peano.Approx f c y r M ε k)
    (hx : x ∈ Ioc c (c + r)) {g : ℝ → ℝ} {E : Set ℝ}
    (hE : E.Finite) (hg : ∀ t, t ∉ E → g t = deriv k t) :
    HasRiemannIntegral g c x (k x - y) := by
  obtain ⟨S, hs, hr⟩ := ha.regular
  have hu := hs.union hE
  have hsub : Icc c x ⊆ Icc c (c + r) := Icc_subset_Icc le_rfl hx.2
  have hb : ∃ B : ℝ, ∀ t ∈ Icc c x, |g t| ≤ B := by
    obtain ⟨B, hB⟩ := (hu.image fun t => |g t|).bddAbove
    refine ⟨max B (ε + M), fun t ht => ?_⟩
    by_cases he : t ∈ S ∪ E
    · exact (hB (mem_image_of_mem _ he)).trans (le_max_left _ _)
    have hv := (hr t (hsub ht) (fun a => he (Or.inl a))).2.2
    have hw := h.bound _ (ha.graph _ (hsub ht)).1
    rw [hg t (fun a => he (Or.inr a))]
    refine le_trans ?_ (le_max_right _ _)
    linarith [abs_sub_abs_le_abs_sub (deriv k t) (f (t, k t))]
  have hd : {t ∈ Icc c x | ¬ ContinuousWithinAt g (Icc c x) t}.Finite := by
    apply hu.subset
    intro t ht
    by_contra he
    have hc := (hr t (hsub ht.1) (fun a => he (Or.inl a))).2.1
    have heq : deriv k =ᶠ[𝓝 t] g := by
      filter_upwards [hE.isClosed.isOpen_compl.mem_nhds
        (show t ∈ Eᶜ from fun a => he (Or.inr a))] with z hz
      exact (hg z hz).symm
    exact ht.2 (hc.congr heq).continuousWithinAt
  apply (riemannIntegral_iff (exercise_8_2_15 hx.1 hb hd)).mpr
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ E := by
    rw [ae_iff]
    simpa using hE.countable.measure_zero volume
  rw [← ha.integral h (Ioc_subset_Icc_self hx)]
  exact intervalIntegral.integral_congr_ae (hae.mono fun t ht _ => (hg t ht).symm)

abbrev EulerVertexValuesDoNotAffectTaggedIntegral := @p927_l26

theorem p927_l14 (h : Peano.Box f c y r M) (ha : Peano.Approx f c y r M ε k)
    (hx : x ∈ Icc c (c + r)) :
    OrientedRiemannIntegral (deriv k) c x (k x - y) ∧
    k x = y + (∫ t in c..x, deriv k t) ∧
    k x = y + (∫ t in c..x, f (t, k t) + (deriv k t - f (t, k t))) := by
  have he : k x = y + (∫ t in c..x, deriv k t) := by rw [ha.integral h hx]; ring
  have e (t : ℝ) : f (t, k t) + (deriv k t - f (t, k t)) = deriv k t := by ring
  refine ⟨?_, he, by simpa only [e] using he⟩
  unfold OrientedRiemannIntegral Chapter08.p492_l15
  rcases hx.1.eq_or_lt with rfl | ht
  · simp [ha.initial]
  · rw [if_pos ht]
    exact p927_l26 h ha ⟨ht, hx.2⟩ finite_empty (fun _ _ => rfl)

abbrev EulerIntegralWithResidual := @p927_l14

namespace Peano

def slope (f : ℝ × ℝ → ℝ) (c r ε : ℝ) (k : ℝ → ℝ) (t : ℝ) :=
  if t ∈ Icc c (c + r) ∧ ¬ |deriv k t - f (t, k t)| < ε then f (t, k t) else deriv k t

theorem slope_error (hε : 0 < ε) (f : ℝ × ℝ → ℝ) (k : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ Icc c (c + r)) :
    |slope f c r ε k t - f (t, k t)| < ε := by
  unfold slope
  split
  · simpa only [sub_self, abs_zero] using hε
  · rename_i hn
    exact of_not_not fun h => hn ⟨ht, h⟩

theorem Approx.tagged (ha : Approx f c y r M ε k) (h : Box f c y r M)
    (hx : x ∈ Ioc c (c + r)) :
    HasRiemannIntegral (Peano.slope f c r ε k) c x (k x - y) := by
  obtain ⟨S, hs, hr⟩ := ha.regular
  exact p927_l26 h ha hx hs fun t ht =>
    if_neg fun he => he.2 (hr t he.1 ht).2.2

end Peano

end Bruckner.ElementaryRealAnalysis.Chapter13
