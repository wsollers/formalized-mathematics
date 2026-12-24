import Tao.Analysis2.Chapter08.SignedProperties
import Tao.Analysis2.Chapter08.Fatou
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! A real-valued form of Lemma 8.2.13 used twice on PDF 194.
Pass the lower bound through finite real representatives. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07 Filter Topology
open scoped ENNReal

variable {n : ℕ} [NeZero n] {Ω : Set (Coordinates n)}
variable {u : ℕ → Coordinates n → ℝ} {v : Coordinates n → ℝ}

theorem realFatou (hu : ∀ k, RealIntegrable Ω (u k)) (hv : RealIntegrable Ω v)
    (hn : ∀ k, ∀ x ∈ Ω, 0 ≤ u k x) (hn' : ∀ x ∈ Ω, 0 ≤ v x)
    (ht : ∀ x ∈ Ω, Tendsto (fun k => u k x) atTop (𝓝 (v x)))
    (hb : atTop.IsBoundedUnder (· ≤ ·) (fun k => realIntegral Ω (u k))) :
    realIntegral Ω v ≤ liminf (fun k => realIntegral Ω (u k)) atTop := by
  have he : EqOn (fun x => liminf (fun k => clamp (u k) x) atTop) (clamp v) Ω := by
    intro x hx
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ht x hx)).liminf_eq
  have h := lemma_8_2_13_corrected (f := fun k => clamp (u k)) fun k => (clampFacts (hu k)).1
  rw [integralCongr he] at h
  refine le_of_not_gt fun hlt => ?_
  obtain ⟨a,ha',ha⟩ := exists_between hlt
  refine ha'.not_ge (le_liminf_of_le hb.isCoboundedUnder_ge ?_)
  rw [realIntegralOfNonnegative hv.domain hn'] at ha
  by_cases hneg : a < 0
  · exact Eventually.of_forall fun k => by
      rw [realIntegralOfNonnegative hv.domain (hn k)]
      exact hneg.le.trans ENNReal.toReal_nonneg
  have he' : ENNReal.ofReal a < nonnegativeIntegral Ω (clamp v) := by
    have hlt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_not_gt hneg)).mpr ha
    rwa [ENNReal.ofReal_toReal (clampFacts hv).2.ne] at hlt
  filter_upwards [eventually_lt_of_lt_liminf (he'.trans_le h)] with k hk
  rw [realIntegralOfNonnegative hv.domain (hn k)]
  exact (ENNReal.ofReal_le_iff_le_toReal (clampFacts (hu k)).2.ne).mp hk.le

end

end Tao.Analysis2.Chapter08
