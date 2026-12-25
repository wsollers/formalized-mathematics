import Tao.Analysis2.Chapter04.ExponentialTerms
import Tao.Analysis2.Chapter04.ProductPowerSeries
import Tao.Analysis2.Chapter04.RecenteringBounds
import Tao.Analysis2.Chapter04.RadiusByConvergence
import Tao.Analysis2.Chapter04.PowerSeriesIntegral

/-! ExponentialTerms proves Theorem 4.5.2(a–c) using ordered series
and Riemann areas. The primitive lemma below is still used in later
arguments about logarithms and complex integrals. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07
  Tao.Analysis1.Chapter10 Tao.Analysis1.Chapter11
open scoped ENNReal

theorem primitiveIntegral {f F : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x ∈ Icc a b, HasDerivAt F (f x) x) :
    RI (Icc a b) f (F b - F a) := by
  rcases hab.eq_or_lt with rfl|h
  · rw [sub_self]
    exact Has.small (positiveId _) (by rw [Icc_self]; exact Set.subsingleton_singleton) _
  obtain ⟨t,ht⟩ := corollary_11_5_2 hc
  have hf : Antiderivative (Icc a b) f F := fun x hx =>
    definition_10_1_1_iff.mpr ⟨hx,closedCluster h hx,(hd x hx).hasDerivWithinAt⟩
  rwa [← theorem_11_9_4 h ht hf]

end

end Tao.Analysis2.Chapter04
