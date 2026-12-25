import Tao.Analysis2.Chapter04.ExponentialTerms
import Tao.Analysis2.Chapter04.ProductPowerSeries
import Tao.Analysis2.Chapter04.RecenteringBounds
import Tao.Analysis2.Chapter04.RadiusByConvergence
import Tao.Analysis2.Chapter04.PowerSeriesIntegral

/-! Theorem 4.5.2(b–c), Exercise 4.5.1
(PDF 92–94). Differentiate the exponential series term by term. -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter06 Tao.Analysis1.Chapter07
  Tao.Analysis1.Chapter10 Tao.Analysis1.Chapter11
open scoped ENNReal

theorem theorem_4_5_2_b (x : ℝ) : HasDerivAt seriesExp (seriesExp x) x := by
  have he : derivativeCoefficients reciprocalFactorial = reciprocalFactorial := by
    funext n
    simp only [derivativeCoefficients,reciprocalFactorial,Nat.factorial_succ,Nat.cast_mul]
    field_simp
  have hd := theorem_4_1_6_d (exponentialInside x)
  rw [he] at hd
  exact hd

abbrev ExponentialDerivative := theorem_4_5_2_b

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

theorem theorem_4_5_2_c :
    Continuous seriesExp ∧ ∀ a b : ℝ, a ≤ b →
      RI (Icc a b) seriesExp (seriesExp b - seriesExp a) := by
  have hc := continuous_iff_continuousAt.mpr (fun x => (theorem_4_5_2_b x).continuousAt)
  exact ⟨hc,fun _ _ h => primitiveIntegral h hc.continuousOn (fun x _ => theorem_4_5_2_b x)⟩

abbrev ExponentialContinuityAndIntegral := theorem_4_5_2_c

end

end Tao.Analysis2.Chapter04
