import Bruckner.ElementaryRealAnalysis.Chapter07.DerivativeContinuityNowhere
import Bruckner.ElementaryRealAnalysis.Chapter12.Parameter
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! §12.3, PDF 727:76–86. Neither resulting function of the parameter
need even have an analytic germ at any interior point. This excludes
in particular formulas built from elementary functions on regular
analytic branches, without prescribing a grammar for closed forms. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter08 Filter Set
open scoped Topology

theorem p727_l76 :
    ∃ f g : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry f) (uIcc 0 1 ×ˢ Icc 0 1) ∧
      ContinuousOn (Function.uncurry g) (uIcc 0 1 ×ˢ Icc 0 1) ∧
      (∀ x ∈ uIcc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (f x) (g x y) (Icc 0 1) y) ∧
      (∀ y ∈ Icc (0 : ℝ) 1,
        HasRiemannIntegral (fun x => f x y) 0 1 (PartialIntegral f 0 1 y) ∧
        HasRiemannIntegral (fun x => g x y) 0 1 (PartialIntegral g 0 1 y)) ∧
      ∀ y ∈ Ioo (0 : ℝ) 1,
        ¬ AnalyticAt ℝ (PartialIntegral f 0 1) y ∧ ¬ AnalyticAt ℝ (PartialIntegral g 0 1) y := by
  obtain ⟨k, hc, hn⟩ := Chapter07.note_168
  let K := IndefiniteIntegral k 0
  have hK : ContinuousOn K (Icc 0 1) := (theorem_8_26 (p533_l42 zero_lt_one hc)).1
  have hd (y : ℝ) (hy : y ∈ Icc 0 1) : HasDerivWithinAt K (k y) (Icc 0 1) y :=
    (p724_l12 hc hy).2
  refine ⟨fun _ => K, fun _ => k, hK.comp continuous_snd.continuousOn (fun _ hp => hp.2),
    hc.comp continuous_snd.continuousOn (fun _ hp => hp.2), fun _ _ => hd, ?_, ?_⟩
  · intro y _
    exact ⟨continuous_hasRiemannIntegral zero_lt_one continuousOn_const,
      continuous_hasRiemannIntegral zero_lt_one continuousOn_const⟩
  · intro y hy
    have he : deriv K =ᶠ[𝓝 y] k := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
      exact ((hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv
    have hbad : ¬ AnalyticAt ℝ k y :=
      fun h => hn y (Ioo_subset_Icc_self hy) h.differentiableAt.differentiableWithinAt
    have hbad' : ¬ AnalyticAt ℝ K y := fun h => hbad (h.deriv.congr he)
    have unit (p : ℝ → ℝ) : PartialIntegral (fun _ => p) 0 1 = p := by
      funext t
      simp [PartialIntegral, p724_l16, intervalIntegral.integral_const]
    rw [unit K, unit k]
    exact ⟨hbad', hbad⟩

abbrev NeitherPartialIntegralNeedHaveAnAnalyticGerm := p727_l76

end Bruckner.ElementaryRealAnalysis.Chapter12
