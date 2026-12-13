import Bruckner.ElementaryRealAnalysis.Chapter10.PowerExamples
import Bruckner.ElementaryRealAnalysis.Chapter10.PowerGerms
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! §10.5. A Taylor series is determined at one center, but analyticity
requires its ordered sum to equal the function on a neighborhood. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Set Filter FormalMultilinearSeries
open scoped Topology ContDiff

abbrev p637_l36 (f : ℝ → ℝ) (c : ℝ) (k : ℕ) : ℝ :=
  iteratedDeriv k f c / (k.factorial : ℝ)

abbrev TaylorCoefficients := p637_l36

theorem p637_l29 {a : ℕ → ℝ} {f : ℝ → ℝ} {c : ℝ} {I : Set ℝ}
    (hI : I ∈ 𝓝 c) (hf : RepresentsOn a c f I) :
    a = TaylorCoefficients f c ∧ RepresentsOn (TaylorCoefficients f c) c f I := by
  have he : a = TaylorCoefficients f c := (p634_l24 hI hf).1
  exact ⟨he, he ▸ hf⟩

abbrev AnyLocalExpansionUsesTheTaylorCoefficients := @p637_l29

abbrev definition_10_27 (f : ℝ → ℝ) (c : ℝ) : Prop := AnalyticAt ℝ f c

abbrev RealAnalyticAt := definition_10_27

theorem definition_10_27_iff (f : ℝ → ℝ) (c : ℝ) :
    RealAnalyticAt f c ↔
      ∃ I ∈ 𝓝 c, RepresentsOn (TaylorCoefficients f c) c f I := by
  constructor
  · rintro ⟨p, hp⟩
    have h : HasFPowerSeriesAt f (ofScalars ℝ p.coeff) c := by
      rw [hasFPowerSeriesAt_iff']
      simpa only [coeff_ofScalars] using hasFPowerSeriesAt_iff'.mp hp
    obtain ⟨r, hr, hrep⟩ := substitutionInterval h
    have hb := Metric.ball_mem_nhds c hr
    exact ⟨_, hb, (p637_l29 hb hrep).2⟩
  · rintro ⟨I, hI, h⟩
    exact (substitutionInput hI h).analyticAt

abbrev AnalyticExactlyWhenTheTaylorSeriesRepresentsLocally := definition_10_27_iff

theorem p638_l04 {a : ℕ → ℝ} {f : ℝ → ℝ} {c : ℝ} {I : Set ℝ}
    (hI : I ∈ 𝓝 c) (hf : RepresentsOn a c f I) :
    (∀ᶠ x in 𝓝 c, ContDiffAt ℝ ∞ f x) ∧
      ∀ b : ℕ → ℝ, RepresentsOn b c f I → b = TaylorCoefficients f c := by
  have ha := (substitutionInput hI hf).analyticAt
  exact ⟨ha.eventually_analyticAt.mono fun _ h => h.contDiffAt,
    fun _ h => (p637_l29 hI h).1⟩

abbrev LocalRepresentationForcesSmoothnessAndUniqueCoefficients := @p638_l04

end Bruckner.ElementaryRealAnalysis.Chapter10
