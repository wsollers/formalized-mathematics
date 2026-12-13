import Bruckner.ElementaryRealAnalysis.Chapter12.LinearApproximation
import Bruckner.ElementaryRealAnalysis.Chapter12.Sufficient
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! §§12.4, 12.6. On an open domain, continuous first partials are
exactly the hypotheses of the continuously differentiable calculus. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set
open scoped Topology ContDiff

variable {n : ℕ} {f : Rn n → ℝ} {D : Set (Rn n)}

theorem p772_l17 (hD : IsOpen D) :
    ((∀ x ∈ D, ∀ i, ∃ a, HasPartialAt f i x a) ∧ (∀ i, ContinuousOn (Partial f i) D)) ↔
      ContDiffOn ℝ 1 f D := by
  have h₁ : ContDiffOn ℝ 1 f D ↔
      DifferentiableOn ℝ f D ∧ ContinuousOn (fderiv ℝ f) D := by
    simpa [contDiffOn_zero] using
      (contDiffOn_succ_iff_fderiv_of_isOpen (𝕜 := ℝ) (f := f) (n := 0) hD)
  rw [h₁]
  constructor
  · rintro ⟨hd, hc⟩
    have hf (x : Rn n) (hx : x ∈ D) : DifferentiableAt ℝ f x := by
      cases n with
      | zero =>
        letI : Subsingleton (Rn 0) := ⟨by intro u v; ext i; exact Fin.elim0 i⟩
        exact differentiable_of_subsingleton x
      | succ m =>
        refine exercise_12_4_16 0 (hd x hx 0) fun i _ => ⟨?_, ?_⟩
        · filter_upwards [hD.mem_nhds hx] with y hy using hd y hy i
        · exact (hc i).continuousAt (hD.mem_nhds hx)
    refine ⟨fun x hx => (hf x hx).differentiableWithinAt, ?_⟩
    have hv : ContinuousOn (fun x i => Partial f i x) D := continuousOn_pi.mpr hc
    have hw : ContinuousOn (partialLinear f) D :=
      (innerSL ℝ (E := Rn n)).continuous.comp_continuousOn
        ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp_continuousOn hv)
    apply hw.congr
    intro x hx
    ext v
    rw [p736_l13 (hf x hx), partialLinear_apply]
  · rintro ⟨hf, hc⟩
    have hd (x : Rn n) (hx : x ∈ D) := (hf x hx).differentiableAt (hD.mem_nhds hx)
    refine ⟨fun x hx i => ⟨_, (hd x hx).hasFDerivAt.hasLineDerivAt (Axis i)⟩, fun i => ?_⟩
    exact (hc.clm_apply (continuousOn_const (c := Axis i))).congr
      (fun x hx => (hd x hx).lineDeriv_eq_fderiv)

abbrev ContinuousFirstPartialsIffContinuouslyDifferentiable := @p772_l17

theorem continuousPartials_iff (hD : IsOpen D) :
    ((∀ x ∈ D, ∀ i, ∃ a, HasPartialAt f i x a) ∧ (∀ i, ContinuousOn (Partial f i) D)) ↔
      ContDiffOn ℝ 1 f D := p772_l17 hD

end Bruckner.ElementaryRealAnalysis.Chapter12
