import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.MeanValue
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter05.Oscillating
import Mathlib.Analysis.Calculus.LHopital

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
open Filter Topology Set
open Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
variable {a b x y m : ℝ} {f g F G : ℝ → ℝ}

theorem helper_side_derivative {l : Filter ℝ} (hl : l = 𝓝[<] x ∨ l = 𝓝[>] x)
    (hc : Tendsto f l (𝓝 (f x))) (hd : ∀ᶠ t in l, HasDerivAt f (F t) t)
    (ht : Tendsto F l (𝓝 m)) : Tendsto (slope f x) l (𝓝 m) := by
  have hi : Tendsto id l (𝓝 x) := by rcases hl with rfl|rfl <;> exact nhdsWithin_le_nhds
  have h₁ : ∀ᶠ t in l, HasDerivAt (fun u => f u - f x) (F t) t :=
    hd.mono fun _ h => h.sub_const _
  have h₂ : ∀ᶠ t in l, HasDerivAt (fun u => u-x) ((fun _ : ℝ => (1 : ℝ)) t) t :=
    Eventually.of_forall fun t => (hasDerivAt_id' t).sub_const _
  have h₃ : ∀ᶠ _ in l, (1 : ℝ) ≠ 0 := Eventually.of_forall fun _ => one_ne_zero
  have h₄ : Tendsto (fun u => f u-f x) l (𝓝 0) := by simpa using hc.sub_const (f x)
  have h₅ : Tendsto (fun u => u-x) l (𝓝 0) := by simpa using hi.sub_const x
  have h₆ : Tendsto (fun t => F t / 1) l (𝓝 m) := by simpa
  simp only [funext (fun t => definition_5_1_slope (f := f) (x := x) t)]
  rcases hl with rfl|rfl
  · exact HasDerivAt.lhopital_zero_nhdsLT h₁ h₂ h₃ h₄ h₅ h₆
  exact HasDerivAt.lhopital_zero_nhdsGT h₁ h₂ h₃ h₄ h₅ h₆
noncomputable abbrev DerivativeFromOneSidedDerivativeLimit := @helper_side_derivative

theorem derivative_jumps (h : ∀ t ∈ Ioo a b, HasDerivAt f (F t) t)
    (hx : x ∈ Ioo a b) : ¬definition_4_26 F x := by
  rintro ⟨hn,⟨l,hl⟩,⟨r,hr⟩⟩
  have H := hasDerivAt_iff_tendsto_slope.mp (h x hx)
  rw [← nhdsLT_sup_nhdsGT,tendsto_sup] at H
  have he : ∀ᶠ t in 𝓝 x, HasDerivAt f (F t) t :=
    (isOpen_Ioo.eventually_mem hx).mono h
  have hc := (h x hx).continuousAt.tendsto
  have el := tendsto_nhds_unique (helper_side_derivative (Or.inl rfl)
    (hc.mono_left nhdsWithin_le_nhds) (he.filter_mono nhdsWithin_le_nhds) hl) H.1
  have er := tendsto_nhds_unique (helper_side_derivative (Or.inr rfl)
    (hc.mono_left nhdsWithin_le_nhds) (he.filter_mono nhdsWithin_le_nhds) hr) H.2
  rw [el] at hl
  rw [er] at hr
  exact hn (continuousAt_iff_continuous_left'_right'.mpr ⟨hl,hr⟩)
noncomputable abbrev DerivativesHaveNoSimpleJumps := @derivative_jumps

theorem theorem_5_12_second : definition_4_26_second (deriv (example_5_6 2)) 0 := by
  have H := example_5_6_discontinuous
  exact ⟨H.2,derivative_jumps (a := -1) (b := 1) (fun t _ => (H.1 t).hasDerivAt)
    ⟨by norm_num,one_pos⟩⟩
noncomputable abbrev DerivativeWithSecondKindDiscontinuity := @theorem_5_12_second

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter05
