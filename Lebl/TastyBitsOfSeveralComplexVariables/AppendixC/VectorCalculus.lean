import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Stokes

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set
open scoped ContDiff

def line (P Q T : R 3 → ℂ) (x : R 3) :=
  P x • dx (0 : Fin 3) + Q x • dx (1 : Fin 3) + T x • dx (2 : Fin 3)

def flux (P Q T : R 3 → ℂ) (x : R 3) :=
  P x • (dx (1 : Fin 3) * dx 2) + Q x • (dx (2 : Fin 3) * dx 0) +
    T x • (dx (0 : Fin 3) * dx 1)

variable {U : Set (R 3)} {P Q T : R 3 → ℂ} {x : R 3}

theorem p223_l37 (h : DifferentiableAt ℝ P x) :
    D (fun y => P y • (1 : A 3)) x = line (pd 0 P) (pd 1 P) (pd 2 P) x := by
  rw [p223_l05 h]
  simp [line,Fin.sum_univ_succ,add_assoc]
abbrev GradientOneForm := @p223_l37

theorem p223_l38 (o : IsOpen U) (a : ContDiffOn ℝ ∞ P U) (b : ContDiffOn ℝ ∞ Q U)
    (c : ContDiffOn ℝ ∞ T U) (hx : x ∈ U) :
    D (line P Q T) x =
      flux (pd 1 T - pd 2 Q) (pd 2 P - pd 0 T) (pd 0 Q - pd 1 P) x := by
  have h₀ := p220_l16.term a (dx_grade (0 : Fin 3))
  have h₁ := p220_l16.term b (dx_grade (1 : Fin 3))
  have h₂ := p220_l16.term c (dx_grade (2 : Fin 3))
  rw [show line P Q T = ((fun y => P y • dx (0 : Fin 3)) +
      (fun y => Q y • dx (1 : Fin 3))) + (fun y => T y • dx (2 : Fin 3)) from rfl,
    p223_l15 o (.add h₀ h₁) h₂ hx,p223_l15 o h₀ h₁ hx,
    p223_l05 (smooth_at o a hx),p223_l05 (smooth_at o b hx),p223_l05 (smooth_at o c hx)]
  simp only [Fin.sum_univ_three,flux,Pi.sub_apply,sub_smul,(p220_l32 (0 : Fin 3) 0).2,
    (p220_l32 (1 : Fin 3) 1).2,(p220_l32 (2 : Fin 3) 2).2,smul_zero,
    (p220_l32 (1 : Fin 3) 0).1,(p220_l32 (0 : Fin 3) 2).1,(p220_l32 (2 : Fin 3) 1).1,smul_neg]
  abel
abbrev CurlTwoForm := @p223_l38

theorem p223_l16 (o : IsOpen U) (a : ContDiffOn ℝ ∞ P U) (b : ContDiffOn ℝ ∞ Q U)
    (c : ContDiffOn ℝ ∞ T U) (hx : x ∈ U) :
    D (flux P Q T) x = (pd 0 P x + pd 1 Q x + pd 2 T x) • VolumeForm 3 := by
  have h₀ := p220_l16.term a (blade_grade (0 : Fin 3).succAbove)
  have h₁ := p220_l16.term (b.neg) (blade_grade (1 : Fin 3).succAbove)
  have h₂ := p220_l16.term c (blade_grade (2 : Fin 3).succAbove)
  have e₀ : Omitted (0 : Fin 3) = dx (1 : Fin 3) * dx 2 := by
    simp [Omitted,p224_l26,blade,dx,Matrix.vecTail,Fin.succAbove]
  have e₁ : Omitted (1 : Fin 3) = -(dx (2 : Fin 3) * dx 0) := by
    rw [← (p220_l32 (0 : Fin 3) 2).1]
    simp [Omitted,p224_l26,blade,dx,Matrix.vecTail,Fin.succAbove]
  have e₂ : Omitted (2 : Fin 3) = dx (0 : Fin 3) * dx 1 := by
    simp [Omitted,p224_l26,blade,dx,Matrix.vecTail,Fin.succAbove]
  have e : flux P Q T = ((fun y => P y • Omitted (0 : Fin 3)) +
      (fun y => -Q y • Omitted (1 : Fin 3))) + (fun y => T y • Omitted (2 : Fin 3)) := by
    funext y; simp [flux,e₀,e₁,e₂]
  rw [e]
  unfold Omitted p224_l26
  rw [p223_l15 o (.add h₀ h₁) h₂ hx,p223_l15 o h₀ h₁ hx]
  simp only [← show ∀ j : Fin 3, Omitted j = blade j.succAbove from fun _ => rfl]
  rw [
    p224_l28 _ (smooth_at o a hx),p224_l28 _ (smooth_at o b.neg hx),
    p224_l28 _ (smooth_at o c hx)]
  simp [parity,pd,fderiv_neg,add_smul]
abbrev DivergenceThreeForm := @p223_l16

theorem p224_l15 : (∀ k : ℕ, k+1 = 2 ↔ k = 1) ∧ (2 : ℕ)+1 ≠ 2 := by
  exact ⟨fun _ => by omega,by decide⟩
abbrev ClassicalStokesDegrees := p224_l15

theorem p224_l16 (γ : ℝ → R 3) (t : ℝ) :
    (∑ i : Fin 3, ![P,Q,T] i (γ t) * (deriv (fun s => γ s i) t : ℂ)) =
    P (γ t) * (deriv (fun s => γ s 0) t : ℂ) +
    Q (γ t) * (deriv (fun s => γ s 1) t : ℂ) +
    T (γ t) * (deriv (fun s => γ s 2) t : ℂ) := by
  simp [Fin.sum_univ_three,add_assoc]
abbrev CirculationDensity := @p224_l16

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
