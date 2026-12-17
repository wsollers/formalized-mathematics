import Lebl.TastyBitsOfSeveralComplexVariables.Chapter00.Foundations
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.LinearCombination

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter00
open Complex Filter Set
open scoped ComplexConjugate Topology
variable {U : Set ℂ} {f : ℂ → ℂ} {z : ℂ}

def p007_l49 (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 - I * fderiv ℝ f z I) / 2
abbrev Dz := p007_l49

def p007_l61 (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2
abbrev Dbar := p007_l61

private theorem split_differential {A B : ℂ}
    (h : ∀ v, fderiv ℝ f z v = A * v + B * conj v) :
    Dz f z = A ∧ Dbar f z = B := by
  have e : I * (A * I + B * -I) = -A + B := by
    calc
      _ = (A - B) * I ^ 2 := by ring
      _ = _ := by rw [I_sq]; ring
  simp only [Dz, Dbar, p007_l49, p007_l61, h, conj_I, map_one, mul_one, e]
  constructor <;> ring

theorem p007_l74 (z : ℂ) :
    Dz id z = 1 ∧ Dz conj z = 0 ∧ Dbar id z = 0 ∧ Dbar conj z = 1 := by
  have e := split_differential (f := id) (z := z) (A := 1) (B := 0)
    (fun v => by simp [fderiv_id])
  have c : fderiv ℝ (conj : ℂ → ℂ) z = _ := conjCLE.fderiv
  have g := split_differential (f := conj) (z := z) (A := 0) (B := 1)
    (fun v => by simp [c])
  exact ⟨e.1, g.1, e.2, g.2⟩
abbrev WirtingerNormalization := p007_l74

theorem p007_l72 {a b c d : ℂ}
    (h₁ : a + b * I = 1) (h₂ : a - b * I = 0)
    (h₃ : c + d * I = 0) (h₄ : c - d * I = 1) (x y : ℂ) :
    a * x + b * y = (x - I * y) / 2 ∧ c * x + d * y = (x + I * y) / 2 := by
  have ha : a = 1 / 2 := by linear_combination (h₁ + h₂) / 2
  have hc : c = 1 / 2 := by linear_combination (h₃ + h₄) / 2
  have hb : b = -I / 2 := by
    apply mul_right_cancel₀ I_ne_zero
    linear_combination (h₁ - h₂ + I_sq) / 2
  have hd : d = I / 2 := by
    apply mul_right_cancel₀ I_ne_zero
    linear_combination (h₃ - h₄ - I_sq) / 2
  rw [ha, hb, hc, hd]
  constructor <;> ring
abbrev UniqueNormalizedCombinations := @p007_l72

private theorem projections (h : DifferentiableAt ℝ f z) (v : ℂ) :
    fderiv ℝ (fun w => (f w).re) z v = (fderiv ℝ f z v).re ∧
    fderiv ℝ (fun w => (f w).im) z v = (fderiv ℝ f z v).im := by
  change fderiv ℝ (reCLM ∘ f) z v = _ ∧ fderiv ℝ (imCLM ∘ f) z v = _
  rw [fderiv_comp z reCLM.differentiableAt h, fderiv_comp z imCLM.differentiableAt h,
    ContinuousLinearMap.fderiv, ContinuousLinearMap.fderiv]
  exact ⟨rfl, rfl⟩

theorem p007_l42 (hu : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    HolomorphicOn U f ↔ ∀ z ∈ U,
      fderiv ℝ (fun w => (f w).re) z 1 = fderiv ℝ (fun w => (f w).im) z I ∧
      fderiv ℝ (fun w => (f w).re) z I = -fderiv ℝ (fun w => (f w).im) z 1 := by
  have pt (z) (hz : z ∈ U) := hf.differentiableOn_one.differentiableAt (hu.mem_nhds hz)
  constructor
  · intro h z hz
    have e := (differentiableAt_complex_iff_differentiableAt_real.mp
      (DifferentiableOn.differentiableAt h (hu.mem_nhds hz))).2
    rw [(projections (pt z hz) 1).1, (projections (pt z hz) I).2,
      (projections (pt z hz) I).1, (projections (pt z hz) 1).2, e]
    simp
  · intro h z hz
    obtain ⟨a, b⟩ := h z hz
    rw [(projections (pt z hz) 1).1, (projections (pt z hz) I).2] at a
    rw [(projections (pt z hz) I).1, (projections (pt z hz) 1).2] at b
    apply DifferentiableAt.differentiableWithinAt
    refine differentiableAt_complex_iff_differentiableAt_real.mpr ⟨pt z hz, ?_⟩
    exact Complex.ext (by simpa using b) (by simpa using a.symm)
abbrev CauchyRiemannCriterion := @p007_l42

theorem p008_l09 (f : ℂ → ℂ) (z : ℂ) :
    (Dbar f z).re = ((fderiv ℝ f z 1).re - (fderiv ℝ f z I).im) / 2 ∧
    (Dbar f z).im = ((fderiv ℝ f z 1).im + (fderiv ℝ f z I).re) / 2 ∧
    (Dz f z).re = ((fderiv ℝ f z 1).re + (fderiv ℝ f z I).im) / 2 ∧
    (Dz f z).im = ((fderiv ℝ f z 1).im - (fderiv ℝ f z I).re) / 2 := by
  have hb : Dbar f z + Dbar f z = fderiv ℝ f z 1 + I * fderiv ℝ f z I := by
    unfold Dbar p007_l61; ring
  have hd : Dz f z + Dz f z = fderiv ℝ f z 1 - I * fderiv ℝ f z I := by
    unfold Dz p007_l49; ring
  have a := congrArg Complex.re hb
  have b := congrArg Complex.im hb
  have c := congrArg Complex.re hd
  have d := congrArg Complex.im hd
  simp only [add_re, add_im, sub_re, sub_im, I_mul_re, I_mul_im] at a b c d
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
abbrev WirtingerComponents := p008_l09

theorem p008_l40 (f : ℂ → ℂ) (z : ℂ) :
    Dbar f z = 0 ↔ (fderiv ℝ f z 1).re = (fderiv ℝ f z I).im ∧
      (fderiv ℝ f z I).re = -(fderiv ℝ f z 1).im := by
  obtain ⟨a, b, _⟩ := p008_l09 f z
  rw [Complex.ext_iff, a, b, zero_re, zero_im]
  constructor <;> rintro ⟨h, k⟩ <;> constructor <;> linarith
abbrev VanishingComponents := p008_l40

theorem p008_l03 (hu : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    HolomorphicOn U f ↔ ∀ z ∈ U, Dbar f z = 0 := by
  rw [p007_l42 hu hf]
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  have h := hf.differentiableOn_one.differentiableAt (hu.mem_nhds hz)
  rw [(projections h 1).1, (projections h I).2, (projections h I).1,
    (projections h 1).2, p008_l40]
abbrev DbarCriterion := @p008_l03

theorem p008_l50 (h : DifferentiableAt ℂ f z) :
    Dz f z = deriv f z ∧
    Tendsto (fun ξ : ℂ => (f (z + ξ) - f z) / ξ) (𝓝[≠] 0) (𝓝 (Dz f z)) := by
  have e : Dz f z = deriv f z :=
    (split_differential (f := f) (z := z) (A := deriv f z) (B := 0)
      (fun v => by simp [h.hasDerivAt.complexToReal_fderiv.fderiv])).1
  exact ⟨e, by simpa only [e, smul_eq_mul, div_eq_inv_mul] using h.hasDerivAt.tendsto_slope_zero⟩
abbrev WirtingerComplexDerivative := @p008_l50

theorem p008_l74 (h : DifferentiableAt ℂ f z) :
    Dz f z = fderiv ℝ f z 1 ∧ Dz f z = fderiv ℝ f z I / I := by
  simp [(p008_l50 h).1, h.hasDerivAt.complexToReal_fderiv.fderiv, I_ne_zero]
abbrev TwoRealDirections := @p008_l74

theorem p008_l95 (z : ℂ) :
    Dz (fun w => w ^ 2 * conj w ^ 3 + w ^ 10) z = 2 * z * conj z ^ 3 + 10 * z ^ 9 ∧
    Dbar (fun w => w ^ 2 * conj w ^ 3 + w ^ 10) z = z ^ 2 * (3 * conj z ^ 2) := by
  have h := hasFDerivAt_id (𝕜 := ℝ) z
  have c : HasFDerivAt (conj : ℂ → ℂ) _ z := conjCLE.hasFDerivAt
  have e : HasFDerivAt (fun w : ℂ => w ^ 2 * conj w ^ 3 + w ^ 10) _ z :=
    ((h.pow 2).mul (c.pow 3)).add (h.pow 10)
  apply split_differential
  intro v
  rw [e.fderiv]
  simp [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, nsmul_eq_mul]
  <;> ring
abbrev MixedMonomialDerivatives := p008_l95

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter00
