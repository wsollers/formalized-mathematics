import Bruckner.ElementaryRealAnalysis.Chapter05.LimitSequences
import Bruckner.ElementaryRealAnalysis.Chapter07.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp

/-! §7.6.3. A parameterized curve need not be regular. The cross-product
identity (12) is unconditional; the tangent-slope reading needs care. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter
open scoped Topology

variable {a b : ℝ} {f g h : ℝ → ℝ}

theorem p456_l04 (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) :
    let γ := fun t => (g t, f t)
    ContinuousOn γ (Icc a b) ∧ (g a, f a) ∈ γ '' Icc a b ∧ (g b, f b) ∈ γ '' Icc a b := by
  exact ⟨hg.prodMk hf, ⟨a, left_mem_Icc.mpr hab.le, rfl⟩, ⟨b, right_mem_Icc.mpr hab.le, rfl⟩⟩

abbrev ContinuousParametricCurveJoinsItsEndpointValues := @p456_l04

theorem p456_l10 (f : ℝ → ℝ) (hne : g a ≠ g b) (m : ℝ) :
    f b - f a = m * (g b - g a) ↔ m = (f b - f a) / (g b - g a) := by
  rw [eq_div_iff (sub_ne_zero.mpr hne.symm), eq_comm]

abbrev SlopeOfNonverticalParametricChord := @p456_l10

theorem p456_l13_regular (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) (hg : ContinuousOn g (Icc a b))
    (hg' : DifferentiableOn ℝ g (Ioo a b)) (hne : g a ≠ g b)
    (hreg : ∀ t ∈ Ioo a b, (deriv g t, deriv f t) ≠ (0, 0)) :
    ∃ c ∈ Ioo a b, HasDerivAt (fun t => (g t, f t)) (deriv g c, deriv f c) c ∧
      deriv g c ≠ 0 ∧ deriv f c / deriv g c = (f b - f a) / (g b - g a) ∧
      (∀ᶠ t in 𝓝[≠] c, g t ≠ g c) ∧
      Tendsto (fun t => (f t - f c) / (g t - g c)) (𝓝[≠] c) (𝓝 ((f b - f a) / (g b - g a))) := by
  obtain ⟨c, hc, he⟩ := theorem_7_21 hab hf hd hg hg'
  have hx := sub_ne_zero.mpr hne.symm
  have hp : deriv g c ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at he
    exact hreg c hc (Prod.ext hz ((mul_eq_zero.mp he.symm).resolve_left hx))
  have hfc := (hd.differentiableAt (isOpen_Ioo.mem_nhds hc)).hasDerivAt
  have hgc := (hg'.differentiableAt (isOpen_Ioo.mem_nhds hc)).hasDerivAt
  have hm : deriv f c / deriv g c = (f b - f a) / (g b - g a) := by
    rw [div_eq_div_iff hp hx, mul_comm (deriv f c)]
    exact he.symm
  refine ⟨c, hc, hgc.prodMk hfc, hp, hm, hgc.eventually_ne hp, ?_⟩
  rw [← hm]
  refine (((p419_l15 f c _).mp hfc).div ((p419_l15 g c _).mp hgc) hp).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact div_div_div_cancel_right₀ (sub_ne_zero.mpr (show t ≠ c from ht)) (f t - f c) (g t - g c)

abbrev RegularCurveHasTangentParallelToNonverticalChord := @p456_l13_regular

-- The cusp (t³,t²) has a horizontal endpoint chord. Its only candidate
-- in (12) has zero velocity, and the actual secant slopes there are 1/t.
theorem p456_l13_counterexample :
    let f := fun t : ℝ => t ^ 2
    let g := fun t : ℝ => t ^ 3
    ContinuousOn f (Icc (-1) 1) ∧ DifferentiableOn ℝ f (Ioo (-1) 1) ∧
      ContinuousOn g (Icc (-1) 1) ∧ DifferentiableOn ℝ g (Ioo (-1) 1) ∧
      g (-1) ≠ g 1 ∧ (f 1 - f (-1)) / (g 1 - g (-1)) = 0 ∧
      ∀ c ∈ Ioo (-1 : ℝ) 1,
        ¬ Tendsto (fun t => (f t - f c) / (g t - g c)) (𝓝[≠] c) (𝓝 0) := by
  let f := fun t : ℝ => t ^ 2
  let g := fun t : ℝ => t ^ 3
  have hf : Differentiable ℝ f := fun x => (example_7_2 x).2.differentiableAt
  have hg : Differentiable ℝ g := fun x => ((hasDerivAt_id' x).fun_pow 3).differentiableAt
  have hi : Function.Injective g := (show Odd 3 from ⟨1, by norm_num⟩).pow_injective
  refine ⟨hf.continuous.continuousOn, hf.differentiableOn, hg.continuous.continuousOn,
    hg.differentiableOn, by norm_num [g], by norm_num [f, g], ?_⟩
  intro c _ ht
  have hs : Tendsto (fun t => (f t - f c) / (t - c)) (𝓝[≠] c) (𝓝 (0 * deriv g c)) := by
    refine (ht.mul ((p419_l15 g c _).mp (hg c).hasDerivAt)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t htc
    have hn : g t - g c ≠ 0 := sub_ne_zero.mpr (hi.ne (show t ≠ c from htc))
    change (f t - f c) / (g t - g c) * ((g t - g c) / (t - c)) = _
    rw [← mul_div_assoc, div_mul_cancel₀ _ hn]
  have he := tendsto_nhds_unique ((p419_l15 f c _).mp (example_7_2 c).2) hs
  have hc : c = 0 := by rw [zero_mul] at he; linarith
  subst c
  refine Chapter05.exercise_5_1_17 ⟨0, ht.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hn : t ≠ 0 := ht'
  change (t ^ 2 - (0 : ℝ) ^ 2) / (t ^ 3 - (0 : ℝ) ^ 3) = 1 / t
  norm_num
  field_simp <;> ring

abbrev StationaryCuspHasNoTangentParallelToItsEndpointChord := p456_l13_counterexample

theorem exercise_7_6_19 {L : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (hg : ContinuousOn g (Icc a b)) (hg' : DifferentiableOn ℝ g (Ioo a b))
    (hfa : f a = 0) (hga : g a = 0) (hne : ∀ t ∈ Ioo a b, deriv g t ≠ 0)
    (hl : Tendsto (fun t => deriv f t / deriv g t) (𝓝[>] a) (𝓝 L)) :
    (∀ t ∈ Ioo a b, g t ≠ 0) ∧ Tendsto (fun t => f t / g t) (𝓝[>] a) (𝓝 L) := by
  have hn (t : ℝ) (ht : t ∈ Ioo a b) : g t ≠ 0 := by
    intro hz
    obtain ⟨c, hc, he⟩ := theorem_7_19 ht.1 (hg.mono (Icc_subset_Icc le_rfl ht.2.le))
      (hg'.mono (Ioo_subset_Ioo le_rfl ht.2.le)) (hga.trans hz.symm)
    exact hne c ⟨hc.1, hc.2.trans ht.2⟩ he
  refine ⟨hn, tendsto_def.mpr fun S hS => ?_⟩
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (tendsto_def.mp hl S hS)
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨min u b, lt_min hu hab, ?_⟩
  intro t ht
  obtain ⟨htu, htb⟩ := lt_min_iff.mp ht.2
  have hcsub := Icc_subset_Icc (le_refl a) htb.le
  have hdsub := Ioo_subset_Ioo (le_refl a) htb.le
  obtain ⟨c, hc, he⟩ := theorem_7_21 ht.1 (hf.mono hcsub) (hd.mono hdsub)
    (hg.mono hcsub) (hg'.mono hdsub)
  rw [hfa, hga, sub_zero, sub_zero, mul_comm (g t)] at he
  change f t / g t ∈ S
  rw [(div_eq_div_iff (hn t ⟨ht.1, htb⟩) (hne c (hdsub hc))).mpr he]
  exact hsub ⟨hc.1, hc.2.trans htu⟩

abbrev RightHandZeroOverZeroRuleByCauchyMeanValue := @exercise_7_6_19

private theorem detRows (p q r s t u x y z : ℝ) :
    Matrix.det !![p, q, r; s, t, u; x, y, z] =
      (q * u - r * t) * x + (r * s - p * u) * y + (p * t - q * s) * z := by
  rw [Matrix.det_fin_three]
  change p * t * z - p * u * y - q * s * z + q * u * x + r * s * y - r * t * x = _
  ring

theorem exercise_7_6_20 (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) (hg : ContinuousOn g (Icc a b))
    (hg' : DifferentiableOn ℝ g (Ioo a b)) :
    (∀ c : ℝ, Matrix.det !![f a, g a, 1; f b, g b, 1; deriv f c, deriv g c, 0] = 0 ↔
      (f b - f a) * deriv g c = (g b - g a) * deriv f c) ∧
    ∃ c ∈ Ioo a b, Matrix.det !![f a, g a, 1; f b, g b, 1; deriv f c, deriv g c, 0] = 0 := by
  have h (c : ℝ) :
      Matrix.det !![f a, g a, 1; f b, g b, 1; deriv f c, deriv g c, 0] = 0 ↔
        (f b - f a) * deriv g c = (g b - g a) * deriv f c := by
    rw [detRows]
    constructor <;> intro he <;> linarith
  obtain ⟨c, hc, he⟩ := theorem_7_21 hab hf hd hg hg'
  exact ⟨h, c, hc, (h c).mpr he⟩

abbrev CauchyEqualityInThreeByThreeDeterminantForm := @exercise_7_6_20

theorem note_195 (hf : ContinuousOn f (Icc a b)) (hd : DifferentiableOn ℝ f (Ioo a b))
    (hg : ContinuousOn g (Icc a b)) (hg' : DifferentiableOn ℝ g (Ioo a b))
    (hh : ContinuousOn h (Icc a b)) (hh' : DifferentiableOn ℝ h (Ioo a b)) :
    let φ := fun t => Matrix.det !![f a, g a, h a; f b, g b, h b; f t, g t, h t]
    ContinuousOn φ (Icc a b) ∧ φ a = 0 ∧ φ b = 0 ∧ ∀ c ∈ Ioo a b,
      HasDerivAt φ (Matrix.det !![f a, g a, h a; f b, g b, h b; deriv f c, deriv g c, deriv h c]) c := by
  simp only [detRows]
  refine ⟨((continuousOn_const.mul hf).add (continuousOn_const.mul hg)).add
    (continuousOn_const.mul hh), by ring, by ring, ?_⟩
  intro c hc
  have hn := isOpen_Ioo.mem_nhds hc
  exact (((hd.differentiableAt hn).hasDerivAt.const_mul _).fun_add
    ((hg'.differentiableAt hn).hasDerivAt.const_mul _)).fun_add
    ((hh'.differentiableAt hn).hasDerivAt.const_mul _)

abbrev VariableLastRowDeterminantAndItsDerivative := @note_195

theorem exercise_7_6_21 (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : DifferentiableOn ℝ f (Ioo a b)) (hg : ContinuousOn g (Icc a b))
    (hg' : DifferentiableOn ℝ g (Ioo a b)) (hh : ContinuousOn h (Icc a b))
    (hh' : DifferentiableOn ℝ h (Ioo a b)) :
    ∃ c ∈ Ioo a b,
      Matrix.det !![f a, g a, h a; f b, g b, h b; deriv f c, deriv g c, deriv h c] = 0 := by
  obtain ⟨hφ, h₀, h₁, hφ'⟩ := note_195 hf hd hg hg' hh hh'
  obtain ⟨c, hc, hz⟩ := theorem_7_19 hab hφ
    (fun x hx => (hφ' x hx).differentiableAt.differentiableWithinAt) (h₀.trans h₁.symm)
  exact ⟨c, hc, (hφ' c hc).deriv.symm.trans hz⟩

abbrev ThreeFunctionCauchyMeanValueDeterminant := @exercise_7_6_21

end Bruckner.ElementaryRealAnalysis.Chapter07
