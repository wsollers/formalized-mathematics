import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.NormNum
open MeasureTheory Set
open scoped unitInterval ENNReal

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Appendix1

theorem continuousIntegralNorm :
    let a : AddCommGroup C(I,ℝ) := inferInstance
    ∃ m : NormedAddCommGroup C(I,ℝ), m.toAddCommGroup = a ∧ ∀ f : C(I,ℝ),
      @norm _ m.toNorm f = ∫ t : I, |f t| := by
  letI : (volume : Measure I).IsOpenPosMeasure := by
    constructor
    intro U hU hne
    rcases isOpen_induced_iff.mp hU with ⟨V,hV,rfl⟩
    rcases hne with ⟨x,hx⟩
    have hxcl : (x : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact x.property
    have hneV : (V ∩ Ioo (0 : ℝ) 1).Nonempty := by
      rcases mem_closure_iff.mp hxcl V hV hx with ⟨y,hyV,hyI⟩
      exact ⟨y,hyV,hyI⟩
    apply ne_of_gt
    apply lt_of_lt_of_le ((hV.inter isOpen_Ioo).measure_pos volume hneV)
    rw [unitInterval.volume_apply]
    apply measure_mono
    intro y hy
    exact ⟨⟨y,le_of_lt hy.2.1,le_of_lt hy.2.2⟩,hy.1,rfl⟩
  let T := ContinuousMap.toLp (E := ℝ) 1 (volume : Measure I) ℝ
  let m := NormedAddCommGroup.induced C(I,ℝ) (Lp ℝ 1 (volume : Measure I))
    T.toLinearMap.toAddMonoidHom (ContinuousMap.toLp_injective volume)
  refine ⟨m,rfl,fun f => ?_⟩
  change ‖T f‖ = _
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) (μ := volume) f] with t ht
  rw [ht,Real.norm_eq_abs]
abbrev ContinuousIntegralNorm := continuousIntegralNorm

theorem continuousSquareIntegralNorm :
    let a : AddCommGroup C(I,ℝ) := inferInstance
    ∃ m : NormedAddCommGroup C(I,ℝ), m.toAddCommGroup = a ∧ ∀ f : C(I,ℝ),
      @norm _ m.toNorm f = Real.sqrt (∫ t : I, (f t)^2) := by
  letI : (volume : Measure I).IsOpenPosMeasure := by
    constructor
    intro U hU hne
    rcases isOpen_induced_iff.mp hU with ⟨V,hV,rfl⟩
    rcases hne with ⟨x,hx⟩
    have hxcl : (x : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact x.property
    have hneV : (V ∩ Ioo (0 : ℝ) 1).Nonempty := by
      rcases mem_closure_iff.mp hxcl V hV hx with ⟨y,hyV,hyI⟩
      exact ⟨y,hyV,hyI⟩
    apply ne_of_gt
    apply lt_of_lt_of_le ((hV.inter isOpen_Ioo).measure_pos volume hneV)
    rw [unitInterval.volume_apply]
    apply measure_mono
    intro y hy
    exact ⟨⟨y,le_of_lt hy.2.1,le_of_lt hy.2.2⟩,hy.1,rfl⟩
  let T := ContinuousMap.toLp (E := ℝ) 2 (volume : Measure I) ℝ
  let m := NormedAddCommGroup.induced C(I,ℝ) (Lp ℝ 2 (volume : Measure I))
    T.toLinearMap.toAddMonoidHom (ContinuousMap.toLp_injective volume)
  refine ⟨m,rfl,fun f => ?_⟩
  change ‖T f‖ = _
  rw [norm_eq_sqrt_real_inner,L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (μ := volume) f] with t ht
  rw [ht,Real.inner_apply,pow_two]
abbrev ContinuousSquareIntegralNorm := continuousSquareIntegralNorm
end Kaplansky.SetTheoryAndMetricSpaces.Appendix1
