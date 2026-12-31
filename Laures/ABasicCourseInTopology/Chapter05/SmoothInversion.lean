import Laures.ABasicCourseInTopology.Chapter05.Matrices
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter05
open ChartedSpace Filter Topology
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]

-- In a chart at the unit, the second partial derivative is the identity:
-- multiplication by the unit fixes every point in the chart.
private lemma solveProduct (F : E × E → E) (a : E)
    (smooth : ContDiffAt ℝ ∞ F (a,a)) (unit : ∀ᶠ y in 𝓝 a, F (a,y) = y) :
    ∃ s : E → E, ContDiffAt ℝ ∞ s a ∧ s a = a ∧ ∀ᶠ x in 𝓝 a, F (x,s x) = a := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have nz : (∞ : ℕ∞ω) ≠ 0 := by simp
  have slice : HasFDerivAt (fun y => F (a,y)) (ContinuousLinearMap.id ℝ E) a :=
    (hasFDerivAt_id (𝕜 := ℝ) a).congr_of_eventuallyEq unit
  have partialEq := (show HasFDerivAt (fun y => F (a,y))
      ((fderiv ℝ F (a,a)).comp (ContinuousLinearMap.inr ℝ E E)) a from
    (smooth.differentiableAt nz).hasFDerivAt.comp a
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) a a)).unique slice
  have invertible : ((fderiv ℝ F (a,a)).comp (ContinuousLinearMap.inr ℝ E E)).IsInvertible :=
    ⟨ContinuousLinearEquiv.refl ℝ E,partialEq.symm⟩
  refine ⟨smooth.implicitFunction nz invertible,smooth.contDiffAt_implicitFunction nz invertible,
    smooth.implicitFunction_apply_self nz invertible,?_⟩
  filter_upwards [smooth.eventually_apply_implicitFunction nz invertible] with x hx
  exact hx.trans unit.self_of_nhds

private lemma inversionAtOne [ContMDiffMul 𝓘(ℝ,E) ∞ G] :
    ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun x : G => x⁻¹) 1 := by
  let c := chartAt E (1 : G)
  let a := c 1
  have source : (1 : G) ∈ c.source := mem_chart_source E 1
  have target : a ∈ c.target := c.map_source source
  have back : c.symm a = 1 := c.left_inv source
  have chart : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c 1 :=
    contMDiffOn_chart.contMDiffAt (c.open_source.mem_nhds source)
  have decode : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ c.symm a :=
    contMDiffOn_chart_symm.contMDiffAt (c.open_target.mem_nhds target)
  let F := fun p : E × E => c (c.symm p.1 * c.symm p.2)
  have smooth : ContDiffAt ℝ ∞ F (a,a) := by
    have left : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E) ∞ Prod.fst (a,a) :=
      contDiffAt_fst.contMDiffAt
    have right : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E) ∞ Prod.snd (a,a) :=
      contDiffAt_snd.contMDiffAt
    have prod : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E) ∞
        (fun p : E × E => c.symm p.1 * c.symm p.2) (a,a) :=
      (decode.comp (a,a) left).mul (decode.comp (a,a) right)
    exact (chart.comp_of_eq prod (by simp [back])).contDiffAt
  have unit : ∀ᶠ y in 𝓝 a, F (a,y) = y := by
    filter_upwards [c.open_target.mem_nhds target] with y hy
    change c (c.symm a * c.symm y) = y
    rw [back,one_mul,c.right_inv hy]
  obtain ⟨s,hs,center,solves⟩ := solveProduct F a smooth unit
  let candidate := fun x : G => c.symm (s (c x))
  have regular : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ candidate 1 :=
    decode.comp_of_eq (hs.contMDiffAt.comp 1 chart) center
  -- Only the candidate is known continuous here. Keep its product in
  -- the chart source before using injectivity of the coordinates.
  have product : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun x : G => x * candidate x) 1 :=
    contMDiffAt_id.mul regular
  have within : ∀ᶠ x in 𝓝 (1 : G), x * candidate x ∈ c.source :=
    product.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds (by
      change (1 : G) * c.symm (s a) ∈ c.source
      rw [center,back,one_mul]
      exact source))
  apply regular.congr_of_eventuallyEq
  filter_upwards [within,c.open_source.mem_nhds source,chart.continuousAt.eventually solves]
    with x hprod hx eq
  change c (c.symm (c x) * c.symm (s (c x))) = c 1 at eq
  rw [c.left_inv hx] at eq
  have rightInv : x * candidate x = 1 := c.injOn hprod source eq
  exact inv_eq_of_mul_eq_one_right rightInv

theorem p094_l35 (h : remark_5_1_3 (E := E) G) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun x : G => x⁻¹) ∧ IsTopologicalGroup G := by
  letI : ContMDiffMul 𝓘(ℝ,E) ∞ G := h
  have regular : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun x : G => x⁻¹) := by
    intro g
    have translate : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun x : G => g⁻¹ * x) g :=
      contMDiffAt_mul_left
    have localInv := (inversionAtOne (E := E) (G := G)).comp_of_eq translate (inv_mul_cancel g)
    have shiftBack : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fun x : G => (g⁻¹ * x)⁻¹ * g⁻¹) g :=
      localInv.mul contMDiffAt_const
    simpa only [mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel,mul_one] using shiftBack
  exact ⟨regular,{ continuousMul_of_contMDiffMul 𝓘(ℝ,E) ∞ with continuous_inv := regular.continuous }⟩
abbrev SmoothInversionFromMultiplication := @p094_l35

end Laures.ABasicCourseInTopology.Chapter05
