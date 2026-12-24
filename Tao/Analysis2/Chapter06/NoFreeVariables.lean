import Tao.Analysis2.Chapter06.ImplicitFunction
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Endpoint dimension of Theorem 6.8.1. Chapter 6 uses
positive-dimensional row spaces. For one ambient variable
there are no free coordinates. Use the singleton empty tuple
space explicitly and the ordinary zero Fréchet derivative
there. There are no coordinate identities to check. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Function

abbrev NoVariables := EuclideanSpace ℝ (Fin 0)

theorem p154_l28 {E : Set (RowVector 1)} {f : RowVector 1 → ℝ} {y : RowVector 1}
    (ho : IsOpen E) (hf : ContinuouslyDifferentiable E (scalarMap f))
    (hy : y ∈ E) (hz : f y = 0) {a : ℝ}
    (ha : HasPartial E (scalarMap f) y 0 (oneRow a)) (hn : a ≠ 0) :
    ∃ (V : Set (RowVector 1)) (g : NoVariables → ℝ), IsOpen V ∧ V ⊆ E ∧ y ∈ V ∧
      g 0 = y 0 ∧ {z | z ∈ V ∧ f z = 0} = (fun t => oneRow (g t)) '' univ ∧
      ContDiff ℝ 1 g ∧ HasFDerivAt g (0 : NoVariables →L[ℝ] ℝ) 0 := by
  obtain ⟨A,h⟩ := (continuousDerivativeField ho).mp hf
  have hd := h.derivative y hy
  have he := tendsto_nhds_unique (p137_l29 (by rwa [ho.interior_eq]) hd 0).1.2 ha.2
  have hu (t : RowVector 1) : A y t 0 = t 0 * a := by
    rw [p130_l27 hd.2.2.1 t,Fin.sum_univ_one,he]
    rfl
  have hb : Bijective (A y) := by
    constructor
    · intro t s ht
      ext j
      fin_cases j
      change t 0 = s 0
      apply mul_right_cancel₀ hn
      rw [← hu,← hu,ht]
    · intro t
      refine ⟨oneRow (t 0/a),?_⟩
      ext j
      fin_cases j
      change A y _ 0 = t 0
      rw [hu]
      exact div_mul_cancel₀ _ hn
  obtain ⟨V,_,_,hi,_⟩ := theorem_6_7_2 ho hf hy hd hb
  refine ⟨V,fun _ => y 0,hi.source,hi.subset,hi.point,rfl,?_,contDiff_const,
    hasFDerivAt_const _ _⟩
  have ht : oneRow (y 0) = y := by ext j; fin_cases j; rfl
  apply Subset.antisymm
  · rintro z ⟨hv,hz'⟩
    have hw : scalarMap f z = scalarMap f y := congrArg oneRow (hz'.trans hz.symm)
    exact ⟨0,mem_univ _,ht.trans (hi.bijection.2.1 hv hi.point hw).symm⟩
  · rintro _ ⟨_,_,rfl⟩
    dsimp only
    rw [ht]
    exact ⟨hi.point,hz⟩

abbrev ImplicitFunctionWithNoFreeVariables := @p154_l28

end

end Tao.Analysis2.Chapter06
