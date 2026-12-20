import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Proper
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Complex.Liouville

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Function Filter Topology Bornology
open scoped Topology OnePoint

private abbrev S := OnePoint ℂ
private abbrev affine : ℂ → S := OnePoint.some

private def reciprocal (x : S) : S :=
  x.elim (affine 0) fun z => if z = 0 then ∞ else affine z⁻¹

private lemma reciprocal_zero : reciprocal (affine 0) = ∞ := by
  simp [reciprocal,affine]

private lemma reciprocal_ne {z : ℂ} (hz : z ≠ 0) :
    reciprocal (affine z) = affine z⁻¹ := by simp [reciprocal,affine,hz]

private lemma involutive_reciprocal : Involutive reciprocal := by
  intro x
  induction x using OnePoint.rec with
  | infty => exact reciprocal_zero
  | coe z =>
    by_cases hz : z = 0
    · subst z; change reciprocal (reciprocal (affine 0)) = _
      rw [reciprocal_zero]; rfl
    · change reciprocal (reciprocal (affine z)) = _
      rw [reciprocal_ne hz,reciprocal_ne (inv_ne_zero hz),inv_inv]

private lemma continuous_reciprocal : Continuous reciprocal := by
  rw [OnePoint.continuous_iff,coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact]
  have hc : Continuous affine := OnePoint.continuous_coe
  constructor
  · refine (hc.continuousAt.tendsto.comp tendsto_inv₀_cobounded).congr' ?_
    filter_upwards [eventually_ne_cobounded (0 : ℂ)] with z hz using (reciprocal_ne hz).symm
  · refine continuous_iff_continuousAt.mpr fun z => ?_
    by_cases hz : z = 0
    · subst z
      rw [continuousAt_iff_punctured_nhds]
      change Tendsto (reciprocal ∘ affine) (𝓝[≠] 0) (𝓝 (reciprocal (affine 0)))
      rw [reciprocal_zero]
      have ht : Tendsto affine (cobounded ℂ) (𝓝 ∞) := by
        rw [Metric.cobounded_eq_cocompact,← coclosedCompact_eq_cocompact]
        exact OnePoint.tendsto_coe_infty
      refine (ht.comp tendsto_inv₀_nhdsNE_zero).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (reciprocal_ne hw).symm
    · refine (hc.continuousAt.comp (x := z) (continuousAt_id.inv₀ hz)).congr_of_eventuallyEq ?_
      filter_upwards [eventually_ne_nhds hz] with w hw using reciprocal_ne hw

private def exchange : S ≃ₜ S where
  toFun := reciprocal
  invFun := reciprocal
  left_inv := involutive_reciprocal
  right_inv := involutive_reciprocal
  continuous_toFun := continuous_reciprocal
  continuous_invFun := continuous_reciprocal

-- Supply the two inverse charts explicitly. The overlap is the punctured
-- plane in either parameter, and both transition maps are inversion.
-- On the dense affine chart the function is z/1, at infinity it is 1/z.
theorem p027_l30 :
    ∃ (j : ℂ → OnePoint ℂ) (F : OnePoint ℂ → ℂ),
      IsOpenEmbedding (OnePoint.some : ℂ → OnePoint ℂ) ∧
      DenseRange (OnePoint.some : ℂ → OnePoint ℂ) ∧ IsOpenEmbedding j ∧
      range OnePoint.some ∪ range j = univ ∧
      j 0 = ∞ ∧ (∀ z ≠ 0, j z = OnePoint.some z⁻¹) ∧
      DifferentiableOn ℂ (fun z : ℂ => z⁻¹) {0}ᶜ ∧
      (∀ z : ℂ, F (OnePoint.some z) = z) ∧ (∀ z ≠ 0, F (j z) = 1 / z) ∧
      ¬ ∃ P Q : OnePoint ℂ → ℂ,
        Differentiable ℂ (P ∘ OnePoint.some) ∧ Differentiable ℂ (P ∘ j) ∧
        Differentiable ℂ (Q ∘ OnePoint.some) ∧ Differentiable ℂ (Q ∘ j) ∧
        (∃ x, Q x ≠ 0) ∧ ∀ x ∈ range OnePoint.some, P x = F x * Q x := by
  let j := exchange ∘ affine
  let F := fun x : S => x.elim 0 id
  have hi : IsOpenEmbedding affine := OnePoint.isOpenEmbedding_coe
  have hj : IsOpenEmbedding j := exchange.isOpenEmbedding.comp hi
  have cover : range affine ∪ range j = univ := by
    apply eq_univ_of_forall
    intro x
    induction x using OnePoint.rec with
    | infty => exact Or.inr ⟨0,reciprocal_zero⟩
    | coe z => exact Or.inl ⟨z,rfl⟩
  refine ⟨j,F,hi,OnePoint.denseRange_coe,hj,cover,reciprocal_zero,
    fun _ hz => reciprocal_ne hz,differentiableOn_id.inv (fun _ h => h),fun _ => rfl,?_,?_⟩
  · intro z hz
    rw [show j z = affine z⁻¹ from reciprocal_ne hz,one_div]; rfl
  have constant (P : S → ℂ) (hp : Differentiable ℂ (P ∘ affine))
      (hp' : Differentiable ℂ (P ∘ j)) : ∀ x, P x = P (affine 0) := by
    have con : Continuous P := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      have h : x ∈ range affine ∪ range j := by rw [cover]; trivial
      rcases h with ⟨z,rfl⟩|⟨z,rfl⟩
      · exact hi.continuousAt_iff.mp (hp z).continuousAt
      · exact hj.continuousAt_iff.mp (hp' z).continuousAt
    have hb := (isCompact_range con).isBounded.subset (range_comp_subset_range affine P)
    have he : EqOn P (fun _ => P (affine 0)) (range affine) := by
      rintro _ ⟨z,rfl⟩
      exact hp.apply_eq_apply_of_bounded hb z 0
    exact fun x => he.closure con continuous_const (OnePoint.denseRange_coe x)
  rintro ⟨P,Q,hp,hp',hq,hq',⟨x,hx⟩,e⟩
  have h (z : ℂ) : P (affine 0) = z * Q (affine 0) := by
    have h' : P (affine z) = z * Q (affine z) := e _ (mem_range_self z)
    rwa [constant P hp hp' (affine z),constant Q hq hq' (affine z)] at h'
  apply hx
  rw [constant Q hq hq' x]
  simpa using (h 1).symm.trans (h 0)
abbrev SphereMeromorphicNotGlobalQuotient := p027_l30

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
