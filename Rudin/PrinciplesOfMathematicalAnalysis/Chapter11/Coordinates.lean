import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Orthonormal
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Parseval

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section
open MeasureTheory
open scoped ComplexConjugate ENNReal NNReal
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℂ}
open scoped InnerProductSpace
local notation "Q" => definition_11_34
local notation "N" => definition_11_34_norm
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {v : ι → E}

variable [CompleteSpace E]

theorem theorem_11_43 (h : Orthonormal ℂ v) (c : ι → ℂ) (s : Summable fun i => ‖c i‖^2) :
    ∃ f : E, HasSum (fun i => c i • v i) f ∧ ∀ i, ⟪v i,f⟫_ℂ = c i := by
  have a : Summable fun i => c i • v i :=
    (h.orthogonalFamily.summable_iff_norm_sq_summable c).mpr s
  refine ⟨_,a.hasSum,fun i => ?_⟩
  have t : Tendsto (fun b : Finset ι => ∑ j ∈ b, c j • v j) atTop
      (𝓝 (∑' j, c j • v j)) := a.hasSum
  apply tendsto_nhds_unique ((tendsto_const_nhds (x := v i)).inner (𝕜 := ℂ) t)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop ({i} : Finset ι)] with b hb
  exact (h.inner_right_sum c (s := b) (hb (Finset.mem_singleton_self i))).symm
noncomputable abbrev RieszFischer := @theorem_11_43

def definition_11_44 (v : ι → E) := Orthonormal ℂ v ∧ ∀ f, (∀ i, ⟪v i,f⟫_ℂ = 0) → ‖f‖ = 0
noncomputable abbrev CompleteOrthonormal := @definition_11_44

theorem definition_11_44_modes : definition_11_44 Chapter08.NormalizedMode := by
  refine ⟨Chapter08.definition_8_10_complex,fun f h => ?_⟩
  have a := Lp.memLp f
  have t := Chapter08.helper_section_limit a
  have z : Chapter08.FourierSection f = fun _ => 0 := by
    funext s
    rw [← Chapter08.helper_projection a]
    simp [Chapter08.OrthogonalPartialSum,Chapter08.definition_8_10_sum,
      Chapter08.RelativeCoefficient,Chapter08.definition_8_10_coeff,h]
  rw [z] at t
  simpa using congrArg norm (tendsto_nhds_unique t tendsto_const_nhds)
noncomputable abbrev CompleteModes := @definition_11_44_modes

theorem helper_basis (h : definition_11_44 v) : ∃ b : HilbertBasis ι ℂ E, ⇑b = v := by
  have z : (Submodule.span ℂ (range v))ᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro f hf
    exact norm_eq_zero.mp (h.2 f fun i =>
      (Submodule.mem_orthogonal _ _).mp hf _ (Submodule.subset_span (mem_range_self i)))
  exact ⟨HilbertBasis.mkOfOrthogonalEqBot h.1 z,HilbertBasis.coe_mkOfOrthogonalEqBot h.1 z⟩
noncomputable abbrev BasisFromCompleteness := @helper_basis

theorem theorem_11_45 (h : definition_11_44 v) (f : E) :
    HasSum (fun i => ⟪v i,f⟫_ℂ • v i) f ∧
    HasSum (fun i => ‖⟪v i,f⟫_ℂ‖^2) (‖f‖^2) := by
  obtain ⟨b,rfl⟩ := helper_basis h
  have t := b.hasSum_repr f
  simp only [HilbertBasis.repr_apply_apply] at t
  refine ⟨t,?_⟩
  change Tendsto (fun s : Finset ι => ∑ i ∈ s, ⟪b i,f⟫_ℂ • b i) atTop (𝓝 f) at t
  exact (t.norm.pow 2).congr fun s => (Chapter08.theorem_8_11_finite h.1 f s).1
noncomputable abbrev GeneralParseval := @theorem_11_45

theorem theorem_11_45_coordinates (h : definition_11_44 v) :
    ∃ e : E ≃ₗᵢ[ℂ] lp (fun _ : ι => ℂ) 2, ∀ f i, e f i = ⟪v i,f⟫_ℂ := by
  obtain ⟨b,rfl⟩ := helper_basis h
  exact ⟨b.repr,b.repr_apply_apply⟩
noncomputable abbrev HilbertCoordinates := @theorem_11_45_coordinates

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
