import Rudin.PrinciplesOfMathematicalAnalysis.Chapter01.CutField
import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Order.CompleteField
import Mathlib.Algebra.Field.Subfield.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter01

def appendix_rational_cut (r : ℚ) : appendix_cut := ⟨Set.Iio r, helper_rational_lower_ray_cut r⟩
abbrev RationalDedekindEmbedding := @appendix_rational_cut

theorem appendix_rational_cut_add (r s : ℚ) :
    appendix_rational_cut (r + s) = appendix_rational_cut r + appendix_rational_cut s := by
  apply Subtype.ext; apply Set.ext
  intro p
  constructor
  · intro hp
    change p < r + s at hp
    let t := (r + s - p) / 2
    have ht : 0 < t := by dsimp [t]; linarith
    refine ⟨r - t, (show r - t < r by linarith), s - t, (show s - t < s by linarith), ?_⟩
    dsimp [t]; ring
  · rintro ⟨u, hu, v, hv, rfl⟩
    change u < r at hu
    change v < s at hv
    change u + v < r + s
    linarith
abbrev RationalCutsPreserveAddition := @appendix_rational_cut_add

def helper_rational_cut_add_hom : ℚ →+ appendix_cut where
  toFun := appendix_rational_cut
  map_zero' := rfl
  map_add' := appendix_rational_cut_add
abbrev RationalCutAdditiveHomomorphism := @helper_rational_cut_add_hom

theorem helper_rational_cut_cast (r : ℚ) : appendix_rational_cut r = (r : appendix_cut) := by
  have h := map_ratCast_smul helper_rational_cut_add_hom ℚ appendix_cut r (1 : ℚ)
  have hone : helper_rational_cut_add_hom (1 : ℚ) = (1 : appendix_cut) := rfl
  simp only [Rat.cast_id, smul_eq_mul, mul_one, hone] at h
  change helper_rational_cut_add_hom r = (r : appendix_cut)
  exact h

abbrev RationalCutAgreesWithFieldCast := @helper_rational_cut_cast

theorem appendix_rational_cut_mul (r s : ℚ) :
    appendix_rational_cut (r * s) = appendix_rational_cut r * appendix_rational_cut s := by
  simp only [helper_rational_cut_cast, Rat.cast_mul]
abbrev RationalCutsPreserveMultiplication := @appendix_rational_cut_mul

theorem appendix_rational_cut_lt (r s : ℚ) :
    appendix_rational_cut r < appendix_rational_cut s ↔ r < s := by
  simp only [helper_rational_cut_cast, Rat.cast_lt]
abbrev RationalCutsPreserveStrictOrder := @appendix_rational_cut_lt

noncomputable def appendix_rational_embedding : ℚ →+*o appendix_cut :=
  ⟨Rat.castHom appendix_cut, Rat.cast_mono⟩
noncomputable abbrev RationalCutOrderedFieldEmbedding := @appendix_rational_embedding

theorem appendix_rational_embedding_apply (r : ℚ) :
    appendix_rational_embedding r = appendix_rational_cut r := (helper_rational_cut_cast r).symm
abbrev RationalCutEmbeddingFormula := @appendix_rational_embedding_apply

noncomputable def appendix_rational_subfield : Subfield appendix_cut :=
  appendix_rational_embedding.toRingHom.fieldRange
noncomputable abbrev RationalCutsSubfield := @appendix_rational_subfield

noncomputable def appendix_step_9 : ℚ ≃+* appendix_rational_subfield :=
  appendix_rational_embedding.toRingHom.rangeRestrictFieldEquiv

noncomputable abbrev RationalsIsomorphicToRationalCuts := @appendix_step_9

theorem appendix_complete_ordered_field_exists :
    ∃ (K : Type) (f : Field K) (o : LinearOrder K),
      letI := f
      letI := o
      IsStrictOrderedRing K ∧ LeastUpperBoundProperty K ∧
        ∃ ι : ℚ →+* K, Function.Injective ι ∧ StrictMono ι := by
  refine ⟨appendix_cut, appendix_cut_field, helper_cut_linear_order,
    appendix_cut_ordered_field, appendix_step_3, Rat.castHom appendix_cut,
    Rat.cast_injective, Rat.cast_strictMono⟩
abbrev CompleteOrderedFieldConstructedFromCuts := @appendix_complete_ordered_field_exists

theorem appendix_complete_field_uniqueness (K L : Type*)
    [Field K] [ConditionallyCompleteLinearOrder K] [IsStrictOrderedRing K]
    [Field L] [ConditionallyCompleteLinearOrder L] [IsStrictOrderedRing L] :
    Nonempty (K ≃+*o L) :=
  ⟨ConditionallyCompleteLinearOrderedField.inducedOrderRingIso K L⟩
abbrev CompleteOrderedFieldsAreIsomorphic := @appendix_complete_field_uniqueness

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter01
