import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.LocalInverse

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {s : Set (X × Y)} {a : X} {b : Y} {f : X × Y → X}
  {A : X ≃L[ℝ] X} {B : Y →L[ℝ] X}

theorem notation_9_26 (D : X × Y →L[ℝ] X) (h : X) (k : Y) :
    D (h,k) = (D.comp (.inl ℝ X Y)) h + (D.comp (.inr ℝ X Y)) k := by
  change D (h,k) = D (h,0) + D (0,k)
  rw [← map_add]
  simp
noncomputable abbrev SplitOperator := @notation_9_26

theorem theorem_9_27 (A : X ≃L[ℝ] X) (B : Y →L[ℝ] X) (k : Y) :
    ∀ h, A h + B k = 0 ↔ h = -A.symm (B k) := by
  intro h
  conv_rhs => rw [← A.injective.eq_iff]
  rw [map_neg, A.apply_symm_apply, add_eq_zero_iff_eq_neg]
noncomputable abbrev LinearImplicitSolution := @theorem_9_27

def helper_augmented (A : X ≃L[ℝ] X) (B : Y →L[ℝ] X) : (X × Y) ≃L[ℝ] (X × Y) :=
  (ContinuousLinearEquiv.prodComm ℝ X Y).trans
    (((ContinuousLinearEquiv.refl ℝ Y).skewProd A B).trans
      (ContinuousLinearEquiv.prodComm ℝ Y X))
noncomputable abbrev AugmentedEquivalence := @helper_augmented

theorem theorem_9_28_block (h : HasFDerivAt f ((A : X →L[ℝ] X).coprod B) (a,b)) :
    HasFDerivAt (fun z => (f z, z.2)) (helper_augmented A B : X × Y →L[ℝ] X × Y) (a,b) :=
  h.prodMk (hasFDerivAt_snd)
noncomputable abbrev AugmentedDerivative := @theorem_9_28_block

theorem theorem_9_28_derivative (A : X ≃L[ℝ] X) (B : Y →L[ℝ] X) (v : Y) :
    let L := -(A.symm : X →L[ℝ] X).comp B
    (helper_augmented A B).symm (0,v) = (L v,v) ∧ A (L v) + B v = 0 := by
  dsimp only
  constructor
  · change (A.symm (0 - B v), v) = (-A.symm (B v), v)
    rw [zero_sub, map_neg]
  · exact (theorem_9_27 A B v _).mpr rfl
noncomputable abbrev ImplicitDerivative := @theorem_9_28_derivative

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
