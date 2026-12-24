import Zorich.MathematicalAnalysis2.Chapter10.ContinuousTransformationNorm

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section

variable (K : Type*) [RCLike K] {n : ℕ} (X : Fin n → Type*) (E Y : Type*)
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup Y] [NormedSpace K Y]

-- PDF 75:3–6. Give the vector space the norm just proved in
-- Proposition 2. The topology comes from this norm.
theorem p075_l03 :
    letI : Norm (p074_l22 K X Y) := ⟨continuousTransformationNorm⟩
    NormedSpace.Core K (p074_l22 K X Y) := by
  letI : Norm (p074_l22 K X Y) := ⟨continuousTransformationNorm⟩
  have laws := proposition_10_2_2 (K := K) (X := X) (Y := Y)
  exact ⟨⟨fun _ => ENNReal.toReal_nonneg, laws.homogeneous, laws.triangle⟩, laws.zero⟩

-- The single-input space has the same pointwise operations.
def continuousLinearSubspace : Submodule K (E →ₗ[K] Y) where
  carrier := p074_l12 K E Y
  zero_mem' := continuous_const
  add_mem' := by
    intro A B first second
    change Continuous A at first
    change Continuous B at second
    exact first.add second
  smul_mem' := by
    intro c A continuous
    change Continuous A at continuous
    exact continuous_const.smul continuous

-- The identification from PDF 74:12–13 respects the operations.
def asOneInputTransformation :
    continuousLinearSubspace K E Y ≃ₗ[K] p074_l22 K (fun _ : Fin 1 => E) Y where
  toEquiv := (continuousOneVariableEquiv K E Y).symm
  map_add' _ _ := Subtype.ext (MultilinearMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (MultilinearMap.ext fun _ => rfl)

def continuousLinearNorm (A : continuousLinearSubspace K E Y) : ℝ :=
  (linearTransformationNorm A.val).toReal

-- PDF 75:6–7. Transfer the same norm to continuous linear maps.
theorem p075_l06 :
    letI : Norm (continuousLinearSubspace K E Y) := ⟨continuousLinearNorm K E Y⟩
    NormedSpace.Core K (continuousLinearSubspace K E Y) := by
  letI : Norm (continuousLinearSubspace K E Y) := ⟨continuousLinearNorm K E Y⟩
  let oneInput := asOneInputTransformation K E Y
  have laws := proposition_10_2_2 (K := K) (X := fun _ : Fin 1 => E) (Y := Y)
  refine ⟨⟨fun _ => ENNReal.toReal_nonneg, ?_, ?_⟩, ?_⟩
  · intro c A
    exact laws.homogeneous c (oneInput A)
  · intro A B
    exact laws.triangle (oneInput A) (oneInput B)
  intro A
  exact (laws.zero (oneInput A)).trans (map_eq_zero_iff oneInput oneInput.injective)

abbrev NormedMultilinearSpace := @p075_l03
abbrev NormedLinearSpace := @p075_l06

end
end Zorich.MathematicalAnalysis2.Chapter10
