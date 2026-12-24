import Tao.Analysis2.Chapter06.MatrixCorrespondence

/-! PDF 128 and Remark 6.1.14 on PDF 131. A family is a basis
when each vector has unique coordinates. Scaling the standard
basis gives infinitely many such families. If we change the
source basis alone, even the identity has a different matrix. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

variable {m n : ℕ} [NeZero m] [NeZero n]

def coordinateExpansion (b : Fin n → RowVector n) (x : RowVector n) :=
  ∑ j, x j • b j

def scaledBasis (n : ℕ) [NeZero n] (c : ℝ) (j : Fin n) := c • basisRow j

theorem scaledExpansion (c : ℝ) (x : RowVector n) :
    coordinateExpansion (scaledBasis n c) x = c • x := by
  unfold coordinateExpansion scaledBasis
  conv_rhs => rw [p127_l42 x,Finset.smul_sum]
  exact Finset.sum_congr rfl (fun j _ => smul_comm (x j) c (basisRow j))

theorem scaledBasisInjective (n : ℕ) [NeZero n] : Function.Injective (scaledBasis n) := by
  intro c d h
  have he := congrArg (fun b : Fin n → RowVector n => b 0 0) h
  simpa [scaledBasis,basisRowValue] using he

theorem scaledBasisBijective {c : ℝ} (hc : c ≠ 0) :
    Function.Bijective (coordinateExpansion (scaledBasis n c)) := by
  constructor
  · intro x y he
    rw [scaledExpansion,scaledExpansion] at he
    simpa only [inv_smul_smul₀ hc] using congrArg (fun z : RowVector n => c⁻¹ • z) he
  · intro y
    exact ⟨c⁻¹ • y,by rw [scaledExpansion,smul_inv_smul₀ hc]⟩

theorem p128_l14 (n : ℕ) [NeZero n] :
    ∃ b : ℕ → Fin n → RowVector n, Function.Injective b ∧
      ∀ k, Function.Bijective (coordinateExpansion (b k)) := by
  refine ⟨fun k => scaledBasis n (k+1),?_,fun k => scaledBasisBijective (by positivity)⟩
  intro i j he
  have h := scaledBasisInjective n he
  exact_mod_cast add_right_cancel h

abbrev InfinitelyManyBases := p128_l14

def sourceMatrix (T : RowVector n → RowVector m) (b : Fin n → RowVector n) : RealMatrix m n :=
  Matrix.of (fun i j => T (b j) i)

theorem sourceCoordinates (T : RowVector n → RowVector m) (hT : LinearTransformation T)
    (b : Fin n → RowVector n) (x : RowVector n) :
    T (coordinateExpansion b x) = matrixAction (sourceMatrix T b) x := by
  have h : T (coordinateExpansion b x) = ∑ j, x j • T (b j) := by
    change asLinearMap hT (∑ j, x j • b j) = _
    rw [map_sum]
    simp only [map_smul]
    rfl
  rw [h]
  ext i
  rw [p130_l03,rowSumAt]
  exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)

theorem p131_l44 (n : ℕ) [NeZero n] :
    Function.Bijective (coordinateExpansion (scaledBasis n 2)) ∧
    sourceMatrix id (scaledBasis n 2) ≠ imageColumns (id : RowVector n → RowVector n) := by
  refine ⟨scaledBasisBijective (by norm_num),fun he => ?_⟩
  have h := congrArg (fun A : RealMatrix n n => A 0 0) he
  norm_num [sourceMatrix,imageColumns,p130_l22,scaledBasis,basisRowValue] at h

abbrev IdentityDependsOnSourceBasis := p131_l44

end

end Tao.Analysis2.Chapter06
