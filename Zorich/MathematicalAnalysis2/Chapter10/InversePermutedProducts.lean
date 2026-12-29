import Zorich.MathematicalAnalysis2.Chapter10.SmoothOperatorInverse
import Zorich.MathematicalAnalysis2.Chapter10.TaylorCoefficientUniqueness
import Mathlib.Data.Fintype.Perm

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Filter Topology Set DifferentialTarget Asymptotics

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {A : X →L[K] Y}

-- One order of the increments gives the expression in the book,
-- with B : Y → X. Composition of endomorphisms of X is ordered.
def orderedInverseProduct (B : Y →L[K] X) (n : ℕ) :
    MultilinearMap K (fun _ : Fin n => X →L[K] Y) (Y →L[K] X) :=
  (-1 : K) ^ n • ((ContinuousLinearMap.compL K Y X X).flip B).toLinearMap.compMultilinearMap
    ((MultilinearMap.mkPiAlgebraFin K n (X →L[K] X)).compLinearMap
      (fun _ => (ContinuousLinearMap.compL K X Y X B).toLinearMap))

theorem orderedInverseProduct_apply (B : Y →L[K] X) (n : ℕ) (h : Fin n → X →L[K] Y) :
    orderedInverseProduct B n h =
      (-1 : K) ^ n • (List.ofFn fun i => B.comp (h i)).prod.comp B := rfl

def inversePermutedProducts (B : Y →L[K] X) (n : ℕ) :
    MultilinearMap K (fun _ : Fin n => X →L[K] Y) (Y →L[K] X) :=
  ∑ σ : Equiv.Perm (Fin n), (orderedInverseProduct B n).domDomCongr σ

theorem inversePermutedProducts_apply (B : Y →L[K] X) (n : ℕ) (h : Fin n → X →L[K] Y) :
    inversePermutedProducts B n h =
      ∑ σ : Equiv.Perm (Fin n), orderedInverseProduct B n (h ∘ σ) := by
  rw [inversePermutedProducts, sum_apply]
  rfl

-- Swapping positions merely reindexes the sum.
theorem inverseProductsSymmetric (B : Y →L[K] X) (n : ℕ)
    (h : Fin n → X →L[K] Y) (i j : Fin n) :
    inversePermutedProducts B n (h ∘ Equiv.swap i j) = inversePermutedProducts B n h := by
  rw [inversePermutedProducts_apply, inversePermutedProducts_apply]
  exact Equiv.sum_comp (Equiv.mulLeft (Equiv.swap i j))
    (fun σ => orderedInverseProduct B n (h ∘ σ))

-- On the diagonal all n! terms coincide. The Taylor coefficient
-- cancels this multiplicity, leaving the nth term of (10.36).
theorem inverseProductsDiagonal (B : Y →L[K] X) (n : ℕ) (h : X →L[K] Y) :
    inversePermutedProducts B n (fun _ => h) = n.factorial • inverseSeriesTerm B h n := by
  have value : orderedInverseProduct B n (fun _ => h) = inverseSeriesTerm B h n := by
    rw [orderedInverseProduct_apply, inverseSeriesTerm_eq]
    simp
  rw [inversePermutedProducts_apply]
  change (∑ _ : Equiv.Perm (Fin n), orderedInverseProduct B n (fun _ => h)) = _
  rw [value, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

theorem inversePolynomial (B : Y →L[K] X) (n : ℕ) (h : X →L[K] Y) :
    coefficientPolynomial (inversePermutedProducts B) n h =
      ∑ j ∈ Finset.range (n + 1), inverseSeriesTerm B h j := by
  apply Finset.sum_congr rfl
  intro j _
  rw [inverseProductsDiagonal, ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀]
  exact_mod_cast Nat.factorial_ne_zero j

end
end Zorich.MathematicalAnalysis2.Chapter10
