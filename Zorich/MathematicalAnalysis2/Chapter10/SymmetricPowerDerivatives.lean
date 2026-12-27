import Zorich.MathematicalAnalysis2.Chapter10.SymmetricPowerStep
import Zorich.MathematicalAnalysis2.Chapter10.ConstantDifferential
import Mathlib.Data.Nat.Factorial.Basic

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget Set

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {r k n : ℕ}

-- PDF 103:26–29. The first r entries are the ones still to be
-- specialized to x. They are followed by the k directions.
def powerInputs (count : r + k = n) (v : Fin r → X) (h : Fin k → X) (i : Fin n) : X :=
  if small : i.val < r then v ⟨i.val, small⟩ else h ⟨i.val - r, by omega⟩

omit [NormedAddCommGroup X] in
private theorem powerInputs_step (count : r + (k + 1) = n) (v : Fin r → X)
    (h : Fin (k + 1) → X) :
    powerInputs (n := n) (r := r + 1) (k := k) (by omega) (Fin.snoc v (h 0)) (Fin.tail h) =
      powerInputs count v h := by
  funext i
  by_cases inside : i.val < r
  · rw [powerInputs, dif_pos (show i.val < r + 1 by omega), powerInputs, dif_pos inside]
    have cast : (⟨i.val, show i.val < r + 1 by omega⟩ : Fin (r + 1)) =
        (⟨i.val, inside⟩ : Fin r).castSucc := rfl
    rw [cast, Fin.snoc_castSucc]
  by_cases edge : i.val = r
  · have small : i.val < r + 1 := by omega
    rw [powerInputs, dif_pos small, powerInputs, dif_neg inside,
      show (⟨i.val, small⟩ : Fin (r + 1)) = Fin.last r from Fin.ext edge, Fin.snoc_last]
    apply congrArg h
    exact Fin.ext (by simp [edge])
  rw [powerInputs, dif_neg (show ¬ i.val < r + 1 by omega), powerInputs, dif_neg inside]
  apply congrArg h
  apply Fin.ext
  simp only [Fin.val_succ]
  omega

def diagonalPower (A : p074_l22 K (fun _ : Fin n => X) Y) (x : X) : Y :=
  A.val (fun _ => x)

-- At order k the derivative is itself a diagonal power, now
-- with values in the kth operator space. Thus Example 1 applies
-- again, with the number of repeated arguments reduced by one.
private theorem powerStages (A : p074_l22 K (fun _ : Fin n => X) Y)
    (symmetric : ∀ v i j, A.val (v ∘ Equiv.swap i j) = A.val v)
    (k r : ℕ) (count : r + k = n) :
    let F := definition_10_5_1 K univ (diagonalPower A) k
    F.domain = univ ∧
      ∃ B : p074_l22 K (fun _ : Fin r => X) (derivativeRange K X Y k).carrier,
        (∀ v i j, B.val (v ∘ Equiv.swap i j) = B.val v) ∧
        F.representative = diagonalPower B ∧
        ∀ v h, (evaluateTuple K Y k h).val (B.val v) =
          n.descFactorial k • A.val (powerInputs count v h) := by
  induction k generalizing r with
  | zero =>
    simp only [Nat.add_zero] at count
    subst r
    refine ⟨rfl, A, symmetric, rfl, fun v h => ?_⟩
    rw [Nat.descFactorial_zero, one_smul]
    change A.val v = _
    apply congrArg A.val
    funext i
    rw [powerInputs, dif_pos i.isLt]
  | succ k previous =>
    obtain ⟨whole, B, symmetricB, same, value⟩ := previous (r + 1) (by omega)
    let F := definition_10_5_1 K univ (diagonalPower A) k
    have tangent (x : X) : definition_10_3_2 F.domain F.representative x
        ((powerStep B).val (fun _ => x)) := by
      dsimp only [F]
      rw [whole, same]
      exact powerStep_derivative B symmetricB x
    have member (x : X) : x ∈ (definition_10_5_1 K univ (diagonalPower A) (k + 1)).domain :=
      ⟨(tangent x).1, _, (tangent x).2⟩
    refine ⟨Set.eq_univ_of_forall member, powerStep B, powerStep_symmetric B symmetricB, ?_, ?_⟩
    · funext x
      exact ((formula_10_60 K univ (diagonalPower A) k (member x)).2 _ (tangent x)).symm
    intro v h
    change (evaluateTuple K Y k (Fin.tail h)).val (((powerStep B).val v).val (h 0)) = _
    rw [powerStep_apply, map_nsmul, value, ← mul_smul, Nat.descFactorial_succ,
      show n - k = r + 1 by omega, powerInputs_step count v h]

-- The factor at order k is n(n−1)⋯(n−k+1). After n steps
-- there are no entries left for x, so one further derivative is zero.
theorem exercise_10_5_4 (A : p074_l22 K (fun _ : Fin n => X) Y)
    (symmetric : ∀ v i j, A.val (v ∘ Equiv.swap i j) = A.val v) :
    (∀ k r : ℕ, ∀ count : r + k = n,
      let F := definition_10_5_1 K univ (diagonalPower A) k
      F.domain = univ ∧ ∀ x h, (evaluateTuple K Y k h).val (F.representative x) =
        n.descFactorial k • A.val (powerInputs count (fun _ => x) h)) ∧
    (let F := definition_10_5_1 K univ (diagonalPower A) (n + 1)
     F.domain = univ ∧ ∀ x, F.representative x = 0) := by
  constructor
  · intro k r count
    obtain ⟨whole, B, _, same, value⟩ := powerStages A symmetric k r count
    refine ⟨whole, fun x h => ?_⟩
    rw [same]
    exact value _ h
  obtain ⟨whole, B, _, same, _⟩ := powerStages A symmetric n 0 (Nat.zero_add n)
  let F := definition_10_5_1 K univ (diagonalPower A) n
  have constant (z : X) (_ : z ∈ F.domain) : F.representative z = B.val (fun _ => 0) := by
    dsimp only [F]
    rw [same]
    exact congrArg B.val (Subsingleton.elim _ _)
  have vanishes (x : X) : ∃ d : definition_10_3_1 F.domain F.representative x K,
      differentialAt d = 0 :=
    example_10_3_1 K (by simp [F, whole]) constant
  refine ⟨Set.eq_univ_of_forall (fun x => (vanishes x).choose), fun x => ?_⟩
  obtain ⟨d, zero⟩ := vanishes x
  exact ((formula_10_60 K univ (diagonalPower A) n d).2 _ (differentialAt_spec d)).symm.trans zero

abbrev SuccessiveDerivativesOfSymmetricPower := @exercise_10_5_4

end
end Zorich.MathematicalAnalysis2.Chapter10
