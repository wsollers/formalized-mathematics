import Zorich.MathematicalAnalysis2.Chapter10.DifferentialRangeIndex
import Zorich.MathematicalAnalysis2.Chapter10.GroupingNorm

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget ArgumentSplit

universe u
variable (K : Type*) [RCLike K] (X Y : Type u)
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]

-- Use the one-coordinate description from §10.2 for the first input.
def firstDifferentialInput : continuousLinearSubspace K X Y ≃ₗᵢ[K]
    p074_l22 K (fun _ : Fin 1 => X) Y where
  toLinearEquiv := asOneInputTransformation K X Y
  norm_map' _ := rfl

-- Replacing the range by a linearly isometric copy preserves each
-- quotient in the transformation norm (10.26).
variable {K Y} {Z : Type u} [NormedAddCommGroup Z] [NormedSpace K Z]

def transportDifferentialRange (e : Y ≃ₗᵢ[K] Z) :
    continuousLinearSubspace K X Y ≃ₗᵢ[K] continuousLinearSubspace K X Z where
  toFun A := ⟨e.toLinearEquiv.toLinearMap.comp A.val, e.continuous.comp A.property⟩
  invFun B := ⟨e.symm.toLinearEquiv.toLinearMap.comp B.val, e.symm.continuous.comp B.property⟩
  left_inv A := Subtype.ext (LinearMap.ext fun x => e.symm_apply_apply (A.val x))
  right_inv B := Subtype.ext (LinearMap.ext fun x => e.apply_symm_apply (B.val x))
  map_add' A B := Subtype.ext (LinearMap.ext fun x => e.map_add (A.val x) (B.val x))
  map_smul' c A := Subtype.ext (LinearMap.ext fun x => e.map_smul c (A.val x))
  norm_map' A := by
    apply congrArg ENNReal.toReal
    change linearTransformationNorm (e.toLinearEquiv.toLinearMap.comp A.val) =
      linearTransformationNorm A.val
    rw [(formula_10_26 _).1, (formula_10_26 _).1]
    apply iSup_congr
    intro x
    apply iSup_congr
    intro _
    rw [LinearMap.comp_apply]
    change ENNReal.ofReal (‖e (A.val x)‖ / ‖x‖) = _
    rw [e.norm_map]

variable (K Y)

-- Separate the first argument from all the others, as in Proposition 4.
private def joinDifferentialInputs (k : ℕ) :
    p074_l22 K (fun _ : Fin 1 => X) (p074_l22 K (fun _ : Fin k => X) Y) ≃ₗᵢ[K]
      p074_l22 K (fun _ : Fin (k + 1) => X) Y := by
  rw [Nat.add_comm k 1]
  exact proposition_10_2_4 (m := 1) (k := k) (fun _ => X)

-- PDF 97:34–42. The induction hypothesis handles the value of
-- the operator on the first vector. Proposition 4 then restores
-- all n + 1 arguments as a single tuple.
def differentialArguments : (n : ℕ) →
    (derivativeRange K X Y (n + 1)).carrier ≃ₗᵢ[K] p074_l22 K (fun _ : Fin (n + 1) => X) Y
  | 0 => firstDifferentialInput K X Y
  | n + 1 =>
    (transportDifferentialRange X (differentialArguments n)).trans
      ((firstDifferentialInput K X _).trans (joinDifferentialInputs K X Y (n + 1)))

variable {K X Y}

def multilinearDifferential {U : Set X} {f : X → Y} (n : ℕ) {x : X}
    (_member : x ∈ (definition_10_5_1 K U f (n + 1)).domain) :
    p074_l22 K (fun _ : Fin (n + 1) => X) Y :=
  differentialArguments K X Y n ((definition_10_5_1 K U f (n + 1)).representative x)

-- Thus the tuple gives back precisely the original operator,
-- with its transformation norm unchanged.
theorem p097_l34 {U : Set X} {f : X → Y} (n : ℕ) {x : X}
    (member : x ∈ (definition_10_5_1 K U f (n + 1)).domain) :
    let arguments := differentialArguments K X Y n
    let value := (definition_10_5_1 K U f (n + 1)).representative x
    let multilinear := multilinearDifferential n member
    arguments.symm multilinear = value ∧ ‖multilinear‖ = ‖value‖ := by
  let arguments := differentialArguments K X Y n
  exact ⟨arguments.symm_apply_apply _, arguments.norm_map _⟩

abbrev MultilinearDifferential := @p097_l34

end
end Zorich.MathematicalAnalysis2.Chapter10
