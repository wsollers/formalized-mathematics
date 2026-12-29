import Zorich.MathematicalAnalysis2.Chapter10.NonzeroDiagonal
import Zorich.MathematicalAnalysis2.Chapter10.FiniteDomainContinuity

namespace Zorich.MathematicalAnalysis2.Chapter10

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]

-- PDF 112:3–7. Supplied solution to §10.6.4 Problem 2(a).
-- Only the restriction to the span of this one tuple needs to be
-- continuous. Its diagonal vanishes, so successive differentiation
-- frees every slot as in the proof of Theorem 2.
theorem exercise_10_6_2_a {n : ℕ} (A : multilinearTransformations K (fun _ : Fin n => X) Y)
    (symmetric : ∀ v i j, A (v ∘ Equiv.swap i j) = A v)
    (zero : ∀ x, A (fun _ => x) = 0) (v : Fin n → X) : A v = 0 := by
  let V := Submodule.span K (Set.range v)
  letI : FiniteDimensional K V := Module.Finite.span_of_finite K (Set.finite_range v)
  let w : Fin n → V := fun i => ⟨v i, Submodule.subset_span (Set.mem_range_self i)⟩
  let B : multilinearTransformations K (fun _ : Fin n => ↥V) Y :=
    A.compLinearMap (fun _ => V.subtype)
  have linear : definition_10_2_2 K B :=
    fun u i => ⟨B.map_update_add u i, B.map_update_smul u i⟩
  let restricted : p074_l22 K (fun _ : Fin n => ↥V) Y :=
    ⟨B, exercise_10_2_1_b linear⟩
  have exchange (u : Fin n → V) (i j : Fin n) :
      restricted.val (u ∘ Equiv.swap i j) = restricted.val u :=
    symmetric (fun k => (u k).val) i j
  have diagonal (x : V) : restricted.val (fun _ => x) = 0 := zero x.val
  exact symmetricDiagonalDetermines n restricted exchange diagonal w

abbrev SymmetricMultilinearMapDeterminedByDiagonal := @exercise_10_6_2_a

end Zorich.MathematicalAnalysis2.Chapter10
