import Zorich.MathematicalAnalysis2.Chapter10.MultilinearDifferential
import Zorich.MathematicalAnalysis2.Chapter10.DifferentialChainRule
import Zorich.MathematicalAnalysis2.Chapter10.LinearDifferential
import Zorich.MathematicalAnalysis2.Chapter10.ProductDifferential

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ENNReal

variable {K : Type*} [RCLike K] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {n : ℕ} (A : p074_l22 K (fun _ : Fin (n + 1) => X) Y)

-- PDF 101:43–102:23. In the notation Axⁿ with n fixed arguments,
-- leave the last slot free. Here A has n+1 slots in total.
def lastArgumentAt (x : X) : continuousLinearSubspace K X Y :=
  ⟨{ toFun := fun h => A.val (Function.update (fun _ => x) (Fin.last n) h)
     map_add' := fun h k => A.val.map_update_add _ _ h k
     map_smul' := fun c h => A.val.map_update_smul _ _ c h },
    (show Continuous A.val from A.property).comp
      (continuous_const.update (Fin.last n) continuous_id)⟩

-- The recalled Example 5 is in §10.3. In its sum each single
-- increment can be moved to the last slot by one transposition.
theorem diagonalIncrementSum
    (symmetric : ∀ u i j, A.val (u ∘ Equiv.swap i j) = A.val u) (x h : X) :
    (∑ i, A.val (Function.update (fun _ => x) i h)) =
      (n + 1) • (lastArgumentAt A x).val h := by
  have same (i : Fin (n + 1)) :
      A.val (Function.update (fun _ => x) i h) = (lastArgumentAt A x).val h := by
    rw [← symmetric _ i (Fin.last n)]
    apply congrArg A.val
    funext j
    by_cases last : j = Fin.last n
    · simp [last]
    have other : Equiv.swap i (Fin.last n) j ≠ i := by
      simpa only [Equiv.swap_apply_right] using (Equiv.swap i (Fin.last n)).injective.ne last
    simp [Function.update_of_ne last, Function.update_of_ne other]
  simp only [same, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

-- Compose A with the continuous linear diagonal x ↦ (x,...,x).
-- Its differential sends h to (h,...,h), so the preceding sum
-- gives the value and then the linear operator itself.
theorem example_10_5_1
    (symmetric : ∀ u i j, A.val (u ∘ Equiv.swap i j) = A.val u) (x : X) :
    ∃ d : definition_10_3_1 Set.univ (fun t : X => A.val (fun _ => t)) x K,
      (∀ h, (differentialAt d).val h = (n + 1) • (lastArgumentAt A x).val h) ∧
      differentialAt d = (n + 1) • lastArgumentAt A x := by
  let identity : continuousLinearSubspace K X X := ⟨LinearMap.id, continuous_id⟩
  let diagonal := tupleOfLinearMaps (Y := fun _ : Fin (n + 1) => X) ∞ (fun _ => identity)
  obtain ⟨first, linearPart⟩ := example_10_3_2 diagonal x
  obtain ⟨second, increment⟩ := example_10_3_5 A (diagonal.val x)
  have maps : Set.MapsTo diagonal.val Set.univ Set.univ := fun _ _ => Set.mem_univ _
  obtain ⟨d, chain⟩ := p080_l10 isOpen_univ isOpen_univ maps (Set.mem_univ x) first second
  rw [linearPart] at chain
  have value (h : X) : (differentialAt d).val h = (n + 1) • (lastArgumentAt A x).val h := by
    rw [chain]
    exact (increment (diagonal.val h)).trans (diagonalIncrementSum A symmetric x h)
  refine ⟨d, value, Subtype.ext (LinearMap.ext fun h => ?_)⟩
  exact (value h).trans (LinearMap.smul_apply _ _ _).symm

abbrev DerivativeOfSymmetricMultilinearPower := @example_10_5_1

end
end Zorich.MathematicalAnalysis2.Chapter10
