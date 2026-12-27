import Zorich.MathematicalAnalysis2.Chapter10.SymmetricMultilinearPower
import Zorich.MathematicalAnalysis2.Chapter10.HigherDifferentialSymmetry

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open ArgumentSplit DifferentialTarget

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  {r : ℕ}

-- PDF 103:26–29. In the derivative of the diagonal power, group
-- the last input separately by Proposition 4 of §10.2. Its value
-- is a continuous linear operator in that input.
def freeLastSlot (A : p074_l22 K (fun _ : Fin (r + 1) => X) Y) :
    p074_l22 K (fun _ : Fin r => X) (continuousLinearSubspace K X Y) := by
  let grouped := groupArguments (m := r) (k := 1) (fun _ => X) A
  let operator := (firstDifferentialInput K X Y).symm
  exact ⟨operator.toLinearEquiv.toLinearMap.compMultilinearMap grouped.val,
    operator.continuous.comp grouped.property⟩

theorem freeLastSlot_apply (A : p074_l22 K (fun _ : Fin (r + 1) => X) Y)
    (v : Fin r → X) (h : X) :
    ((freeLastSlot A).val v).val h = A.val (Fin.snoc v h) := by
  change A.val (ArgumentSplit.join (m := r) (k := 1) (fun _ => X) v (fun _ => h)) = _
  apply congrArg A.val
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    exact Fin.addCases_right (0 : Fin 1)
  rw [Fin.snoc_castSucc]
  exact Fin.addCases_left j

-- Repeated entries x occupy the initial slots. The new operator
-- is exactly the linear part in the example of §10.5.4.
theorem freeLastSlot_diagonal (A : p074_l22 K (fun _ : Fin (r + 1) => X) Y) (x : X) :
    (freeLastSlot A).val (fun _ => x) = lastArgumentAt A x := by
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  rw [freeLastSlot_apply]
  apply congrArg A.val
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last, Function.update_self]
  rw [Fin.snoc_castSucc, Function.update_of_ne (Fin.castSucc_ne_last j)]

-- There are r+1 equal terms in the first differential. Keeping
-- that factor in the new multilinear map lets us repeat the step.
def powerStep (A : p074_l22 K (fun _ : Fin (r + 1) => X) Y) :
    p074_l22 K (fun _ : Fin r => X) (continuousLinearSubspace K X Y) :=
  (r + 1) • freeLastSlot A

theorem powerStep_apply (A : p074_l22 K (fun _ : Fin (r + 1) => X) Y)
    (v : Fin r → X) (h : X) :
    ((powerStep A).val v).val h = (r + 1) • A.val (Fin.snoc v h) := by
  rw [← freeLastSlot_apply]
  change (((r + 1) • (freeLastSlot A).val) v).val h = _
  rw [smul_apply]
  exact LinearMap.smul_apply _ _ _

theorem powerStep_symmetric (A : p074_l22 K (fun _ : Fin (r + 1) => X) Y)
    (symmetric : ∀ v i j, A.val (v ∘ Equiv.swap i j) = A.val v)
    (v : Fin r → X) (i j : Fin r) :
    (powerStep A).val (v ∘ Equiv.swap i j) = (powerStep A).val v := by
  apply Subtype.ext
  apply LinearMap.ext
  intro h
  rw [powerStep_apply, powerStep_apply]
  have exchange : Fin.snoc (v ∘ Equiv.swap i j) h =
      Fin.snoc v h ∘ Equiv.swap i.castSucc j.castSucc := by
    funext k
    refine Fin.lastCases ?_ (fun l => ?_) k
    · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne
        (Fin.castSucc_ne_last i).symm (Fin.castSucc_ne_last j).symm, Fin.snoc_last,
        Fin.snoc_last]
    simp only [Function.comp_apply, Fin.snoc_castSucc, Equiv.swap_apply_def, Fin.castSucc_inj]
    split_ifs <;> simp only [Fin.snoc_castSucc]
  rw [exchange, symmetric]

theorem powerStep_derivative (A : p074_l22 K (fun _ : Fin (r + 1) => X) Y)
    (symmetric : ∀ v i j, A.val (v ∘ Equiv.swap i j) = A.val v) (x : X) :
    definition_10_3_2 Set.univ (fun z => A.val (fun _ => z)) x
      ((powerStep A).val (fun _ => x)) := by
  obtain ⟨d, _, formula⟩ := example_10_5_1 A symmetric x
  have derivative := differentialAt_spec d
  rw [formula, ← freeLastSlot_diagonal, ← smul_apply] at derivative
  exact derivative

end
end Zorich.MathematicalAnalysis2.Chapter10
