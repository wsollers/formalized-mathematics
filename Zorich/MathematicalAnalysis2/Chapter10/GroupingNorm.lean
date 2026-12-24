import Zorich.MathematicalAnalysis2.Chapter10.TransformationCurrying
import Mathlib.Analysis.Normed.Operator.LinearIsometry

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open scoped ENNReal
open ArgumentSplit

variable {K : Type*} [RCLike K] {m k : ℕ} (X : Fin (m + k) → Type*) {Y : Type*}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y]

-- Expand the inner norm for one fixed first group. Moving the
-- positive denominator through the supremum gives the joint ratio.
private theorem expandInnerNorm
    (B : multilinearTransformations K (First X) (p074_l22 K (Last X) Y))
    (x : ∀ i, First X i) (hx : ∀ i, x i ≠ 0) :
    ENNReal.ofReal (‖B x‖ / ∏ i, ‖x i‖) =
      ⨆ (y : ∀ j, Last X j) (_ : ∀ j, y j ≠ 0),
        ENNReal.ofReal (‖(B x).val y‖ / ((∏ i, ‖x i‖) * (∏ j, ‖y j‖))) := by
  have positive : 0 < ∏ i, ‖x i‖ := Finset.prod_pos fun i _ => norm_pos_iff.mpr (hx i)
  have finite : ENNReal.ofReal ‖B x‖ = definition_10_2_3 (B x).val :=
    ENNReal.ofReal_toReal (continuousNormFinite (B x)).ne
  rw [ENNReal.ofReal_div_of_pos positive, finite]
  unfold definition_10_2_3
  simp_rw [ENNReal.iSup_div]
  apply iSup_congr
  intro y
  apply iSup_congr
  intro _
  rw [← ENNReal.ofReal_div_of_pos positive, div_div, mul_comm (∏ j, ‖y j‖)]

-- PDF 76:26–59. Taking both suprema amounts to running through
-- all tuples with nonzero entries, once in each direction.
theorem groupingNorm (B : multilinearTransformations K (First X) (p074_l22 K (Last X) Y)) :
    definition_10_2_3 B = definition_10_2_3 (ungroupRaw X B) := by
  have split (z : ∀ i, X i) :
      (∏ i, ‖z i‖) = (∏ i, ‖first X z i‖) * (∏ j, ‖last X z j‖) :=
    Fin.prod_univ_add (fun i => ‖z i‖)
  unfold definition_10_2_3
  apply le_antisymm
  · apply iSup₂_le
    intro x hx
    rw [expandInnerNorm X B x hx]
    apply iSup₂_le
    intro y hy
    have all : ∀ i, join X x y i ≠ 0 := by
      intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simp only [join, Fin.addCases_left]
        exact hx j
      simp only [join, Fin.addCases_right]
      exact hy j
    refine le_iSup₂_of_le (join X x y) all ?_
    rw [split]
    change _ ≤ ENNReal.ofReal (‖formula_10_30 X B (join X x y)‖ / _)
    simp only [formula_10_30, first_join, last_join, le_refl]
  apply iSup₂_le
  intro z hz
  have hx : ∀ i, first X z i ≠ 0 := fun i => hz (i.castAdd k)
  refine le_iSup₂_of_le (first X z) hx ?_
  rw [expandInnerNorm X B _ hx, split]
  exact le_iSup₂_of_le (last X z) (fun j => hz (j.natAdd m)) le_rfl

-- By Proposition 1 the same calculation proves that continuity
-- is preserved in both directions.
private theorem continuousIffUngroup
    (B : multilinearTransformations K (First X) (p074_l22 K (Last X) Y)) :
    Continuous B ↔ Continuous (ungroupRaw X B) := by
  calc
    Continuous B ↔ definition_10_2_3 B < ∞ := (proposition_10_2_1 B).out 2 0
    _ ↔ definition_10_2_3 (ungroupRaw X B) < ∞ := by rw [groupingNorm X B]
    _ ↔ Continuous (ungroupRaw X B) := (proposition_10_2_1 (ungroupRaw X B)).out 0 2

def ungroup (B : p074_l22 K (First X) (p074_l22 K (Last X) Y)) : p074_l22 K X Y :=
  ⟨ungroupRaw X B.val, (continuousIffUngroup X B.val).mp B.property⟩

private theorem ungroup_group_raw (A : p074_l22 K X Y) :
    ungroupRaw X (groupArgumentsRaw X A) = A.val := by
  apply MultilinearMap.ext
  intro z
  change A.val (join X (first X z) (last X z)) = _
  rw [join_parts]

def groupArguments (A : p074_l22 K X Y) :
    p074_l22 K (First X) (p074_l22 K (Last X) Y) :=
  ⟨groupArgumentsRaw X A, (continuousIffUngroup X _).mpr (by
    rw [ungroup_group_raw]
    exact A.property)⟩

-- Proposition 4. The two inverse identities and linearity are
-- the verification left to the reader on PDF 76:60–62.
def proposition_10_2_4 :
    p074_l22 K (First X) (p074_l22 K (Last X) Y) ≃ₗᵢ[K] p074_l22 K X Y where
  toFun := ungroup X
  invFun := groupArguments X
  left_inv B := by
    apply Subtype.ext
    apply MultilinearMap.ext
    intro x
    apply Subtype.ext
    apply MultilinearMap.ext
    intro y
    change (B.val (first X (join X x y))).val (last X (join X x y)) = _
    rw [first_join, last_join]
  right_inv A := Subtype.ext (ungroup_group_raw X A)
  map_add' _ _ := Subtype.ext (MultilinearMap.ext fun _ => rfl)
  map_smul' _ _ := Subtype.ext (MultilinearMap.ext fun _ => rfl)
  norm_map' B := congrArg ENNReal.toReal (groupingNorm X B.val).symm

abbrev GroupingLinearIsometry := @proposition_10_2_4

end
end Zorich.MathematicalAnalysis2.Chapter10
