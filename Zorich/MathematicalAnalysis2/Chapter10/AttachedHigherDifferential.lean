import Zorich.MathematicalAnalysis2.Chapter10.HigherDifferentialSymmetry

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open ArgumentSplit

universe u
variable {K : Type*} [RCLike K] {X Y E F : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]
  [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F]

-- PDF 101:11–15. Transfer each argument to the underlying
-- vector space and then transfer the output in the other direction.
def translateMultilinear (source : X ≃ₗᵢ[K] E) (target : Y ≃ₗᵢ[K] F) {n : ℕ}
    (A : p074_l22 K (fun _ : Fin n => X) Y) :
    p074_l22 K (fun _ : Fin n => E) F := by
  refine ⟨target.toLinearEquiv.toLinearMap.compMultilinearMap
    (A.val.compLinearMap (fun _ => source.symm.toLinearEquiv.toLinearMap)), ?_⟩
  have arguments : Continuous (fun v : Fin n → E => fun i => source.symm (v i)) :=
    continuous_pi fun i => source.symm.continuous.comp (continuous_apply i)
  exact target.continuous.comp ((show Continuous A.val from A.property).comp arguments)

-- Every quotient in Definition 3 of §10.2 is unchanged. Each
-- nonzero tuple is the image of a unique nonzero tuple.
def multilinearTranslation (source : X ≃ₗᵢ[K] E) (target : Y ≃ₗᵢ[K] F) (n : ℕ) :
    p074_l22 K (fun _ : Fin n => X) Y ≃ₗᵢ[K] p074_l22 K (fun _ : Fin n => E) F where
  toFun := translateMultilinear source target
  invFun := translateMultilinear source.symm target.symm
  left_inv A := by
    apply Subtype.ext
    apply MultilinearMap.ext
    intro h
    change target.symm (target (A.val (fun i => source.symm (source (h i))))) = _
    simp only [source.symm_apply_apply, target.symm_apply_apply]
  right_inv B := by
    apply Subtype.ext
    apply MultilinearMap.ext
    intro h
    change target (target.symm (B.val (fun i => source (source.symm (h i))))) = _
    simp only [source.apply_symm_apply, target.apply_symm_apply]
  map_add' A B := Subtype.ext (MultilinearMap.ext fun h =>
    target.map_add (A.val (fun i => source.symm (h i))) (B.val (fun i => source.symm (h i))))
  map_smul' c A := Subtype.ext (MultilinearMap.ext fun h =>
    target.map_smul c (A.val (fun i => source.symm (h i))))
  norm_map' A := by
    apply congrArg ENNReal.toReal
    change definition_10_2_3 (translateMultilinear source target A).val = definition_10_2_3 A.val
    unfold definition_10_2_3
    let tuples : (Fin n → X) ≃ (Fin n → E) := Equiv.piCongrRight fun _ => source.toEquiv
    symm
    apply tuples.iSup_congr
    intro h
    change (⨆ (_ : ∀ i, source (h i) ≠ 0),
      ENNReal.ofReal (‖target (A.val (fun i => source.symm (source (h i))))‖ /
        ∏ i, ‖source (h i)‖)) = _
    simp only [source.symm_apply_apply, target.norm_map, source.norm_map,
      map_ne_zero_iff source source.injective]

variable {U : Set X} {f : X → Y} {x : X}

def attachedHigherDifferential (n : ℕ)
    (member : x ∈ (definition_10_5_1 K U f (n + 1)).domain) :
    p074_l22 K (fun _ : Fin (n + 1) => attachedVectors X x) (attachedVectors Y (f x)) :=
  multilinearTranslation (attachVector K X x) (attachVector K Y (f x)) (n + 1)
    (multilinearDifferential n member)

theorem attachedHigherSymmetry (n : ℕ)
    (member : x ∈ (definition_10_5_1 K U f (n + 1)).domain)
    (h : Fin (n + 1) → attachedVectors X x) (i j : Fin (n + 1)) :
    (attachedHigherDifferential n member).val (h ∘ Equiv.swap i j) =
      (attachedHigherDifferential n member).val h :=
  congrArg (attachVector K Y (f x)) (proposition_10_5_1 K n member
    (fun k => (attachVector K X x).symm (h k)) i j)

-- PDF 101:16–17. For real spaces evaluate using (10.67), then
-- attach the resulting vector at the image point.
theorem p101_l11 {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {U : Set X} {f : X → Y} {x : X} (n : ℕ)
    (member : x ∈ (definition_10_5_1 ℝ U f (n + 1)).domain) (h : Fin (n + 1) → X) :
    (attachedHigherDifferential n member).val (fun i => attachVector ℝ X x (h i)) =
      attachVector ℝ Y (f x) (successiveDirections U f (n + 1) h x) := by
  have values := formula_10_67 n h member
  exact congrArg (attachVector ℝ Y (f x)) (values.1.trans values.2)

abbrev HigherDifferentialOnTangentSpaces := @p101_l11

end
end Zorich.MathematicalAnalysis2.Chapter10
