import Laures.ABasicCourseInTopology.Chapter08.Doubles
import Laures.ABasicCourseInTopology.Chapter05.Grassmann
import Laures.ABasicCourseInTopology.Chapter09.VectorBundles

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter05 Chapter08 Set Topology Submodule
open scoped InnerProductSpace

abbrev example_9_4_2_sphere (n : ℕ) :=
  {point : ↥(UnitSphere n) × Rn (n+1) // ⟪point.1.val,point.2⟫_ℝ = 0}
abbrev SphereTangent := example_9_4_2_sphere

variable {n : ℕ}
abbrev foot (point : SphereTangent n) := point.val.1

def p204_l23 (base : UnitSphere n) :
    {point : SphereTangent n // foot point = base} ≃ₜ ↥((ℝ ∙ base.val)ᗮ) where
  toFun point := ⟨point.val.val.2,mem_orthogonal_singleton_iff_inner_right.mpr
    (by
      rcases point with ⟨tangent,rfl⟩
      exact tangent.property)⟩
  invFun vector := ⟨⟨(base,vector.val),mem_orthogonal_singleton_iff_inner_right.mp vector.property⟩,rfl⟩
  left_inv point := Subtype.ext (Subtype.ext (Prod.ext point.property.symm rfl))
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
abbrev TangentFiberIsPerpendicular := @p204_l23

def p204_l27 (base : UnitSphere n) : Rn (n+1) →ₗ[ℝ] Rn (n+1) where
  toFun vector := vector - ⟪base.val,vector⟫_ℝ • base.val
  map_add' left right := by rw [inner_add_right,add_smul]; abel
  map_smul' scalar vector := by rw [real_inner_smul_right,mul_smul,smul_sub]; rfl
abbrev TangentProjection := @p204_l27

lemma projectedPerpendicular (base : UnitSphere n) (vector : Rn (n+1)) :
    ⟪base.val,TangentProjection base vector⟫_ℝ = 0 := by
  change ⟪base.val,vector - ⟪base.val,vector⟫_ℝ • base.val⟫_ℝ = 0
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    show ‖base.val‖ = 1 from base.property]
  ring

variable (pivot : Fin (n+1))

def insertZero (coordinates : Fin n → ℝ) : Rn (n+1) :=
  WithLp.toLp 2 (pivot.insertNth (α := fun _ => ℝ) 0 coordinates)

@[simp] lemma zeroAtPivot (coordinates : Fin n → ℝ) : insertZero pivot coordinates pivot = 0 := by
  simp [insertZero]

lemma coordinateAwayFromPivot (coordinates : Fin n → ℝ) (index : Fin n) :
    insertZero pivot coordinates (pivot.succAbove index) = coordinates index := by
  simp [insertZero]

lemma deleteInsert (vector : Rn (n+1)) (zero : vector pivot = 0) :
    insertZero pivot (fun index => vector (pivot.succAbove index)) = vector := by
  ext index : 1
  cases index using Fin.succAboveCases pivot with
  | x => exact (zeroAtPivot pivot _).trans zero.symm
  | p index => exact coordinateAwayFromPivot pivot (fun i => vector (pivot.succAbove i)) index

def flatten (base : UnitSphere n) (vector : Rn (n+1)) :=
  vector - (vector pivot / base.val pivot) • base.val

lemma unflatten (base : UnitSphere n) (nonzero : base.val pivot ≠ 0)
    (vector : Rn (n+1)) (perpendicular : ⟪base.val,vector⟫_ℝ = 0) :
    TangentProjection base (insertZero pivot
      (fun index => flatten pivot base vector (pivot.succAbove index))) = vector := by
  have zero : flatten pivot base vector pivot = 0 := by
    change vector pivot - vector pivot / base.val pivot * base.val pivot = 0
    rw [div_mul_cancel₀ _ nonzero,sub_self]
  rw [deleteInsert pivot _ zero]
  have annihilates : TangentProjection base base.val = 0 := by
    change base.val - ⟪base.val,base.val⟫_ℝ • base.val = 0
    simp [real_inner_self_eq_norm_sq,show ‖base.val‖ = 1 from base.property]
  rw [flatten,map_sub,map_smul,annihilates,smul_zero,sub_zero]
  change vector - ⟪base.val,vector⟫_ℝ • base.val = vector
  rw [perpendicular,zero_smul,sub_zero]

lemma flattenProjection (base : UnitSphere n) (nonzero : base.val pivot ≠ 0)
    (coordinates : Fin n → ℝ) :
    flatten pivot base (TangentProjection base (insertZero pivot coordinates)) =
      insertZero pivot coordinates := by
  let vector := insertZero pivot coordinates
  let coefficient := ⟪base.val,vector⟫_ℝ
  have ratio : TangentProjection base vector pivot / base.val pivot = -coefficient := by
    change (vector pivot - coefficient * base.val pivot) / base.val pivot = -coefficient
    rw [show vector pivot = 0 from zeroAtPivot _ _,zero_sub,neg_div,mul_div_cancel_right₀ _ nonzero]
  change TangentProjection base vector - (TangentProjection base vector pivot / base.val pivot) •
    base.val = vector
  rw [ratio,neg_smul]
  change vector - coefficient • base.val - -(coefficient • base.val) = vector
  abel

def spherePatchChart (region : Set ↥(UnitSphere n))
    (nonzero : ∀ base ∈ region, base.val pivot ≠ 0) :
    ↥(foot ⁻¹' region) ≃ₜ ↥region × (Fin n → ℝ) where
  toFun point := (⟨foot point.val,point.property⟩,
    fun index => flatten pivot (foot point.val) point.val.val.2 (pivot.succAbove index))
  invFun pair := ⟨⟨(pair.1.val,TangentProjection pair.1.val (insertZero pivot pair.2)),
    projectedPerpendicular _ _⟩,pair.1.property⟩
  left_inv point := Subtype.ext (Subtype.ext (Prod.ext rfl
    (unflatten pivot _ (nonzero _ point.property) _ point.val.property)))
  right_inv pair := by
    refine Prod.ext rfl (funext fun index => ?_)
    change flatten pivot pair.1.val (TangentProjection pair.1.val (insertZero pivot pair.2))
      (pivot.succAbove index) = pair.2 index
    rw [flattenProjection pivot _ (nonzero _ pair.1.property)]
    exact coordinateAwayFromPivot pivot pair.2 index
  continuous_toFun := by
    have avoidsZero : ∀ point : ↥(foot ⁻¹' region), (foot point.val).val pivot ≠ 0 :=
      fun point => nonzero _ point.property
    unfold flatten
    fun_prop (disch := exact avoidsZero _)
  continuous_invFun := by
    have insertion : Continuous (insertZero pivot) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin (n+1) => ℝ)).comp
        (f := fun coordinates : Fin n → ℝ => pivot.insertNth (α := fun _ => ℝ) 0 coordinates) ?_
      apply continuous_pi
      intro index
      cases index using Fin.succAboveCases pivot with
      | x => simp only [Fin.insertNth_apply_same]; exact continuous_const
      | p index => simp only [Fin.insertNth_apply_succAbove]; exact continuous_apply index
    simp only [TangentProjection,p204_l27,LinearMap.coe_mk,AddHom.coe_mk]
    fun_prop

def example_9_4_2_chart :=
  spherePatchChart pivot {base | base.val pivot ≠ 0} (fun _ member => member)
abbrev NonzeroComponentTangentChart := @example_9_4_2_chart

def tangentCoordinates (base : UnitSphere n) (nonzero : base.val pivot ≠ 0) :
    (Fin n → ℝ) ≃ₗ[ℝ] ↥((ℝ ∙ base.val)ᗮ) where
  toFun coordinates := ⟨TangentProjection base (insertZero pivot coordinates),
    mem_orthogonal_singleton_iff_inner_right.mpr (projectedPerpendicular _ _)⟩
  invFun vector index := flatten pivot base vector.val (pivot.succAbove index)
  left_inv coordinates := by
    funext index
    change flatten pivot base (TangentProjection base (insertZero pivot coordinates))
      (pivot.succAbove index) = coordinates index
    rw [flattenProjection pivot base nonzero]
    exact coordinateAwayFromPivot pivot coordinates index
  right_inv vector := Subtype.ext (unflatten pivot base nonzero vector.val
    (mem_orthogonal_singleton_iff_inner_right.mp vector.property))
  map_add' left right := by
    apply Subtype.ext
    change TangentProjection base (insertZero pivot (left + right)) =
      TangentProjection base (insertZero pivot left) + TangentProjection base (insertZero pivot right)
    rw [← map_add]
    apply congrArg (TangentProjection base)
    ext index : 1
    cases index using Fin.succAboveCases pivot with
    | x => simp
    | p index => simp [insertZero]
  map_smul' scalar coordinates := by
    apply Subtype.ext
    change TangentProjection base (insertZero pivot (scalar • coordinates)) =
      scalar • TangentProjection base (insertZero pivot coordinates)
    rw [← map_smul]
    apply congrArg (TangentProjection base)
    ext index : 1
    cases index using Fin.succAboveCases pivot with
    | x => simp
    | p index => simp [insertZero]

def p204_l28 (base : UnitSphere n) (nonzero : base.val pivot ≠ 0) :
    Module.Basis (Fin n) ℝ ↥((ℝ ∙ base.val)ᗮ) :=
  (Pi.basisFun ℝ (Fin n)).map (tangentCoordinates pivot base nonzero)
abbrev ProjectedTangentBasis := @p204_l28

theorem p204_l24 (base : UnitSphere n) : ∃ index, base.val index ≠ 0 := by
  by_contra! zero
  have vanishes : base.val = 0 := by ext index : 1; exact zero index
  exact one_ne_zero ((show ‖base.val‖ = 1 from base.property).symm.trans (by rw [vanishes,norm_zero]))
abbrev CoordinatePatchesCoverSphere := @p204_l24

-- The vectors lie in dimension `n`, not `k`, because of Errata Laures-029.
abbrev example_9_4_2_tautological_corrected (n k : ℕ) :=
  {pair : Planes ℝ n k × Rn n // pair.2 ∈ pair.1.val}
abbrev TautologicalTotal := example_9_4_2_tautological_corrected

def p204_l31 {k : ℕ} (plane : Planes ℝ n k) :
    {point : TautologicalTotal n k // point.val.1 = plane} ≃ₜ ↥plane.val where
  toFun point := ⟨point.val.val.2,by
    rcases point with ⟨vector,rfl⟩
    exact vector.property⟩
  invFun vector := ⟨⟨(plane,vector.val),vector.property⟩,rfl⟩
  left_inv point := Subtype.ext (Subtype.ext (Prod.ext point.property.symm rfl))
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
abbrev TautologicalFiber := @p204_l31

end Laures.ABasicCourseInTopology.Chapter09
