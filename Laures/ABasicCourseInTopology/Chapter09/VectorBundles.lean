import Laures.ABasicCourseInTopology.Chapter09.Atlases
import Laures.ABasicCourseInTopology.Chapter05.Matrices
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Topology.Instances.Matrix

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter05 Module Matrix Set Topology
open scoped Matrix

variable {K : Type*} [RCLike K] {k : ℕ}

def p204_l09 (K : Type*) [RCLike K] (k : ℕ) : MulAction (Mat k K)ˣ (Fin k → K) where
  smul transform vector := transform.val *ᵥ vector
  one_smul vector := Matrix.one_mulVec vector
  mul_smul left right vector := (Matrix.mulVec_mulVec vector left.val right.val).symm
abbrev MatrixActionOnColumns := p204_l09

section LinearCoordinates
variable {B : Type*} [TopologicalSpace B] (V : B → Type*) [∀ base, AddCommGroup (V base)]
  [∀ base, Module K (V base)] [TopologicalSpace (Σ base, V base)]

abbrev FrameField (K : Type*) [RCLike K] (k : ℕ) [∀ base, Module K (V base)] :=
  (base : B) → Basis (Fin k) K (V base)

def readFrame (frame : FrameField V K k) (point : Σ base, V base) :=
  (frame point.1).equivFun point.2

def writeFrame (frame : FrameField V K k) (pair : B × (Fin k → K)) : Σ base, V base :=
  ⟨pair.1,(frame pair.1).equivFun.symm pair.2⟩

def FrameChart (frame : FrameField V K k) (region : Set B) :=
  ContinuousOn (readFrame V frame) (Sigma.fst ⁻¹' region) ∧
    ContinuousOn (writeFrame V frame) (Prod.fst ⁻¹' region)

-- Frames away from a chart's domain are unconstrained choices. The atlas
-- consists of all the linear coordinate systems continuous in both directions.
def definition_9_4_1 (K : Type*) [RCLike K] (k : ℕ) [∀ base, Module K (V base)] :=
  Continuous (Sigma.fst : (Σ base, V base) → B) ∧
    ∀ base : B, ∃ region : Set B, IsOpen region ∧ base ∈ region ∧
      ∃ frame : FrameField V K k, FrameChart V frame region
abbrev FixedRankVectorBundle := @definition_9_4_1

def p205_l17 (K : Type*) [RCLike K] [∀ base, Module K (V base)]
    [∀ base, TopologicalSpace (V base)] :=
  Continuous (Sigma.fst : (Σ base, V base) → B) ∧
    ∀ center : B, ∃ region : Set B, IsOpen region ∧ center ∈ region ∧
      ∃ coordinates : (point : ↥region) → V point.val ≃ₗ[K] V center,
        Continuous (fun point : {v : Σ base, V base // v.1 ∈ region} =>
          coordinates ⟨point.val.1,point.property⟩ point.val.2) ∧
        Continuous (fun pair : ↥region × V center =>
          (⟨pair.1.val,(coordinates pair.1).symm pair.2⟩ : Σ base, V base))
abbrev VariableRankLocalProducts := @p205_l17

def p205_l21 (source target : FrameField V K k) (base : B) :
    (Fin k → K) ≃ₗ[K] (Fin k → K) :=
  (source base).equivFun.symm.trans (target base).equivFun
abbrev LinearCoordinateChange := @p205_l21

lemma columnContinuity (source : FrameField V K k) (region : Set B)
    (chart : FrameChart V source region) (target : FrameField V K k)
    (sections : ∀ index, Continuous (fun base => (⟨base,target base index⟩ : Σ base, V base))) :
    ContinuousOn (fun base => (source base).toMatrix (target base)) region := by
  apply continuousOn_iff_continuous_restrict.mpr
  apply continuous_matrix
  intro row column
  exact (continuous_apply row).comp (chart.1.comp_continuous
    ((sections column).comp continuous_subtype_val) (fun base => base.property))

lemma reverseColumns {Z : Type*} [TopologicalSpace Z] (point : Z → B)
    (source target : FrameField V K k)
    (columns : Continuous fun z => (source (point z)).toMatrix (target (point z))) :
    Continuous fun z => (target (point z)).toMatrix (source (point z)) := by
  apply continuous_iff_continuousAt.mpr
  intro center
  let matrix (z : Z) := (source (point z)).toMatrix (target (point z))
  letI : Invertible (matrix center) := Basis.invertibleToMatrix _ _
  have regular := Matrix.isUnit_iff_isUnit_det.mp (isUnit_of_invertible (matrix center))
  have inverse : ContinuousAt Ring.inverse (matrix center).det := by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ regular.ne_zero
  have formula : (fun z => (target (point z)).toMatrix (source (point z))) =
      (fun z => (matrix z)⁻¹) := by
    funext z
    exact (Matrix.inv_eq_right_inv (Basis.toMatrix_mul_toMatrix_flip _ _)).symm
  rw [formula]
  exact (continuousAt_matrix_inv (matrix center) inverse).comp columns.continuousAt

lemma switchFrame {region : Set B} (source target : FrameField V K k)
    (chart : FrameChart V source region)
    (sections : ∀ index, Continuous (fun base => (⟨base,target base index⟩ : Σ base, V base)))
    (projection : Continuous (Sigma.fst : (Σ base, V base) → B)) :
    FrameChart V target region := by
  have columns := columnContinuity V source region chart target sections
  constructor
  · rw [continuousOn_iff_continuous_restrict]
    let domain := (Sigma.fst : (Σ base, V base) → B) ⁻¹' region
    let point (vector : ↥domain) := vector.val.1
    have inverse := reverseColumns V point source target (columns.comp_continuous
      (projection.comp continuous_subtype_val) (fun vector => vector.property))
    refine (inverse.matrix_mulVec (continuousOn_iff_continuous_restrict.mp chart.1)).congr ?_
    exact fun vector => Basis.toMatrix_mulVec_repr _ _ vector.val.2
  · rw [continuousOn_iff_continuous_restrict]
    let domain := (Prod.fst : B × (Fin k → K) → B) ⁻¹' region
    have transform := (columns.comp_continuous (continuous_subtype_val.fst :
      Continuous (fun pair : ↥domain => pair.val.1)) (fun pair => pair.property)).matrix_mulVec
        continuous_subtype_val.snd
    refine (chart.2.comp_continuous (continuous_subtype_val.fst.prodMk transform)
      (fun pair => pair.property)).congr ?_
    intro pair
    obtain ⟨⟨base,coordinates⟩,member⟩ := pair
    change writeFrame V source (base,(source base).toMatrix (target base) *ᵥ coordinates) =
      writeFrame V target (base,coordinates)
    obtain ⟨vector,rfl⟩ := (target base).equivFun.surjective coordinates
    have changeOfBasis : (source base).toMatrix (target base) *ᵥ (target base).equivFun vector =
        (source base).equivFun vector := Basis.toMatrix_mulVec_repr _ _ _
    simp [changeOfBasis,writeFrame]

theorem exercise_9_4_159 (bundle : FixedRankVectorBundle V K k) :
    (∃ frame : FrameField V K k, FrameChart V frame univ) ↔
    ∃ frame : FrameField V K k, ∀ index, Continuous
      (fun base => (⟨base,frame base index⟩ : Σ base, V base)) := by
  constructor
  · rintro ⟨frame,chart⟩
    refine ⟨frame,fun index => ?_⟩
    let unit : Fin k → K := Pi.single index 1
    refine (chart.2.comp_continuous (continuous_id.prodMk (continuous_const (y := unit)))
      (fun _ => mem_univ _)).congr ?_
    intro base
    change writeFrame V frame (base,unit) = _
    simp [writeFrame,unit,Basis.equivFun_symm_apply]
  · rintro ⟨frame,sections⟩
    refine ⟨frame,continuousOn_of_forall_continuousAt ?_,continuousOn_of_forall_continuousAt ?_⟩
    · intro point _
      obtain ⟨region,openRegion,member,source,chart⟩ := bundle.2 point.1
      exact (switchFrame V source frame chart sections bundle.1).1.continuousAt
        ((openRegion.preimage bundle.1).mem_nhds member)
    · intro pair _
      obtain ⟨region,openRegion,member,source,chart⟩ := bundle.2 pair.1
      exact (switchFrame V source frame chart sections bundle.1).2.continuousAt
        ((openRegion.preimage continuous_fst).mem_nhds member)
abbrev TrivialExactlyWhenFramed := @exercise_9_4_159

def p205_l34 (K : Type*) [RCLike K] (k : ℕ) [∀ base, Module K (V base)] :=
  ∃ charts : Set (Set B × FrameField V K k),
    (∀ base, ∃ chart ∈ charts, base ∈ chart.1) ∧
    (∀ chart ∈ charts, IsOpen chart.1 ∧ FrameChart V chart.2 chart.1) ∧
    Continuous (Sigma.fst : (Σ base, V base) → B) ∧
    ∀ left ∈ charts, ∀ right ∈ charts, ∀ base ∈ left.1 ∩ right.1,
      ∀ᶠ nearby in 𝓝 base, (left.2 nearby).toMatrix (right.2 nearby) =
        (left.2 base).toMatrix (right.2 base)
abbrev FlatAtlasExists := @p205_l34

theorem p205_l37 (flat : FlatAtlasExists V K k) : FixedRankVectorBundle V K k := by
  obtain ⟨_,cover,valid,continuousProjection,_⟩ := flat
  refine ⟨continuousProjection,fun base => ?_⟩
  obtain ⟨chart,member,inside⟩ := cover base
  exact ⟨chart.1,(valid chart member).1,inside,chart.2,(valid chart member).2⟩
abbrev ForgetFlatStructure := @p205_l37

end LinearCoordinates
end Laures.ABasicCourseInTopology.Chapter09
