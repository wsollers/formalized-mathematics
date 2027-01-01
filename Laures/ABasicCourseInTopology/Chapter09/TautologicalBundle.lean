import Laures.ABasicCourseInTopology.Chapter09.FrameBundle
import Laures.ABasicCourseInTopology.Chapter09.SphereTangents

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter05 Module Submodule Set Topology Bundle InnerProductSpace
open scoped InnerProductSpace Classical

variable {n k : ℕ}

-- The standard representation of the orthogonal group.
@[reducible] def rotateCoordinates (k : ℕ) : MulAction (Rigid ℝ k) (Coord ℝ k) where
  smul g vector := g vector
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] frameTurns continuousTurns rotateCoordinates

lemma continuousRotation : ContinuousSMul (Rigid ℝ k) (Coord ℝ k) := ⟨continuousRigid⟩
attribute [local instance] continuousRotation

lemma combineFrame (frame : Frame ℝ n k) (coordinates : Coord ℝ k) :
    (frameIso frame coordinates : Coord ℝ n) = ∑ i, coordinates i • frame.val i := by
  have expand := congrArg (frameSpan frame).val.subtype
    (congrArg (frameIso frame) ((axes ℝ k).sum_repr coordinates))
  simpa only [map_sum,map_smul,Submodule.subtype_apply,Submodule.coe_sum,Submodule.coe_smul,
    frameIso_apply,EuclideanSpace.basisFun_repr] using expand.symm

def frameCoordinates (frame : Frame ℝ n k) (vector : Coord ℝ n) : Coord ℝ k :=
  WithLp.toLp 2 fun i => ⟪frame.val i,vector⟫_ℝ

lemma coordinatesCombine (frame : Frame ℝ n k) (coordinates : Coord ℝ k) :
    frameCoordinates frame (frameIso frame coordinates) = coordinates := by
  ext i : 1
  change ⟪frame.val i,(frameIso frame coordinates : Coord ℝ n)⟫_ℝ = coordinates i
  rw [combineFrame]
  exact frame.property.inner_right_fintype _ i

lemma combineCoordinates (frame : Frame ℝ n k) (vector : Coord ℝ n)
    (inside : vector ∈ (frameSpan frame).val) :
    (frameIso frame (frameCoordinates frame vector) : Coord ℝ n) = vector := by
  obtain ⟨coordinates,same⟩ := (frameIso frame).surjective ⟨vector,inside⟩
  have same : (frameIso frame coordinates : Coord ℝ n) = vector := congrArg Subtype.val same
  rw [← same,coordinatesCombine]

lemma combineReframed (frame : Frame ℝ n k) (A : Rigid ℝ k) (coordinates : Coord ℝ k) :
    (frameIso (reframe frame A) coordinates : Coord ℝ n) = frameIso frame (A coordinates) := by
  have expand := congrArg (frameSpan frame).val.subtype (congrArg (fun vector => frameIso frame (A vector))
    ((axes ℝ k).sum_repr coordinates))
  rw [combineFrame]
  simp only [map_sum,map_smul,Submodule.subtype_apply,EuclideanSpace.basisFun_repr] at expand
  exact expand

abbrev planeBelow (point : TautologicalTotal n k) : Planes ℝ n k := point.val.1

def combine (pair : Frame ℝ n k × Coord ℝ k) : TautologicalTotal n k :=
  ⟨(frameSpan pair.1,frameIso pair.1 pair.2),(frameIso pair.1 pair.2).property⟩

lemma continuousCombine : Continuous (combine (n := n) (k := k)) := by
  apply Continuous.subtype_mk
  refine (p101_l04.continuous.comp continuous_fst).prodMk ?_
  simp only [combineFrame]
  exact continuous_finsetSum _ fun i _ =>
    ((PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) i).comp continuous_snd).smul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))

def combineOrbit : AssociatedSpace (Rigid ℝ k) (Frame ℝ n k) (Coord ℝ k) → TautologicalTotal n k :=
  Quotient.lift combine (by
    rintro _ ⟨frame,coordinates⟩ ⟨g,rfl⟩
    apply Subtype.ext
    refine Prod.ext (turnOver g frame) ?_
    change (frameIso (reframe frame g⁻¹) (g coordinates) : Coord ℝ n) = frameIso frame coordinates
    rw [combineReframed]
    exact congrArg (fun vector => (frameIso frame vector : Coord ℝ n)) (inv_smul_smul g coordinates))

lemma combineOrbitBijective : Function.Bijective (combineOrbit (n := n) (k := k)) := by
  constructor
  · rintro ⟨frame,coordinates⟩ ⟨other,values⟩ same
    have planes : frameSpan frame = frameSpan other := congrArg (fun point => point.val.1) same
    have vectors : (frameIso frame coordinates : Coord ℝ n) = frameIso other values :=
      congrArg (fun point => point.val.2) same
    refine Quotient.sound ⟨(frameDifference other frame)⁻¹,?_⟩
    have turned : reframe other (frameDifference other frame) = frame := reframeDifference _ _ planes
    refine Prod.ext ?_ ?_
    · change reframe other (_)⁻¹⁻¹ = frame
      rw [inv_inv,turned]
    · change (frameDifference other frame)⁻¹ values = coordinates
      apply (frameIso frame).injective
      apply Subtype.ext
      have moved := combineReframed other (frameDifference other frame)
        ((frameDifference other frame)⁻¹ values)
      rw [turned] at moved
      rw [vectors,moved]
      exact congrArg (fun vector => (frameIso other vector : Coord ℝ n))
        (smul_inv_smul (frameDifference other frame) values)
  · rintro ⟨⟨plane,vector⟩,inside⟩
    obtain ⟨frame,rfl⟩ := p100_l32 plane
    refine ⟨project _ (frame,frameCoordinates frame vector),Subtype.ext (Prod.ext rfl ?_)⟩
    exact combineCoordinates frame vector inside

def splitOrbit : AssociatedSpace (Rigid ℝ k) (Frame ℝ n k) (Coord ℝ k) ≃ TautologicalTotal n k :=
  Equiv.ofBijective combineOrbit combineOrbitBijective

lemma continuousSplit : Continuous (splitOrbit (n := n) (k := k)).symm := by
  rw [continuous_iff_continuousAt]
  intro point
  obtain ⟨reference,same⟩ := p100_l32 (planeBelow point)
  let region : Set (TautologicalTotal n k) := planeBelow ⁻¹' patch (frameSpan reference)
  have below : Continuous (planeBelow (n := n) (k := k)) := continuous_subtype_val.fst
  have neighborhood : region ∈ 𝓝 point := ((p198_l04_open (frameSpan reference)).preimage below).mem_nhds
    (by
      change Disjoint (planeBelow point).val (frameSpan reference).valᗮ
      rw [← same]
      exact Submodule.orthogonal_disjoint _)
  let moving (point : TautologicalTotal n k) := planeFrame reference (planeBelow point)
  have continuousMoving : ContinuousOn moving region :=
    (continuousPlaneFrame reference).comp below.continuousOn fun _ inside => inside
  have reading : ContinuousOn (fun point : TautologicalTotal n k =>
      (moving point,frameCoordinates (moving point) point.val.2)) region := by
    refine continuousMoving.prodMk ((PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp_continuousOn
      (continuousOn_pi.mpr fun i => ?_))
    exact (((continuous_apply i).comp continuous_subtype_val).comp_continuousOn continuousMoving).inner
      (𝕜 := ℝ) continuous_subtype_val.snd.continuousOn
  refine (((p096_l26 _).continuous.comp_continuousOn reading).congr fun point inside => ?_).continuousAt
    neighborhood
  rw [Equiv.symm_apply_eq]
  have above := planeFrameSpans reference _ inside
  refine Subtype.ext (Prod.ext above.symm (combineCoordinates _ _ ?_).symm)
  rw [above]
  exact point.property

def p204_l32_model (bundle : Principal (Rigid ℝ k) (frameSpan (K := ℝ) (n := n) (k := k))) :
    AssociatedPresentation (F := Coord ℝ k) bundle (planeBelow (n := n) (k := k)) :=
  ⟨{ toEquiv := splitOrbit
     continuous_toFun := (p096_l26 _).continuous_iff.mpr continuousCombine
     continuous_invFun := continuousSplit },by rintro ⟨pair⟩; rfl⟩
abbrev TautologicalAsAssociated := @p204_l32_model

theorem p204_l32 : ∃ bundle : Principal (Rigid ℝ k) (frameSpan (K := ℝ) (n := n) (k := k)),
    (∃ model : AssociatedPresentation (F := Coord ℝ k) bundle (planeBelow (n := n) (k := k)),
      ∀ frame coordinates, (model.val (project (Rigid ℝ k) (frame,coordinates))).val =
        (frameSpan frame,(frameIso frame coordinates : Coord ℝ n))) ∧
    LocallyTrivial (Coord ℝ k) (planeBelow (n := n) (k := k)) := by
  let bundle := (example_9_2_3_frames (n := n) (k := k)).1
  let model := TautologicalAsAssociated bundle
  refine ⟨bundle,⟨model,fun _ _ => rfl⟩,?_⟩
  intro plane
  obtain ⟨chart,inside⟩ := (p199_l16 (F := Coord ℝ k) bundle) plane
  have same : AssociatedProjection bundle (Coord ℝ k) ∘ model.val.symm = planeBelow := by
    funext point
    obtain ⟨orbit,rfl⟩ := model.val.surjective point
    change AssociatedProjection bundle (Coord ℝ k) (model.val.symm (model.val orbit)) = _
    rw [model.val.symm_apply_apply]
    exact (model.property orbit).symm
  rw [← same]
  exact ⟨chart.compHomeomorph model.val.symm,inside⟩
abbrev TautologicalIsAssociated := @p204_l32

end Laures.ABasicCourseInTopology.Chapter09
