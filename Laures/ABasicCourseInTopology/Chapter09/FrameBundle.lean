import Laures.ABasicCourseInTopology.Chapter09.LinearExamples
import Laures.ABasicCourseInTopology.Chapter09.Associated
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter05 Module Submodule Set Topology Bundle InnerProductSpace
open scoped InnerProductSpace Classical

variable {n k : ℕ}

section Sections
variable {G X B : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [TopologicalSpace B] [MulAction G X] [ContinuousSMul G X] {p : X → B}

-- A continuous section over an open set, with a continuous label telling
-- how to move it to a given point, is a chart.
def sectionChart (continuousP : Continuous p) (over : ∀ (g : G) point, p (g • point) = p point)
    (cancel : ∀ (g h : G) (point : X), g • point = h • point → g = h)
    (region : Set B) (openRegion : IsOpen region) (origin : B → X)
    (continuousOrigin : ContinuousOn origin region) (above : ∀ base ∈ region, p (origin base) = base)
    (label : X → G) (continuousLabel : ContinuousOn label (p ⁻¹' region))
    (moves : ∀ point, p point ∈ region → (label point)⁻¹ • origin (p point) = point) :
    Trivialization G p where
  baseSet := region
  open_baseSet := openRegion
  source := p ⁻¹' region
  target := region ×ˢ univ
  source_eq := rfl
  target_eq := rfl
  toFun point := (p point,label point)
  invFun pair := pair.2⁻¹ • origin pair.1
  proj_toFun _ _ := rfl
  open_source := openRegion.preimage continuousP
  open_target := openRegion.prod isOpen_univ
  map_source' _ inside := ⟨inside,trivial⟩
  map_target' pair inside := by
    change p (pair.2⁻¹ • origin pair.1) ∈ region
    rw [over,above _ inside.1]
    exact inside.1
  left_inv' point inside := moves point inside
  right_inv' := by
    rintro ⟨base,g⟩ ⟨inside,_⟩
    have same : p (g⁻¹ • origin base) = base := (over _ _).trans (above _ inside)
    refine Prod.ext same ?_
    have equation := moves (g⁻¹ • origin base) (by rw [same]; exact inside)
    rw [same] at equation
    exact inv_injective (cancel _ _ _ equation)
  continuousOn_toFun := continuousP.continuousOn.prodMk continuousLabel
  continuousOn_invFun := continuous_snd.inv.continuousOn.smul
    (continuousOrigin.comp continuous_fst.continuousOn fun _ inside => inside.1)

omit [IsTopologicalGroup G] [TopologicalSpace B] [MulAction G X] [ContinuousSMul G X] in
lemma turnedContinuous [ContinuousInv G] (moves : X → G → X)
    (continuousMoves : Continuous (Function.uncurry moves)) :
    Continuous (fun pair : G × X => moves pair.2 pair.1⁻¹) :=
  continuousMoves.comp (continuous_snd.prodMk continuous_fst.inv)

end Sections

lemma continuousGramSchmidt {T : Type*} [TopologicalSpace T] (vectors : T → Fin k → Rn n)
    (continuousVectors : ∀ index, Continuous (fun t => vectors t index))
    (independent : ∀ t, LinearIndependent ℝ (vectors t)) (index : Fin k) :
    Continuous (fun t => gramSchmidt ℝ (vectors t) index) := by
  induction index using WellFoundedLT.induction with
  | ind index earlier =>
    have formula (t) : gramSchmidt ℝ (vectors t) index = vectors t index -
        ∑ i ∈ Finset.Iio index, (⟪gramSchmidt ℝ (vectors t) i,vectors t index⟫_ℝ /
          ‖gramSchmidt ℝ (vectors t) i‖ ^ 2) • gramSchmidt ℝ (vectors t) i :=
      eq_sub_of_add_eq (gramSchmidt_def'' ℝ (vectors t) index).symm
    simp only [formula]
    refine (continuousVectors index).sub (continuous_finsetSum _ fun i member => ?_)
    have before := earlier i (Finset.mem_Iio.mp member)
    exact ((before.inner (𝕜 := ℝ) (continuousVectors index)).div (before.norm.pow 2)
      fun t => pow_ne_zero 2 (norm_ne_zero_iff.mpr (gramSchmidt_ne_zero i (independent t)))).smul before

def patch (reference : Planes ℝ n k) : Set (Planes ℝ n k) :=
  {plane | Disjoint plane.val reference.valᗮ}

lemma projectedFrameIndependent (frame : Frame ℝ n k) (plane : Planes ℝ n k)
    (inside : plane ∈ patch (frameSpan frame)) :
    LinearIndependent ℝ (fun i => Chapter05.projection plane (frame.val i)) := by
  refine frame.property.linearIndependent.map (f := plane.val.starProjection.toLinearMap) ?_
  change Disjoint (frameSpan frame).val _
  rw [Submodule.disjoint_def]
  intro vector member kernel
  have normal : vector ∈ plane.valᗮ := by
    rw [← Submodule.ker_starProjection plane.val]
    exact kernel
  obtain ⟨origin,projects⟩ := (p198_l04 (frameSpan frame) plane inside).surjective ⟨vector,member⟩
  have projects : (frameSpan frame).val.starProjection origin.val = vector := congrArg Subtype.val projects
  have zero : ⟪vector,vector⟫_ℝ = 0 := by
    nth_rw 1 [← projects]
    rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr member]
    exact normal _ origin.property
  exact inner_self_eq_zero.mp zero

-- The transverse patch has a section: project the reference frame and orthonormalize.
def planeFrame (reference : Frame ℝ n k) (plane : Planes ℝ n k) : Frame ℝ n k :=
  if inside : plane ∈ patch (frameSpan reference) then
    ⟨_,gramSchmidtNormed_orthonormal (projectedFrameIndependent reference plane inside)⟩
  else reference

lemma planeFrameSpans (reference : Frame ℝ n k) (plane : Planes ℝ n k)
    (inside : plane ∈ patch (frameSpan reference)) :
    frameSpan (planeFrame reference plane) = plane := by
  rw [planeFrame,dif_pos inside]
  apply Subtype.ext
  refine Submodule.eq_of_le_of_finrank_eq ?_ ((frameSpan _).property.trans plane.property.symm)
  change span ℝ (range (gramSchmidtNormed ℝ _)) ≤ _
  rw [span_gramSchmidtNormed_range,span_gramSchmidt,span_le]
  rintro _ ⟨i,rfl⟩
  exact plane.val.starProjection_apply_mem _

lemma continuousPlaneFrame (reference : Frame ℝ n k) :
    ContinuousOn (planeFrame reference) (patch (frameSpan reference)) := by
  rw [continuousOn_iff_continuous_restrict]
  let vectors (plane : ↥(patch (frameSpan reference))) (i : Fin k) :=
    Chapter05.projection plane.val (reference.val i)
  have independent (plane) : LinearIndependent ℝ (vectors plane) :=
    projectedFrameIndependent reference plane.val plane.property
  have continuousVectors (i) : Continuous (fun plane => vectors plane i) :=
    (continuous_apply (reference.val i)).comp ((continuous_induced_dom :
      Continuous (Chapter05.projection : Planes ℝ n k → _)).comp continuous_subtype_val)
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro i
  have orthogonal := continuousGramSchmidt vectors continuousVectors independent i
  refine ((orthogonal.norm.inv₀ fun plane => norm_ne_zero_iff.mpr
    (gramSchmidt_ne_zero i (independent plane))).smul orthogonal).congr fun plane => ?_
  simp only [Function.comp_def,Set.restrict,planeFrame,dif_pos plane.property]
  rfl

-- The rotation relating two frames of the same plane.
def frameDifference (source target : Frame ℝ n k) : Rigid ℝ k :=
  if same : (frameSpan target).val = (frameSpan source).val then
    (frameIso target).trans ((LinearIsometryEquiv.ofEq _ _ same).trans (frameIso source).symm)
  else 1

lemma reframeDifference (source target : Frame ℝ n k) (same : frameSpan target = frameSpan source) :
    reframe source (frameDifference source target) = target := by
  apply Subtype.ext
  funext i
  change (frameIso source (frameDifference source target (axes ℝ k i)) : Coord ℝ n) = target.val i
  rw [frameDifference,dif_pos (congrArg Subtype.val same)]
  simp only [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.coe_ofEq_apply,frameIso_apply]

lemma differenceEntries (source target : Frame ℝ n k) (same : frameSpan target = frameSpan source)
    (i : Fin k) : frameDifference source target (axes ℝ k i) =
      ∑ j, ⟪source.val j,target.val i⟫_ℝ • axes ℝ k j := by
  have entry (j : Fin k) : ⟪source.val j,target.val i⟫_ℝ =
      ⟪axes ℝ k j,frameDifference source target (axes ℝ k i)⟫_ℝ := by
    have read : (frameIso source (frameDifference source target (axes ℝ k i)) : Coord ℝ n) =
        target.val i := congrArg (fun v : Frame ℝ n k => v.val i) (reframeDifference source target same)
    rw [← read,← frameIso_apply source j,← (frameIso source).inner_map_map]
    rfl
  simp_rw [entry]
  exact ((axes ℝ k).sum_repr' _).symm

local instance frameTurns : MulAction (Rigid ℝ k) (Frame ℝ n k) where
  smul g frame := reframe frame g⁻¹
  one_smul frame := (congrArg (reframe frame) inv_one).trans (p101_l05.1.2.1 frame)
  mul_smul g h frame := (congrArg (reframe frame) (mul_inv_rev g h)).trans
    (p101_l05.1.2.2 frame h⁻¹ g⁻¹).symm

local instance continuousTurns : ContinuousSMul (Rigid ℝ k) (Frame ℝ n k) where
  continuous_smul := turnedContinuous reframe p101_l05.1.1

lemma turnOver (g : Rigid ℝ k) (frame : Frame ℝ n k) : frameSpan (g • frame) = frameSpan frame := by
  apply Subtype.ext
  refine Submodule.eq_of_le_of_finrank_eq (span_le.mpr ?_)
    ((frameSpan _).property.trans (frameSpan frame).property.symm)
  rintro _ ⟨i,rfl⟩
  exact (frameIso frame (g⁻¹ (axes ℝ k i))).property

def frameChart (reference : Frame ℝ n k) : Trivialization (Rigid ℝ k) (frameSpan (K := ℝ) (n := n) (k := k)) :=
  sectionChart p101_l04.continuous turnOver
    (fun _ _ frame same => inv_injective (p101_l05.2 frame same))
    (patch (frameSpan reference)) (p198_l04_open _) (planeFrame reference) (continuousPlaneFrame reference)
    (planeFrameSpans reference)
    (fun frame => frameDifference (planeFrame reference (frameSpan frame)) frame)
    (by
      rw [continuousOn_iff_continuous_restrict]
      apply continuous_induced_rng.mpr
      apply continuous_pi
      intro i
      have source : Continuous (fun frame : ↥(frameSpan ⁻¹' patch (frameSpan reference)) =>
          planeFrame reference (frameSpan frame.val)) :=
        (continuousPlaneFrame reference).comp_continuous
          (p101_l04.continuous.comp continuous_subtype_val) fun frame => frame.property
      have formula (frame : ↥(frameSpan ⁻¹' patch (frameSpan reference))) :=
        differenceEntries (planeFrame reference (frameSpan frame.val)) frame.val
          (planeFrameSpans reference _ frame.property).symm i
      change Continuous fun frame : ↥(frameSpan ⁻¹' patch (frameSpan reference)) =>
        frameDifference (planeFrame reference (frameSpan frame.val)) frame.val (axes ℝ k i)
      simp only [formula]
      refine continuous_finsetSum _ fun j _ => Continuous.fun_smul ?_ continuous_const
      exact ((continuous_apply j).comp (continuous_subtype_val.comp source)).inner (𝕜 := ℝ)
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)))
    (by
      intro frame inside
      change reframe _ (_)⁻¹⁻¹ = frame
      rw [inv_inv]
      exact reframeDifference _ _ (planeFrameSpans reference _ inside).symm)

lemma frameChartAdapted (reference : Frame ℝ n k) : Adapted (frameChart reference) := by
  intro g frame inside
  change frameDifference (planeFrame reference (frameSpan (g • frame))) (g • frame) =
    frameDifference (planeFrame reference (frameSpan frame)) frame * g⁻¹
  rw [turnOver]
  have above := (planeFrameSpans reference _ inside).symm
  apply p101_l05.2 (planeFrame reference (frameSpan frame))
  rw [reframeDifference _ _ ((turnOver g frame).trans above),← p101_l05.1.2.2,
    reframeDifference _ _ above]
  rfl

theorem example_9_2_3_frames :
    Principal (Rigid ℝ k) (frameSpan (K := ℝ) (n := n) (k := k)) ∧
    ∀ reference : Frame ℝ n k, ∃ chart : Trivialization (Rigid ℝ k) (frameSpan (K := ℝ) (n := n) (k := k)),
      Adapted chart ∧ chart.baseSet = {plane | Disjoint plane.val (frameSpan reference).valᗮ} ∧
      ∀ plane ∈ chart.baseSet, ∀ A : Rigid ℝ k,
        chart.toOpenPartialHomeomorph.symm (plane,A) = reframe (planeFrame reference plane) A := by
  refine ⟨⟨turnOver,fun plane => ?_⟩,fun reference =>
    ⟨frameChart reference,frameChartAdapted reference,rfl,fun plane _ A => ?_⟩⟩
  · obtain ⟨reference,rfl⟩ := p100_l32 plane
    exact ⟨frameChart reference,(Submodule.orthogonal_disjoint _),frameChartAdapted reference⟩
  · change reframe _ (A⁻¹)⁻¹ = _
    rw [inv_inv]
abbrev FramesArePrincipal := @example_9_2_3_frames

end Laures.ABasicCourseInTopology.Chapter09
