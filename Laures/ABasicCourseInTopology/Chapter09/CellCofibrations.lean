import Laures.ABasicCourseInTopology.Chapter02.Cells
import Laures.ABasicCourseInTopology.Chapter09.AcyclicLifting
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
import Mathlib.Topology.CWComplex.Abstract.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Set Topology CategoryTheory HomotopicalAlgebra
open scoped unitInterval

universe u w

private def solidCube (n : ℕ) : Set (Rn n) :=
  EuclideanSpace.equiv (Fin n) ℝ ⁻¹' univ.pi fun _ => Icc 0 1

private def cubePoints (n : ℕ) : Box n ≃ₜ ↥(solidCube n) where
  toFun v := ⟨WithLp.toLp 2 fun i => (v i : ℝ),fun i _ => (v i).property⟩
  invFun x i := ⟨x.val i,x.property i (mem_univ i)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))
  continuous_invFun := continuous_pi fun i => Continuous.subtype_mk
    ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val) _

theorem cubeDisk (n : ℕ) : ∃ e : Box n ≃ₜ ↥(Disk n),
    ∀ v, v ∈ Cube.boundary (Fin n) ↔ (e v).val ∈ Rim n := by
  let coordinates := (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph
  have compact : IsCompact (solidCube n) :=
    coordinates.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)
  have convex : Convex ℝ (solidCube n) :=
    (convex_pi fun _ _ => convex_Icc 0 1).linear_preimage
      (EuclideanSpace.equiv (Fin n) ℝ).toLinearMap
  have inner : interior (solidCube n) = coordinates ⁻¹' univ.pi fun _ => Ioo 0 1 := by
    change interior (coordinates ⁻¹' _) = _
    rw [← coordinates.preimage_interior,interior_pi_set finite_univ]
    simp only [interior_Icc]
  have live : (interior (solidCube n)).Nonempty := by
    rw [inner]
    exact ⟨coordinates.symm fun _ => 1/2,fun i _ => by
      rw [coordinates.apply_symm_apply]; norm_num⟩
  obtain ⟨h,_,whole,rim⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex live compact.isBounded
  rw [compact.isClosed.closure_eq] at whole
  refine ⟨(cubePoints n).trans ((h.image _).trans (Homeomorph.setCongr whole)),fun v => ?_⟩
  change _ ↔ h (cubePoints n v).val ∈ Metric.sphere (0 : Rn n) 1
  rw [← rim,h.injective.mem_set_image,frontier,compact.isClosed.closure_eq,inner]
  constructor
  · rintro ⟨i,edge⟩
    refine ⟨(cubePoints n v).property,fun inside => ?_⟩
    have bounds : 0 < (v i : ℝ) ∧ (v i : ℝ) < 1 := inside i (mem_univ i)
    rcases edge with h|h <;> simp [h] at bounds
  · rintro ⟨_,outside⟩
    by_contra off
    refine outside fun i _ => ?_
    have away : v i ≠ 0 ∧ v i ≠ 1 := not_or.mp fun edge => off ⟨i,edge⟩
    exact ⟨unitInterval.pos_iff_ne_zero.mpr away.1,unitInterval.lt_one_iff_ne_one.mpr away.2⟩

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : C(X,Y)}

theorem rimLifts (fibration : SerreFibration p) (acyclic : AcyclicMap p) (n : ℕ) :
    LeftLifting (rimIn n) p := by
  intro top bottom square
  obtain ⟨e,edges⟩ := cubeDisk n
  let around : C(↥(Cube.boundary (Fin n)),↥(Rim n)) :=
    ⟨fun v => ⟨(e v.val).val,(edges v.val).mp v.property⟩,
      (e.continuous.comp continuous_subtype_val).subtype_val.subtype_mk _⟩
  obtain ⟨lift,upper,lower⟩ := cubeRimLifts fibration acyclic n (top.comp around)
    (bottom.comp ⟨e,e.continuous⟩)
    (ContinuousMap.ext fun v => DFunLike.congr_fun square (around v))
  refine ⟨lift.comp ⟨e.symm,e.symm.continuous⟩,ContinuousMap.ext fun x => ?_,
    ContinuousMap.ext fun x => ?_⟩
  · have back : e (e.symm (rimIn n x)) = rimIn n x := e.apply_symm_apply _
    have edge : e.symm (rimIn n x) ∈ Cube.boundary (Fin n) :=
      (edges _).mpr (by rw [back]; exact x.property)
    exact (DFunLike.congr_fun upper ⟨_,edge⟩).trans
      (congrArg top (Subtype.ext (congrArg (fun y : ↥(Disk n) => y.val) back)))
  · exact (DFunLike.congr_fun lower (e.symm x)).trans (congrArg bottom (e.apply_symm_apply x))

theorem p211_l25_cell {A : Type*} [TopologicalSpace A] {n : ℕ} (attach : C(↥(Rim n),A)) :
    Cofibration (⟨pushLeft attach (rimIn n),(pushLeft attach (rimIn n)).continuous⟩ :
      C(A,AttachCell attach)) := by
  intro E D _ _ projection fibration acyclic top bottom square
  let inCell : C(↥(Disk n),AttachCell attach) :=
    ⟨pushRight attach (rimIn n),(pushRight attach (rimIn n)).continuous⟩
  obtain ⟨cell,rim,over⟩ := rimLifts fibration acyclic n (top.comp attach) (bottom.comp inCell)
    (ContinuousMap.ext fun x => (DFunLike.congr_fun square (attach x)).trans
      (congrArg bottom (CellSeam attach x)))
  obtain ⟨lift,⟨left,right⟩,_⟩ := (CellExtensionCriterion attach top cell).mpr
    (funext fun x => (DFunLike.congr_fun rim x).symm)
  refine ⟨lift,ContinuousMap.ext (congrFun left),?_⟩
  obtain ⟨_,_,unique⟩ := (CellExtensionCriterion attach (projection.comp top)
    (bottom.comp inCell)).mpr (funext fun x => (DFunLike.congr_fun square (attach x)).trans
      (congrArg bottom (CellSeam attach x)))
  exact (unique (projection.comp lift) ⟨funext fun a => congrArg projection (congrFun left a),
    funext fun x => (congrArg projection (congrFun right x)).trans (DFunLike.congr_fun over x)⟩).trans
    (unique bottom ⟨funext fun a => (DFunLike.congr_fun square a).symm,rfl⟩).symm
abbrev SingleCellCofibration := @p211_l25_cell

private theorem diskLifts {E D : TopCat.{u}} (projection : E ⟶ D)
    (fibration : SerreFibration projection.hom) (acyclic : AcyclicMap projection.hom) (n : ℕ) :
    HasLiftingProperty (TopCat.diskBoundaryInclusion.{u} n) projection := by
  refine ⟨fun {top bottom} square => ?_⟩
  obtain ⟨lift,upper,lower⟩ := rimLifts fibration acyclic n
    (top.hom.comp ⟨ULift.up,continuous_uliftUp⟩) (bottom.hom.comp ⟨ULift.up,continuous_uliftUp⟩)
    (ContinuousMap.ext fun x => ConcreteCategory.congr_hom square.w (ULift.up x))
  exact ⟨⟨{ l := TopCat.ofHom (lift.comp ⟨ULift.down,continuous_uliftDown⟩)
            fac_left := by ext x; exact DFunLike.congr_fun upper x.down
            fac_right := by ext x; exact DFunLike.congr_fun lower x.down }⟩⟩

-- At each stage attach any family of disks, with no order on their dimensions.
theorem p211_l25 {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    {index : J → Type*} (dimension : (j : J) → index j → ℕ) {A B : TopCat.{u}} (inclusion : A ⟶ B)
    (cells : RelativeCellComplex.{u}
      (fun (j : J) (i : index j) => TopCat.diskBoundaryInclusion.{u} (dimension j i)) inclusion) :
    Cofibration.{u,u,u,u} inclusion.hom := by
  intro E D _ _ projection fibration acyclic top bottom square
  let disks : MorphismProperty TopCat.{u} :=
    .ofHoms fun n : ℕ => TopCat.diskBoundaryInclusion.{u} n
  have member := disks.transfiniteCompositionsOfShape_pushouts_coproducts_le_llp_rlp J _
    ⟨cells.transfiniteCompositionOfShape' fun _ => ⟨_⟩⟩
  have lifting : HasLiftingProperty inclusion (TopCat.ofHom projection) := by
    refine member _ ?_
    rintro _ _ _ ⟨n⟩
    exact diskLifts _ fibration acyclic n
  have square' : CommSq (TopCat.ofHom top) inclusion (TopCat.ofHom projection) (TopCat.ofHom bottom) :=
    ⟨TopCat.hom_ext square⟩
  obtain ⟨⟨lift⟩⟩ := lifting.sq_hasLift square'
  exact ⟨lift.l.hom,congrArg TopCat.Hom.hom lift.fac_left,congrArg TopCat.Hom.hom lift.fac_right⟩
abbrev CellAttachmentCofibration := @p211_l25

theorem p211_l25_complex {A B : TopCat.{u}} (inclusion : A ⟶ B)
    (cells : TopCat.RelativeCWComplex inclusion) : Cofibration.{u,u,u,u} inclusion.hom :=
  p211_l25 (fun (n : ℕ) (_ : Unit) => n) inclusion cells
abbrev RelativeComplexCofibration := @p211_l25_complex

end Laures.ABasicCourseInTopology.Chapter09
