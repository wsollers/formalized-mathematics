import Laures.ABasicCourseInTopology.Chapter09.BaseChange
import Laures.ABasicCourseInTopology.Chapter08.Lifting
import Laures.ABasicCourseInTopology.Chapter06.Contractions
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Instances.RatLemmas

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter06 Chapter08 Set Topology
open scoped unitInterval

variable {X B Y F : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace Y]
  [TopologicalSpace F] {p : X → B}

abbrev Box (dimension : ℕ) := Fin dimension → I

def LiftsCylinders (p : X → B) (Z : Type*) [TopologicalSpace Z] :=
  ∀ (initial : C(Z,X)) (motion : C(I × Z,B)), (∀ point, motion (0,point) = p (initial point)) →
    ∃ lift : C(I × Z,X), p ∘ lift = motion ∧ ∀ point, lift (0,point) = initial point

def definition_9_5_1 (p : X → B) :=
  Continuous p ∧ ∀ dimension : ℕ, LiftsCylinders p (Box dimension)
abbrev SerreFibration := @definition_9_5_1

theorem example_9_5_3_cover (cover : Covering p) :
    SerreFibration p ∧ ∀ (dimension : ℕ) (initial : C(Box dimension,X))
      (motion : C(I × Box dimension,B)), (∀ point, motion (0,point) = p (initial point)) →
      ∃! lift : C(I × Box dimension,X), p ∘ lift = motion ∧ ∀ point, lift (0,point) = initial point :=
  ⟨⟨cover.continuous,fun _ initial motion start =>
      (theorem_8_2_2 cover initial motion start).exists⟩, fun _ => theorem_8_2_2 cover⟩
abbrev CoverHasUniqueCubeLifts := @example_9_5_3_cover

theorem example_9_5_3_product : SerreFibration (Prod.fst : B × F → B) := by
  refine ⟨continuous_fst,fun _ initial motion start => ?_⟩
  exact ⟨⟨fun pair => (motion pair,(initial pair.2).2),
    motion.continuous.prodMk (initial.continuous.comp continuous_snd).snd⟩,
    rfl,fun point => Prod.ext (start point) rfl⟩
abbrev ProductFibration := @example_9_5_3_product

-- Rational paths are constant, even though the singleton image is not open.
theorem p207_l24 : SerreFibration (fun _ : Unit => (0 : ℚ)) ∧
    ∀ (F : Type*) [TopologicalSpace F], ¬ LocallyTrivial F (fun _ : Unit => (0 : ℚ)) := by
  refine ⟨⟨continuous_const,fun _ initial motion compatible => ?_⟩,?_⟩
  · refine ⟨ContinuousMap.const _ (),funext fun pair => ?_,fun _ => Subsingleton.elim _ _⟩
    exact (compatible pair.2).symm.trans
      (TotallyDisconnectedSpace.eq_of_continuous (fun time => motion (time,pair.2))
        (motion.continuous.comp (continuous_id.prodMk continuous_const)) 0 pair.1)
  · intro F _ products
    obtain ⟨chart,inside⟩ := products 0
    have singleton : chart.baseSet = {0} := by
      refine Subset.antisymm (fun point member => ?_) (singleton_subset_iff.mpr inside)
      exact (chart.proj_symm_apply' (x := (chart ()).2) member).symm
    exact not_isOpen_singleton (0 : ℚ) (singleton ▸ chart.open_baseSet)
abbrev FibrationWithoutLocalProducts := p207_l24

theorem theorem_9_5_7 (projection : C(X,B)) (along : C(Y,B))
    (fibration : SerreFibration projection) : SerreFibration (BaseChange projection along) := by
  refine ⟨(BaseChange projection along).continuous,fun dimension initial motion start => ?_⟩
  let original : C(Box dimension,X) :=
    ⟨fun point => (initial point).val.2,initial.continuous.subtype_val.snd⟩
  obtain ⟨lift,over,extendsInitial⟩ := fibration.2 dimension original (along.comp motion)
    (fun point => (congrArg along (start point)).trans (initial point).property)
  refine ⟨⟨fun pair => ⟨(motion pair,lift pair),(congrFun over pair).symm⟩,
    (motion.continuous.prodMk lift.continuous).subtype_mk _⟩,rfl,?_⟩
  exact fun point => Subtype.ext (Prod.ext (start point) (extendsInitial point))
abbrev PullbackFibration := @theorem_9_5_7

def endpoint (base : X) : C(StartingAt base,X) :=
  ⟨fun path => path.val 1,(continuous_eval_const _).comp continuous_subtype_val⟩

def p209_l17 (base : X) :
    StartingAt base ≃ₜ FiberProduct (⟨fun x => (base,x),continuous_const.prodMk continuous_id⟩ :
      C(X,X × X)) (Endpoints (X := X)) where
  toFun path := ⟨(path.val 1,path.val),Prod.ext path.property.symm rfl⟩
  invFun pair := ⟨pair.val.2,congrArg Prod.fst pair.property.symm⟩
  left_inv _ := rfl
  right_inv pair := Subtype.ext (Prod.ext (congrArg Prod.snd pair.property.symm) rfl)
  continuous_toFun := ((endpoint base).continuous.prodMk continuous_subtype_val).subtype_mk _
  continuous_invFun := continuous_subtype_val.snd.subtype_mk _
abbrev BasedPathPullback := @p209_l17

private def shortenPath (base : X) (pair : I × StartingAt base) : StartingAt base :=
  ⟨⟨fun time => pair.2.val (pair.1 * time),
    pair.2.val.continuous.comp (continuous_const.mul continuous_id)⟩,
    (congrArg pair.2.val (mul_zero pair.1)).trans pair.2.property⟩

def example_9_5_10_contraction (base : X) :
    (ContinuousMap.const (StartingAt base)
      (⟨ContinuousMap.const I base,rfl⟩ : StartingAt base)).Homotopy (ContinuousMap.id _) where
  toFun := shortenPath base
  continuous_toFun := by
    unfold shortenPath
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun pair : (I × StartingAt base) × I =>
      pair.1.2.val (pair.1.1 * pair.2))
    exact continuous_eval.comp ((continuous_subtype_val.comp continuous_fst.snd).prodMk
      (continuous_fst.fst.mul continuous_snd))
  map_zero_left path := Subtype.ext (ContinuousMap.ext fun time =>
    (congrArg path.val (zero_mul time)).trans path.property)
  map_one_left path := Subtype.ext (ContinuousMap.ext fun time => congrArg path.val (one_mul time))
abbrev ShrinkBasedPaths := @example_9_5_10_contraction

theorem p211_l15 (base : X) : ContractibleSpace (StartingAt base) :=
  exercise_6_3_103.mpr ⟨_,⟨(example_9_5_10_contraction base).symm⟩⟩
abbrev BasedPathsContractible := @p211_l15

end Laures.ABasicCourseInTopology.Chapter09
