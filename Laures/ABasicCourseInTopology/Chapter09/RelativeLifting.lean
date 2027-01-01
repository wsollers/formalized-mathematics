import Laures.ABasicCourseInTopology.Chapter09.CubeAutomorphism
import Mathlib.Topology.Order.ProjIcc

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Set Topology
open scoped unitInterval

variable {n : ℕ}

def splitBox (n : ℕ) : Box (n+1) ≃ₜ I × Box n where
  toFun z := (z 0,fun i => z i.succ)
  invFun z := Fin.cons z.1 z.2
  left_inv z := by funext i; cases i using Fin.cases <;> rfl
  right_inv z := by rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_pi fun i => continuous_apply i.succ)
  continuous_invFun := by
    apply continuous_pi
    intro i
    cases i using Fin.cases with
    | zero => exact continuous_fst
    | succ j => exact (continuous_apply j).comp continuous_snd

lemma boxEdge (z : I × Box n) :
    (splitBox n).symm z ∈ Cube.boundary (Fin (n+1)) ↔
      (z.1 = 0 ∨ z.1 = 1) ∨ z.2 ∈ Cube.boundary (Fin n) := by
  constructor
  · rintro ⟨i,edge⟩
    cases i using Fin.cases with
    | zero => exact Or.inl edge
    | succ j => exact Or.inr ⟨j,edge⟩
  · rintro (edge|⟨j,edge⟩)
    · exact ⟨0,edge⟩
    · exact ⟨j.succ,edge⟩

-- At time zero this is the radial exit. Stop at 1 - radius, which is
-- zero on the horn: chosen lifts need not be unique or stationary.
private def radialMotion (n : ℕ) : C(I × (I × Box n),I × Box n) where
  toFun z :=
    let r := radius z.2 + z.1.val
    (projIcc 0 1 zero_le_one (2 - (2 - z.2.1.val) / r),
      fun i => projIcc 0 1 zero_le_one ((1 + (2 * (z.2.2 i).val - 1) / r) / 2))
  continuous_toFun := by
    have hr : Continuous (fun z : I × (I × Box n) => radius z.2 + z.1.val) :=
      (radiusContinuous.comp continuous_snd).add continuous_fst.subtype_val
    have pos : ∀ z : I × (I × Box n), radius z.2 + z.1.val ≠ 0 :=
      fun z => (add_pos_of_pos_of_nonneg (radiusBounds z.2).1 z.1.property.1).ne'
    apply Continuous.prodMk
    · exact continuous_projIcc.comp (continuous_const.sub
        ((continuous_const.sub continuous_snd.fst.subtype_val).div hr pos))
    · apply continuous_pi
      intro i
      exact continuous_projIcc.comp ((continuous_const.add
        (Continuous.div (by fun_prop) hr pos)).div_const _)

private def stopTime (n : ℕ) : C(I × Box n,I) :=
  ⟨fun z => ⟨1 - radius z,sub_nonneg.mpr (radiusBounds z).2,
    sub_le_self _ (radiusBounds z).1.le⟩,(continuous_const.sub radiusContinuous).subtype_mk _⟩

private lemma radialStart (z : I × Box n) : radialMotion n (0,z) = radialExit z := by
  apply Prod.ext
  · change projIcc 0 1 zero_le_one (2 - (2 - z.1.val) / (radius z + 0)) = rescaleTime z
    rw [add_zero]
    exact projIcc_val _ (rescaleTime z)
  · funext i
    change projIcc 0 1 zero_le_one ((1 + (2 * (z.2 i).val - 1) / (radius z + 0)) / 2) =
      rescaleAxis z i
    rw [add_zero]
    exact projIcc_val _ (rescaleAxis z i)

private lemma radialStop (z : I × Box n) : radialMotion n (stopTime n z,z) = z := by
  have finish : radius z + (stopTime n z).val = 1 := by
    change radius z + (1 - radius z) = 1
    ring
  apply Prod.ext
  · change projIcc 0 1 zero_le_one (2 - (2 - z.1.val) / (radius z + (stopTime n z).val)) = z.1
    rw [finish,div_one,sub_sub_cancel,projIcc_val]
  · funext i
    change projIcc 0 1 zero_le_one
      ((1 + (2 * (z.2 i).val - 1) / (radius z + (stopTime n z).val)) / 2) = z.2 i
    rw [finish,div_one,show (1 + (2 * (z.2 i).val - 1)) / 2 = (z.2 i).val by ring,
      projIcc_val]

lemma liftRelative {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}
    (fibration : SerreFibration p) (motion : C(I × Box n,Y))
    (prescribed : I × Box n → X) (continuous : ContinuousOn prescribed (horn (Fin n)))
    (agrees : ∀ z ∈ horn (Fin n), p (prescribed z) = motion z) :
    ∃ lift : C(I × Box n,X), (∀ z, p (lift z) = motion z) ∧ EqOn lift prescribed (horn (Fin n)) := by
  let start : C(Box (n+1),X) := ⟨fun z => prescribed (radialExit (splitBox n z)),
    continuous.comp_continuous (radialExit.continuous.comp (splitBox n).continuous)
      (fun z => (figure_9_5 (Fin n)).1 _)⟩
  let sweep : C(I × Box (n+1),Y) := ⟨fun z => motion (radialMotion n (z.1,splitBox n z.2)),
    motion.continuous.comp ((radialMotion n).continuous.comp
      (continuous_fst.prodMk ((splitBox n).continuous.comp continuous_snd)))⟩
  obtain ⟨lift,over,initial⟩ := fibration.2 (n+1) start sweep (by
    intro z
    exact (congrArg motion (radialStart (splitBox n z))).trans
      (agrees _ ((figure_9_5 (Fin n)).1 _)).symm)
  refine ⟨⟨fun z => lift (stopTime n z,(splitBox n).symm z),
    lift.continuous.comp ((stopTime n).continuous.prodMk (splitBox n).symm.continuous)⟩,?_,?_⟩
  · intro z
    refine (congrFun over (stopTime n z,(splitBox n).symm z)).trans ?_
    change motion (radialMotion n (stopTime n z,splitBox n ((splitBox n).symm z))) = motion z
    rw [Homeomorph.apply_symm_apply,radialStop]
  · intro z member
    have fixed : radialExit z = z := (figure_9_5 (Fin n)).2 member
    have boundary := radiusOnHorn member
    have stop : stopTime n z = 0 := Subtype.ext (show 1 - radius z = 0 by rw [boundary,sub_self])
    change lift (stopTime n z,(splitBox n).symm z) = prescribed z
    rw [stop,initial]
    change prescribed (radialExit (splitBox n ((splitBox n).symm z))) = prescribed z
    rw [Homeomorph.apply_symm_apply,fixed]

-- The inclusion goes into the whole cube because of Errata Laures-031.
theorem remark_9_5_2_corrected {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y} :
    SerreFibration p ↔ Continuous p ∧ ∀ (n : ℕ) (motion : C(I × Box n,Y))
      (prescribed : C(↥(horn (Fin n)),X)), (∀ z, p (prescribed z) = motion z.val) →
      ∃ lift : C(I × Box n,X), p ∘ lift = motion ∧ ∀ z : ↥(horn (Fin n)), lift z.val = prescribed z := by
  constructor
  · intro fibration
    refine ⟨fibration.1,fun n motion prescribed agrees => ?_⟩
    let spread : C(I × Box n,X) := prescribed.comp
      ⟨fun z => ⟨radialExit z,(figure_9_5 (Fin n)).1 z⟩,radialExit.continuous.subtype_mk _⟩
    have onHorn (z : ↥(horn (Fin n))) : spread z.val = prescribed z :=
      congrArg prescribed (Subtype.ext ((figure_9_5 (Fin n)).2 z.property))
    obtain ⟨lift,over,extendsHorn⟩ := liftRelative fibration motion spread spread.continuous.continuousOn
      (fun z member => (congrArg p (onHorn ⟨z,member⟩)).trans (agrees ⟨z,member⟩))
    exact ⟨lift,funext over,fun z => (extendsHorn z.property).trans (onHorn z)⟩
  · rintro ⟨continuous,lifts⟩
    refine ⟨continuous,fun n initial motion start => ?_⟩
    obtain ⟨cube,ontoBottom⟩ := figure_9_4 (N := Fin n)
    have bottom (z : ↥(horn (Fin n))) : (cube z.val).1 = 0 :=
      ontoBottom.subset (mem_image_of_mem cube z.property)
    obtain ⟨lift,over,extendsHorn⟩ := lifts n (motion.comp cube)
      ⟨fun z => initial (cube z.val).2,
        initial.continuous.comp (cube.continuous.comp continuous_subtype_val).snd⟩
      (fun z => (start _).symm.trans (congrArg motion (Prod.ext (bottom z).symm rfl)))
    refine ⟨lift.comp cube.symm,funext fun z => ?_,fun point => ?_⟩
    · exact (congrFun over (cube.symm z)).trans (congrArg motion (cube.apply_symm_apply z))
    · obtain ⟨z,member,lands⟩ := ontoBottom.superset (show ((0,point) : I × Box n) ∈ {w | w.1 = 0} from rfl)
      change lift (cube.symm (0,point)) = initial point
      rw [← lands,cube.symm_apply_apply]
      refine (extendsHorn ⟨z,member⟩).trans ?_
      exact congrArg (fun w => initial w.2) lands
abbrev LiftingAgainstBottomAndSides := @remark_9_5_2_corrected

end Laures.ABasicCourseInTopology.Chapter09
