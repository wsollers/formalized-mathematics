import Laures.ABasicCourseInTopology.Chapter09.Reflections
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter05 Chapter06 Chapter07 Reflection
open scoped unitInterval
attribute [local instance] parityTopology parityDiscrete intervalAction intervalContinuous

abbrev Strip := AssociatedSpace Parity Root I
abbrev stripProjection := AssociatedProjection squarePrincipal I
def squareCover : C(Root,Circle) := ⟨square,squarePrincipal.continuous⟩

-- Choosing a root resolves the ambiguity between a height and its reflection.
def unroll : Root × I ≃ₜ FiberProduct squareCover stripProjection := by
  letI : CompactSpace Root := (inferInstance : CompactSpace Circle)
  letI : T2Space Root := (inferInstance : T2Space Circle)
  letI := theorem_5_3_4 Parity (Root × I)
  let send (pair : Root × I) : FiberProduct squareCover stripProjection :=
    ⟨(pair.1,project Parity pair),rfl⟩
  have bijective : Function.Bijective send := by
    constructor
    · intro left right same
      have roots : left.1 = right.1 := congrArg (fun pair => pair.val.1) same
      have orbits : project Parity left = project Parity right := congrArg (fun pair => pair.val.2) same
      obtain ⟨g,translated⟩ := Quotient.exact orbits
      change g • right = left at translated
      have fixed : g • right.1 = right.1 := (congrArg Prod.fst translated).trans roots
      have identity : g = 1 := squarePrincipal.cancel (fixed.trans (one_smul _ _).symm)
      rw [identity,one_smul] at translated
      exact translated.symm
    · rintro ⟨⟨root,orbit⟩,same⟩
      obtain ⟨pair,rfl⟩ := Quotient.exists_rep orbit
      obtain ⟨g,move⟩ := squarePrincipal.transitive (x := pair.1) (y := root) same.symm
      exact ⟨g • pair,Subtype.ext (Prod.ext move (Quotient.sound ⟨g,rfl⟩))⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective send bijective)
    ((continuous_fst.prodMk (p096_l26 Parity).continuous).subtype_mk _)

def heightAt (pair : FiberProduct squareCover stripProjection) := (unroll.symm pair).2

lemma recoverHeight (pair : FiberProduct squareCover stripProjection) :
    project Parity (pair.val.1,heightAt pair) = pair.val.2 := by
  obtain ⟨coordinates,rfl⟩ := unroll.surjective pair
  rw [heightAt,unroll.symm_apply_apply]
  rfl

def puncturedInclusion (omitted : Circle) : C({z : Circle // z ≠ omitted},Circle) :=
  ⟨Subtype.val,continuous_subtype_val⟩

theorem p192_l29 (omitted : Circle) :
    TrivialProjection I (BaseChange stripProjection (puncturedInclusion omitted)) := by
  let inclusion := puncturedInclusion omitted
  obtain ⟨angle,lifts⟩ := p125_l39 inclusion omitted (fun base => base.property)
  let root : C({z : Circle // z ≠ omitted},Root) :=
    ⟨fun base => Wrap (angle base / 2),Wrap.continuous.comp (angle.continuous.div_const _)⟩
  have projects (base) : squareCover (root base) = inclusion base := by
    change Wrap (angle base / 2) ^ (2 : ℤ) = _
    rw [show (2 : ℤ) = ↑(2 : ℕ) from rfl,zpow_natCast,pow_two,← wrap_add,add_halves]
    exact DFunLike.congr_fun lifts base
  let select : C(FiberProduct inclusion stripProjection,FiberProduct squareCover stripProjection) :=
    ⟨fun pair => ⟨(root pair.val.1,pair.val.2),(projects _).trans pair.property⟩,
      ((root.continuous.comp continuous_subtype_val.fst).prodMk continuous_subtype_val.snd).subtype_mk _⟩
  refine ⟨{
    toFun pair := (pair.val.1,heightAt (select pair))
    invFun coordinates := ⟨(coordinates.1,project Parity (root coordinates.1,coordinates.2)),
      (projects coordinates.1).symm⟩
    left_inv pair := Subtype.ext (Prod.ext rfl (recoverHeight (select pair)))
    right_inv coordinates := by
      have recoveredHeight := congrArg Prod.snd
        (unroll.symm_apply_apply (root coordinates.1,coordinates.2))
      exact Prod.ext rfl recoveredHeight
    continuous_toFun := continuous_subtype_val.fst.prodMk
      (unroll.symm.continuous.comp select.continuous).snd
    continuous_invFun := (continuous_fst.prodMk ((p096_l26 Parity).continuous.comp
      ((root.continuous.comp continuous_fst).prodMk continuous_snd))).subtype_mk _ },
    fun _ => rfl⟩
abbrev PuncturedStripTrivialization := p192_l29

def stripHeight (sectionMap : C(Circle,Strip)) (over : ∀ z, stripProjection (sectionMap z) = z) :
    C(Root,I) :=
  ⟨fun root => heightAt ⟨(root,sectionMap (square root)),(over _).symm⟩,
    (unroll.symm.continuous.comp ((continuous_id.prodMk
      (sectionMap.continuous.comp squareCover.continuous)).subtype_mk _)).snd⟩

lemma heightReflected (sectionMap : C(Circle,Strip)) (over : ∀ z, stripProjection (sectionMap z) = z)
    (root : Root) : stripHeight sectionMap over (flipLabel • root) =
      unitInterval.symm (stripHeight sectionMap over root) := by
  let pair : FiberProduct squareCover stripProjection :=
    ⟨(root,sectionMap (square root)),(over _).symm⟩
  let reflected : FiberProduct squareCover stripProjection :=
    ⟨(flipLabel • root,sectionMap (square (flipLabel • root))),(over _).symm⟩
  have same : unroll (flipLabel • (root,heightAt pair)) = reflected := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact (Quotient.sound ⟨flipLabel,rfl⟩ : project Parity (flipLabel • (root,heightAt pair)) =
      project Parity (root,heightAt pair)).trans ((recoverHeight pair).trans
        (congrArg sectionMap (squarePrincipal.over flipLabel root)).symm)
  exact congrArg Prod.snd ((congrArg unroll.symm same.symm).trans (unroll.symm_apply_apply _))

theorem p192_l30 (left right : C(Circle,Strip)) (leftOver : ∀ z, stripProjection (left z) = z)
    (rightOver : ∀ z, stripProjection (right z) = z) : ∃ z, left z = right z := by
  letI : PreconnectedSpace Root := (inferInstance : PreconnectedSpace Circle)
  let root : Root := (1 : Circle)
  let first := stripHeight left leftOver
  let second := stripHeight right rightOver
  have crossing : ∃ point, first point = second point := by
    rcases le_total (first root) (second root) with below|above
    · refine intermediate_value_univ₂ (b := flipLabel • root) first.continuous second.continuous below ?_
      unfold first second
      rw [heightReflected,heightReflected]
      exact unitInterval.symm_le_symm.mpr below
    · refine intermediate_value_univ₂ (a := flipLabel • root) first.continuous second.continuous ?_ above
      unfold first second
      rw [heightReflected,heightReflected]
      exact unitInterval.symm_le_symm.mpr above
  obtain ⟨point,equal⟩ := crossing
  have recover (sectionMap : C(Circle,Strip)) (over : ∀ z, stripProjection (sectionMap z) = z) :
      project Parity (point,stripHeight sectionMap over point) = sectionMap (square point) :=
    recoverHeight ⟨(point,sectionMap (square point)),(over _).symm⟩
  exact ⟨square point,(recover left leftOver).symm.trans
    ((congrArg (fun height => project Parity (point,height)) equal).trans (recover right rightOver))⟩
abbrev StripSectionsIntersect := p192_l30

theorem p192_l30_nontrivial : ¬ TrivialProjection I stripProjection := by
  rintro ⟨chart,over⟩
  let edge (height : I) : C(Circle,Strip) :=
    ⟨fun base => chart.symm (base,height),chart.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have projects (height : I) (base : Circle) : stripProjection (edge height base) = base := by
    change stripProjection (chart.symm (base,height)) = base
    rw [← over,chart.apply_symm_apply]
  obtain ⟨base,same⟩ := p192_l30 (edge 0) (edge 1) (projects 0) (projects 1)
  exact zero_ne_one (congrArg Prod.snd (chart.symm.injective same))
abbrev NontrivialIntervalStrip := p192_l30_nontrivial

end Laures.ABasicCourseInTopology.Chapter09
