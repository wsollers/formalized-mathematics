import Laures.ABasicCourseInTopology.Chapter09.MappingFibrations
import Laures.ABasicCourseInTopology.Chapter06.Lifting

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter06 Chapter07 Chapter08 Set Topology
open scoped unitInterval

variable {X Y A B : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace A] [TopologicalSpace B] {n : ℕ}

def loopImage (map : C(X,Y)) {base : X} (loop : ↥(GenLoop (Fin n) X base)) :
    ↥(GenLoop (Fin n) Y (map base)) :=
  ⟨map.comp loop.val,fun point boundary => congrArg map (loop.property point boundary)⟩

def inducedMap (map : C(X,Y)) (base : X) (n : ℕ) :
    HigherGroup n base → HigherGroup n (map base) :=
  Quotient.map (loopImage map) fun _ _ compatible =>
    ContinuousMap.HomotopicRel.comp_continuousMap compatible map

def p210_l05 (map : C(X,Y)) (base : X) (n : ℕ) :
    HigherGroup (n+1) base →* HigherGroup (n+1) (map base) where
  toFun := inducedMap map base (n+1)
  map_one' := rfl
  map_mul' := by
    intro left right
    obtain ⟨first,rfl⟩ := Quotient.exists_rep left
    obtain ⟨second,rfl⟩ := Quotient.exists_rep right
    have commute : loopImage map (GenLoop.transAt 0 second first) =
        GenLoop.transAt 0 (loopImage map second) (loopImage map first) := by
      apply GenLoop.ext
      intro point
      simp only [loopImage,GenLoop.transAt,GenLoop.coe_copy,GenLoop.mk_apply,
        ContinuousMap.comp_apply,GenLoop.coe_coe]
      split <;> rfl
    have sourceProduct := p142_l33 n base first second
    have targetProduct := p142_l33 n (map base) (loopImage map first) (loopImage map second)
    exact (congrArg (inducedMap map base (n+1)) sourceProduct).trans
      ((congrArg Quotient.mk' commute).trans targetProduct.symm)
abbrev InducedHigherGroupHom := @p210_l05

theorem p210_l17 (projection : C(X,Y)) (base : X) (n : ℕ)
    (loop : HigherGroup (n+1) (⟨base,rfl⟩ : Fiber projection (projection base))) :
    let inclusion : C(Fiber projection (projection base),X) := ⟨Subtype.val,continuous_subtype_val⟩
    InducedHigherGroupHom projection base n
      (InducedHigherGroupHom inclusion ⟨base,rfl⟩ n loop) = 1 := by
  obtain ⟨representative,rfl⟩ := Quotient.exists_rep loop
  let inclusion : C(Fiber projection (projection base),X) := ⟨Subtype.val,continuous_subtype_val⟩
  have constant : loopImage projection (loopImage inclusion representative) = GenLoop.const := by
    apply GenLoop.ext
    exact fun point => (representative.val point).property
  exact congrArg Quotient.mk' constant
abbrev FiberInclusionProjectsTrivially := @p210_l17

def stationary (base : X) : StartingAt base := ⟨ContinuousMap.const I base,rfl⟩

theorem example_9_5_10_vanishing (base : X) (n : ℕ) :
    Subsingleton (HigherGroup n (stationary base)) := by
  have constant (loop : ↥(GenLoop (Fin n) (StartingAt base) (stationary base))) :
      GenLoop.Homotopic loop GenLoop.const := by
    let shrink := (example_9_5_10_contraction base).symm
    refine ⟨{ toFun := fun pair => shrink (pair.1,loop.val pair.2)
              continuous_toFun := shrink.continuous.comp
                (continuous_fst.prodMk (loop.val.continuous.comp continuous_snd))
              map_zero_left := fun point => shrink.apply_zero (loop.val point)
              map_one_left := fun point => shrink.apply_one (loop.val point)
              prop' := ?_ }⟩
    intro time point boundary
    change shrink (time,loop.val point) = loop.val point
    rw [loop.property point boundary]
    rfl
  constructor
  intro left right
  obtain ⟨first,rfl⟩ := Quotient.exists_rep left
  obtain ⟨second,rfl⟩ := Quotient.exists_rep right
  exact Quotient.sound ((constant first).trans (constant second).symm)
abbrev BasedPathGroupsVanish := @example_9_5_10_vanishing

def p211_l23 (map : C(X,Y)) :=
  Function.Bijective (OnComponents map) ∧ ∀ base n, Function.Bijective (InducedHigherGroupHom map base n)
abbrev AcyclicMap := @p211_l23

def LeftLifting (inclusion : C(A,B)) (projection : C(X,Y)) :=
  ∀ (top : C(A,X)) (bottom : C(B,Y)), projection.comp top = bottom.comp inclusion →
    ∃ lift : C(B,X), lift.comp inclusion = top ∧ projection.comp lift = bottom

def p211_l19 (inclusion : C(A,B)) :=
  ∀ {E D : Type*} [TopologicalSpace E] [TopologicalSpace D] (projection : C(E,D)),
    SerreFibration projection → AcyclicMap projection → LeftLifting inclusion projection
abbrev Cofibration.{u,v,w,z} := @p211_l19.{u,v,w,z}

-- On each face the logarithm is a lift of a constant map. Opposite faces
-- have the same value by comparing both with a transverse face.
lemma cubeLogarithm (base : Circle) (loop : ↥(GenLoop (Fin (n+2)) Circle base)) :
    ∃ angle : C(Box (n+2),ℝ), Lifts loop.val angle ∧
      ∀ point ∈ Cube.boundary (Fin (n+2)), angle point = angle 0 := by
  obtain ⟨angleAtBase,wrapBase⟩ := wrap_surj base
  let shrink : C(I × Box (n+2),Circle) :=
    ⟨fun pair => loop.val (fun index => pair.1 * pair.2 index),by fun_prop⟩
  have origin : loop.val 0 = base := loop.property 0 ⟨0,.inl rfl⟩
  obtain ⟨lift,⟨over,_⟩,_⟩ := theorem_6_4_1 shrink
    (ContinuousMap.const _ angleAtBase) (by
      intro point
      change loop.val (fun index => 0 * point index) = Wrap angleAtBase
      simpa only [zero_mul,wrapBase] using! origin)
  let angle := lift.curry 1
  have reads (point) : Wrap (angle point) = loop.val point := by
    simpa [angle,shrink] using DFunLike.congr_fun over (1,point)
  have alongFace (index : Fin (n+2)) (side : I) (edge : side = 0 ∨ side = 1)
      (point : Box (n+2)) (onFace : point index = side) :
      angle point = angle (Function.update (0 : Box (n+2)) index side) := by
    let face : C(Box (n+2),ℝ) :=
      ⟨fun input => angle (Function.update input index side),
        angle.continuous.comp (continuous_id.update index continuous_const)⟩
    have wraps (input) : Wrap (face input) = base :=
      (reads _).trans (loop.property _ ⟨index,by simpa using edge⟩)
    have fixed := theorem_8_2_1 figure_6_6 face (ContinuousMap.const _ (face 0))
      (funext fun input => (wraps input).trans (wraps 0).symm) 0 rfl
    simpa [face,← onFace] using DFunLike.congr_fun fixed point
  refine ⟨angle,ContinuousMap.ext reads,?_⟩
  rintro point ⟨index,edge⟩
  obtain ⟨other,different⟩ := exists_ne index
  let corner := Function.update (0 : Box (n+2)) index (point index)
  exact (alongFace index _ edge point rfl).trans
    ((alongFace other 0 (.inl rfl) corner (by simp [corner,different])).trans
      (alongFace other 0 (.inl rfl) 0 rfl).symm)

theorem p211_l29 (base : Circle) (n : ℕ) : Subsingleton (HigherGroup (n+2) base) := by
  have constant (loop : ↥(GenLoop (Fin (n+2)) Circle base)) :
      GenLoop.Homotopic loop GenLoop.const := by
    obtain ⟨angle,over,onBoundary⟩ := cubeLogarithm base loop
    have wraps (point) : Wrap (angle point) = loop.val point := DFunLike.congr_fun over point
    have atOrigin : Wrap (angle 0) = base := (wraps _).trans (loop.property 0 ⟨0,.inl rfl⟩)
    let straight := example_6_3_3 angle (ContinuousMap.const _ (angle 0))
    refine ⟨{ toFun := fun pair => Wrap (straight pair)
              continuous_toFun := Wrap.continuous.comp straight.continuous
              map_zero_left := fun point => (congrArg Wrap (straight.apply_zero point)).trans (wraps point)
              map_one_left := fun point => (congrArg Wrap (straight.apply_one point)).trans atOrigin
              prop' := ?_ }⟩
    intro time point boundary
    change Wrap (straight (time,point)) = loop.val point
    rw [show straight (time,point) = angle 0 from by
      rw [show straight = example_6_3_3 angle (ContinuousMap.const _ (angle 0)) from rfl,
        figure_6_4,onBoundary point boundary,ContinuousMap.const_apply]; ring,
      atOrigin,loop.property point boundary]
  constructor
  intro left right
  obtain ⟨first,rfl⟩ := Quotient.exists_rep left
  obtain ⟨second,rfl⟩ := Quotient.exists_rep right
  exact Quotient.sound ((constant first).trans (constant second).symm)
abbrev HigherGroupsOfCircleVanish := p211_l29

end Laures.ABasicCourseInTopology.Chapter09
