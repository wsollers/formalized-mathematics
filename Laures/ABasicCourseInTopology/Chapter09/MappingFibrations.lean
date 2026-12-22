import Laures.ABasicCourseInTopology.Chapter09.Retraction

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter06 Set Topology
open scoped unitInterval Classical

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {N : Type} [Fintype N]

def restrictBoundary (N : Type) : C(C(N → I,X),C(↥(Cube.boundary N),X)) :=
  let inclusion : C(↥(Cube.boundary N),N → I) := ⟨Subtype.val,continuous_subtype_val⟩
  ⟨fun map => map.comp inclusion,ContinuousMap.continuous_precomp inclusion⟩

theorem p208_l05 (initial : C(Z,C(N → I,X)))
    (sides : C(I × Z,C(↥(Cube.boundary N),X)))
    (compatible : ∀ point, sides (0,point) = restrictBoundary N (initial point)) :
    ∃ extensionMap : C((I × Z) × (N → I),X),
      (∀ point axis, extensionMap ((0,point),axis) = initial point axis) ∧
      ∀ pair axis, extensionMap (pair,axis.val) = sides pair axis := by
  letI : CompactSpace ↥(Cube.boundary N) := isCompact_iff_compactSpace.mp (closedBoundary N).isCompact
  let bottom : Set ((I × Z) × (N → I)) := {point | point.1.1 = 0}
  let wall : Set ((I × Z) × (N → I)) := {point | point.2 ∈ Cube.boundary N}
  let pasted (point : (I × Z) × (N → I)) :=
    if inside : point.2 ∈ Cube.boundary N then sides point.1 ⟨point.2,inside⟩
    else initial point.1.2 point.2
  have atZero (point : Z) (axis : N → I) : pasted ((0,point),axis) = initial point axis := by
    dsimp [pasted]
    split
    · rw [compatible]; rfl
    · rfl
  have atWall (pair : I × Z) (axis : ↥(Cube.boundary N)) :
      pasted (pair,axis.val) = sides pair axis := dif_pos axis.property
  have lower : ContinuousOn pasted bottom := by
    refine (initial.uncurry.continuous.comp (continuous_fst.snd.prodMk continuous_snd)).continuousOn.congr ?_
    rintro ⟨⟨time,point⟩,axis⟩ (zero : time = 0)
    subst time
    exact atZero point axis
  have vertical : ContinuousOn pasted wall := by
    rw [continuousOn_iff_continuous_restrict]
    let argument : ↥wall → (I × Z) × ↥(Cube.boundary N) := fun point =>
      (point.val.1,⟨point.val.2,point.property⟩)
    exact (sides.uncurry.continuous.comp (show Continuous argument from
      continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _))).congr
      fun point => (atWall point.val.1 (argument point).2).symm
  have continuousPasting := lower.union_of_isClosed vertical
    (isClosed_eq continuous_fst.fst continuous_const) ((closedBoundary N).preimage continuous_snd)
  let retract (point : (I × Z) × (N → I)) :=
    let exit := radialExit (point.1.1,point.2)
    ((exit.1,point.1.2),exit.2)
  have fixed (point : (I × Z) × (N → I)) (inside : point ∈ bottom ∪ wall) :
      retract point = point := by
    have inHorn : (point.1.1,point.2) ∈ horn N := inside
    exact congrArg (fun pair : I × (N → I) => ((pair.1,point.1.2),pair.2))
      ((figure_9_5 N).2 inHorn)
  refine ⟨⟨pasted ∘ retract,continuousPasting.comp_continuous
    (show Continuous retract by unfold retract; fun_prop)
    (fun point => (figure_9_5 N).1 (point.1.1,point.2))⟩,?_,?_⟩
  · exact fun point axis => (congrArg pasted (fixed ((0,point),axis) (.inl rfl))).trans (atZero point axis)
  · exact fun pair axis => (congrArg pasted (fixed (pair,axis.val) (.inr axis.property))).trans
      (atWall pair axis)
abbrev FillCylinderWithParameters := @p208_l05

theorem theorem_9_5_5 (N : Type) [Fintype N] : SerreFibration (restrictBoundary (X := X) N) := by
  refine ⟨(restrictBoundary N).continuous,fun _ initial sides compatible => ?_⟩
  obtain ⟨extensionMap,lower,wall⟩ := p208_l05 initial sides compatible
  exact ⟨extensionMap.curry,funext fun pair => ContinuousMap.ext (wall pair),
    fun point => ContinuousMap.ext (lower point)⟩
abbrev BoundaryRestrictionFibration := @theorem_9_5_5

theorem example_9_5_6 : SerreFibration (Endpoints (X := X)) := by
  refine ⟨Endpoints.continuous,fun dimension initial motion start => ?_⟩
  let zero : ↥(Cube.boundary Unit) := ⟨fun _ => 0,(),Or.inl rfl⟩
  let one : ↥(Cube.boundary Unit) := ⟨fun _ => 1,(),Or.inr rfl⟩
  have casesBoundary (axis : ↥(Cube.boundary Unit)) : axis = zero ∨ axis = one := by
    obtain ⟨⟨⟩,edge⟩ := axis.property
    exact edge.imp (fun low => Subtype.ext (funext fun ⟨⟩ => low))
      (fun high => Subtype.ext (funext fun ⟨⟩ => high))
  letI : Finite ↥(Cube.boundary Unit) :=
    Finite.of_surjective (fun label : Bool => if label then one else zero)
      (fun axis => (casesBoundary axis).elim (fun low => ⟨false,low.symm⟩) (fun high => ⟨true,high.symm⟩))
  letI : DiscreteTopology ↥(Cube.boundary Unit) := inferInstance
  let endpoints : C((I × Box dimension) × ↥(Cube.boundary Unit),X) :=
    ⟨fun point => if point.2 = zero then (motion point.1).1 else (motion point.1).2,by
      apply continuous_prod_of_discrete_right.mpr
      intro axis
      by_cases low : axis = zero
      · simpa [low] using motion.continuous.fst
      · simpa [low] using motion.continuous.snd⟩
  let startingPaths : C(Box dimension,C(Unit → I,X)) :=
    (⟨fun pair => initial pair.1 (pair.2 ()),by fun_prop⟩ : C(Box dimension × (Unit → I),X)).curry
  have distinct : one ≠ zero := fun same => one_ne_zero (congrArg (fun axis => axis.val ()) same)
  obtain ⟨extensionMap,lower,wall⟩ := p208_l05 startingPaths endpoints.curry (by
    intro point
    ext axis
    rcases casesBoundary axis with rfl|rfl
    · simpa [endpoints] using! congrArg Prod.fst (start point)
    · simpa [endpoints,distinct] using! congrArg Prod.snd (start point))
  let lift : C((I × Box dimension) × I,X) :=
    ⟨fun pair => extensionMap (pair.1,fun _ => pair.2),by fun_prop⟩
  refine ⟨lift.curry,funext fun pair => Prod.ext ?_ ?_,fun point => ContinuousMap.ext fun time =>
    lower point (fun _ => time)⟩
  · exact (wall pair zero).trans (if_pos rfl)
  · exact (wall pair one).trans (if_neg distinct)
abbrev EndpointPairFibration := @example_9_5_6

theorem corollary_9_5_8 (base : X) : SerreFibration (endpoint base) ∧
    Nonempty (BasedLoops base ≃ₜ {path : StartingAt base // endpoint base path = base}) := by
  refine ⟨⟨(endpoint base).continuous,fun dimension initial motion start => ?_⟩,⟨p112_l14 base⟩⟩
  let paths : C(Box dimension,Paths X) := ⟨fun point => (initial point).val,initial.continuous.subtype_val⟩
  let endpoints : C(I × Box dimension,X × X) :=
    ⟨fun pair => (base,motion pair),continuous_const.prodMk motion.continuous⟩
  obtain ⟨lift,over,starts⟩ := example_9_5_6.2 dimension paths endpoints
    (fun point => Prod.ext (initial point).property.symm (start point))
  exact ⟨⟨fun pair => ⟨lift pair,congrArg Prod.fst (congrFun over pair)⟩,lift.continuous.subtype_mk _⟩,
    funext fun pair => congrArg Prod.snd (congrFun over pair),fun point => Subtype.ext (starts point)⟩
abbrev BasedEndpointFibration := @corollary_9_5_8

end Laures.ABasicCourseInTopology.Chapter09
