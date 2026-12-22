import Laures.ABasicCourseInTopology.Chapter08.Lifting
import Laures.ABasicCourseInTopology.Chapter07.Functors
import Mathlib.GroupTheory.Index

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open CategoryTheory Set FundamentalGroup
open scoped unitInterval
universe u v
variable {B : Type u} [TopologicalSpace B] {X : Type v} [TopologicalSpace X] {p : X → B}

abbrev p173_l13 (coveringMap : Covering p) {b c : B} (a : Path.Homotopic.Quotient b c) :=
  coveringMap.monodromy a
abbrev EndpointTransport := @p173_l13

theorem figure_8_6 (coveringMap : Covering p) {b c : B} {a d : Path b c} (homotopic : a.Homotopic d)
    (x : Fiber p b) :
    coveringMap.liftPath a x.val (a.source.trans x.property.symm) 1 =
    coveringMap.liftPath d x.val (d.source.trans x.property.symm) 1 :=
  coveringMap.liftPath_apply_one_eq_of_homotopicRel homotopic _ _ _
abbrev SameEndpoint := @figure_8_6

theorem p173_l20 (coveringMap : Covering p) {b c d : B} (a : Path.Homotopic.Quotient b c)
    (g : Path.Homotopic.Quotient c d) :
    coveringMap.monodromy (.refl b) = id ∧ coveringMap.monodromy (a.trans g) = coveringMap.monodromy g ∘ coveringMap.monodromy a :=
  ⟨coveringMap.monodromy_refl,funext (coveringMap.monodromy_trans_apply a g)⟩
abbrev TransportLaws := @p173_l20

abbrev definition_8_3_3 (B : Type u) [TopologicalSpace B] := FundamentalGroupoid B ⥤ Type v
abbrev LocalSystem := definition_8_3_3
abbrev definition_8_3_3_map (M N : LocalSystem.{u,v} B) := M ⟶ N
abbrev SystemMap := @definition_8_3_3_map
abbrev definition_8_3_1 (coveringMap : Covering p) : LocalSystem.{u,v} B := coveringMap.monodromyFunctor
abbrev CoveringTransportFunctor := @definition_8_3_1

theorem secondProjectionCover (F B : Type u) [TopologicalSpace F] [DiscreteTopology F]
    [TopologicalSpace B] : Covering (Prod.snd : F × B → B) :=
  (example_8_1_3_product B F).comp_homeomorph (Homeomorph.prodComm F B)

def example_8_3_2_product (F : Type u) [TopologicalSpace F] [DiscreteTopology F] :
    CoveringTransportFunctor (secondProjectionCover F B) ≅ (Functor.const (FundamentalGroupoid B)).obj F := by
  let identifyFiber (b : FundamentalGroupoid B) : Fiber (Prod.snd : F × B → B) b.as ≃ F :=
    ⟨fun x => x.val.1,fun f => ⟨(f,b.as),rfl⟩,fun x => Subtype.ext (Prod.ext rfl x.property.symm),
      fun _ => rfl⟩
  refine NatIso.ofComponents (fun b => (identifyFiber b).toIso) ?_
  intro b c a
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  obtain ⟨γ⟩ := (secondProjectionCover F B).liftPathQuotient a x
  have constantLabel := ((IsLocallyConstant.iff_continuous _).mpr
    γ.continuous.fst).apply_eq_of_preconnectedSpace 1 0
  simpa using! constantLabel
abbrev ProductHasConstantTransport := @example_8_3_2_product

variable {P Q : Cover.{u,v} B}
def onFiber (f : P.total → Q.total) (preservesBase : ∀ x, Q.p (f x) = P.p x) (b : B) :
    Fiber P.p b → Fiber Q.p b := fun x => ⟨f x.val,(preservesBase _).trans x.property⟩

theorem p175_l14 (f : OverMap P Q) {b c : B} (a : Path.Homotopic.Quotient b c)
    (x : Fiber P.p b) :
    Q.covering.monodromy a (onFiber (P := P) (Q := Q) f.val f.property b x) =
      onFiber (P := P) (Q := Q) f.val f.property c (P.covering.monodromy a x) := by
  obtain ⟨a⟩ := a
  let initialCondition := a.source.trans x.property.symm
  have liftEquation : f.val.comp (P.covering.liftPath a x.val initialCondition) =
      Q.covering.liftPath a (f.val x.val) (initialCondition.trans (f.property _).symm) := by
    apply (Q.covering.eq_liftPath_iff' _).mpr
    exact ⟨funext fun t => (f.property _).trans (congrFun (P.covering.liftPath_lifts ..) t),
      congrArg f.val (P.covering.liftPath_zero ..)⟩
  exact Subtype.ext (congrArg (fun l : C(I,Q.total) => l 1) liftEquation.symm)
abbrev TransportThroughMap := @p175_l14

def theorem_8_3_4 (B : Type u) [TopologicalSpace B] : Cover.{u,v} B ⥤ LocalSystem.{u,v} B where
  obj P := CoveringTransportFunctor P.covering
  map {P Q} f := {
    app := fun b => ↾(onFiber (P := P) (Q := Q) f.val f.property b.as)
    naturality := by
      intro b c a
      exact ConcreteCategory.hom_ext _ _ fun x => (p175_l14 f a x).symm }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl
abbrev Monodromy := theorem_8_3_4

abbrev p175_l20 (coveringMap : Covering p) (b : B) := coveringMap.monodromyPerm b
abbrev LoopAction := @p175_l20

theorem theorem_8_3_5_injective (coveringMap : Covering p) (x : X) :
    Function.Injective (FundamentalGroup.map ⟨p,coveringMap.continuous⟩ x) :=
  coveringMap.injective_path_homotopic_map x x
abbrev InjectiveOnLoops := @theorem_8_3_5_injective

abbrev imageAt (coveringMap : Covering p) {b : B} (x : Fiber p b) :=
  (mapOfEq (x := x.val) (y := b) ⟨p,coveringMap.continuous⟩ x.property).range

theorem theorem_8_3_5_stabilizer (coveringMap : Covering p) {b : B} (x : Fiber p b) :
    letI := coveringMap.fundamentalGroupMulAction b
    imageAt coveringMap x = MulAction.stabilizer (FundamentalGroup B b) x := by
  letI := coveringMap.fundamentalGroupMulAction b
  ext g
  change g ∈ imageAt coveringMap x ↔ coveringMap.monodromy g x = x
  constructor
  · rintro ⟨γ,rfl⟩
    apply coveringMap.monodromy_eq_of_map_eq γ
    aesop (add simp FundamentalGroup.mapOfEq_apply)
  · intro fixedPoint
    refine ⟨(coveringMap.liftPathQuotient g x).cast rfl (congrArg Subtype.val fixedPoint.symm),?_⟩
    rw [mapOfEq_apply,Path.Homotopic.Quotient.map_cast,IsCoveringMap.map_liftPathQuotient]
    aesop
abbrev ImageIsStabilizer := @theorem_8_3_5_stabilizer

theorem theorem_8_3_5_orbit (coveringMap : Covering p) {b : B} (x y : Fiber p b) :
    (∃ g : FundamentalGroup B b, coveringMap.monodromy g x = y) ↔ Joined x.val y.val := by
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨a⟩ := coveringMap.liftPathQuotient g x
    exact ⟨a⟩
  · rintro ⟨a⟩
    let g : Path b b := (a.map coveringMap.continuous).cast x.property.symm y.property.symm
    exact ⟨.fromPath ⟦g⟧,coveringMap.monodromy_eq_of_map_eq (.mk a) rfl⟩
abbrev OrbitExactlyComponent := @theorem_8_3_5_orbit

theorem exercise_8_2_137 (coveringMap : Covering p) {b : B} (x y : Fiber p b)
    (joined : Joined x.val y.val) :
    ∃ g : FundamentalGroup B b, ∀ k, k ∈ imageAt coveringMap y ↔ g⁻¹ * k * g ∈ imageAt coveringMap x := by
  letI := coveringMap.fundamentalGroupMulAction b
  obtain ⟨g,transportEquation⟩ := (theorem_8_3_5_orbit coveringMap x y).mpr joined
  change g • x = y at transportEquation
  subst y
  refine ⟨g,fun k => ?_⟩
  rw [theorem_8_3_5_stabilizer,theorem_8_3_5_stabilizer,MulAction.mem_stabilizer_iff,
    MulAction.mem_stabilizer_iff,mul_smul,mul_smul,inv_smul_eq_iff]
abbrev ConjugateLiftSubgroups := @exercise_8_2_137

theorem corollary_8_3_6 (coveringMap : Covering p) [PathConnectedSpace X] (b : B) :
    letI := coveringMap.fundamentalGroupMulAction b
    MulAction.IsPretransitive (FundamentalGroup B b) (Fiber p b) :=
  letI := coveringMap.fundamentalGroupMulAction b
  ⟨fun x y => (theorem_8_3_5_orbit coveringMap x y).mpr (PathConnectedSpace.joined _ _)⟩
abbrev TransitiveOnPairs := @corollary_8_3_6

def exercise_8_3_139 (coveringMap : Covering p) [PathConnectedSpace X] {b : B} (x : Fiber p b) :
    (FundamentalGroup B b ⧸ imageAt coveringMap x) ≃ Fiber p b := by
  letI := coveringMap.fundamentalGroupMulAction b
  letI := corollary_8_3_6 coveringMap b
  rw [theorem_8_3_5_stabilizer]
  exact Equiv.ofBijective (MulAction.ofQuotientStabilizer _ x)
    ⟨MulAction.injective_ofQuotientStabilizer _ x, fun y => by
      obtain ⟨g,rfl⟩ := MulAction.exists_smul_eq (FundamentalGroup B b) x y
      exact ⟨QuotientGroup.mk g,rfl⟩⟩
abbrev SheetsCountCosets := @exercise_8_3_139

end Laures.ABasicCourseInTopology.Chapter08
