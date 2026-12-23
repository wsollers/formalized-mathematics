import Laures.ABasicCourseInTopology.Chapter08.Intermediate
import Laures.ABasicCourseInTopology.Chapter08.Doubles
import Mathlib.Tactic.TFAE

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Topology Chapter05
variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] {p : X → B}

def TransitiveAt (p : X → B) (b : B) :=
  ∀ x y : Fiber p b, ∃ g : Deck p, g.val x.val = y.val

def definition_8_5_8 (p : X → B) : Prop :=
  Covering p ∧ ConnectedSpace X ∧ ∀ b, TransitiveAt p b
abbrev Regular := @definition_8_5_8

theorem p184_l04 (coveringMap : Covering p) (surjective : Function.Surjective p) :
    IsHomeomorph (p167_l20 coveringMap) ↔ ∀ b, TransitiveAt p b := by
  constructor
  · intro quotientHomeomorphism b x y
    have sameOrbit : project (Deck p) y.val = project (Deck p) x.val :=
      quotientHomeomorphism.injective (y.property.trans x.property.symm)
    exact Quotient.exact sameOrbit
  intro transitive
  apply isHomeomorph_iff_isQuotientMap_injective.mpr
  refine ⟨(p096_l26 (Deck p)).of_comp_isQuotientMap (coveringMap.isQuotientMap surjective),?_⟩
  rintro ⟨x⟩ ⟨y⟩ sameOrbit
  exact Quotient.sound (transitive (p y) ⟨y,rfl⟩ ⟨x,sameOrbit⟩)
abbrev QuotientIsBase := @p184_l04

lemma deckCommutesWithTransport (coveringMap : Covering p) (g : Deck p) {b c : B}
    (a : Path.Homotopic.Quotient b c) (x : Fiber p b) :
    coveringMap.monodromy a ⟨g.val x.val,(g.property _).trans x.property⟩ =
      ⟨g.val (coveringMap.monodromy a x).val,(g.property _).trans (coveringMap.monodromy a x).property⟩ := by
  let P : Cover B := { total := X, p := p, covering := coveringMap }
  exact p175_l14 (P := P) (Q := P) ⟨⟨g.val,g.val.continuous⟩,g.property⟩ a x

lemma transitiveOnEveryFiber (coveringMap : Covering p) [PathConnectedSpace B] {b : B}
    (transitiveAtBase : TransitiveAt p b) (c : B) : TransitiveAt p c := by
  intro x y
  let connectingPath := Path.Homotopic.Quotient.mk (PathConnectedSpace.joined b c).somePath
  obtain ⟨u,rfl⟩ := (coveringMap.monodromy_bijective connectingPath).2 x
  obtain ⟨v,rfl⟩ := (coveringMap.monodromy_bijective connectingPath).2 y
  obtain ⟨g,deckEquation⟩ := transitiveAtBase u v
  exact ⟨g,congrArg Subtype.val ((deckCommutesWithTransport coveringMap g connectingPath u).symm.trans
    (congrArg (coveringMap.monodromy connectingPath) (Subtype.ext deckEquation)))⟩

theorem deckFromEqualImages [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    (coveringMap : Covering p) {b : B} {x y : Fiber p b} (equalImages : imageAt coveringMap x = imageAt coveringMap y) :
    ∃ g : Deck p, g.val x.val = y.val := by
  let f : C(X,B) := ⟨p,coveringMap.continuous⟩
  have constructLift {u v : Fiber p b} (equalSubgroups : imageAt coveringMap u = imageAt coveringMap v) :
      ∃ F : C(X,X), F u.val = v.val ∧ p ∘ F = p := by
    rcases u with ⟨u,projectsToBase⟩
    change p u = b at projectsToBase
    subst b
    apply (p171_l35 coveringMap f u v.val v.property).mpr
    rintro _ ⟨g,rfl⟩
    change FundamentalGroup.map f u g ∈ imageAt coveringMap v
    rw [← equalSubgroups]
    refine ⟨g,?_⟩
    rw [FundamentalGroup.mapOfEq_apply]; obtain ⟨γ⟩ := g; rfl
  obtain ⟨F,forwardAtMark,forwardOverBase⟩ := constructLift equalImages
  obtain ⟨G,backwardAtMark,backwardOverBase⟩ := constructLift equalImages.symm
  have leftInverse : Function.LeftInverse G F := congrFun (coveringMap.eq_of_comp_eq
    (G.continuous.comp F.continuous) continuous_id
    (funext fun point => (congrFun backwardOverBase (F point)).trans (congrFun forwardOverBase point))
    x.val (by simp [forwardAtMark,backwardAtMark]))
  have rightInverse : Function.RightInverse G F := congrFun (coveringMap.eq_of_comp_eq
    (F.continuous.comp G.continuous) continuous_id
    (funext fun point => (congrFun forwardOverBase (G point)).trans (congrFun backwardOverBase point))
    y.val (by simp [forwardAtMark,backwardAtMark]))
  exact ⟨⟨⟨⟨F,G,leftInverse,rightInverse⟩,F.continuous,G.continuous⟩,congrFun forwardOverBase⟩,forwardAtMark⟩

theorem p184_l14 [PathConnectedSpace X] [LocallyPathConnectedSpace X] (coveringMap : Covering p)
    {b : B} (x : Fiber p b) : TransitiveAt p b ↔ (imageAt coveringMap x).Normal := by
  letI := coveringMap.fundamentalGroupMulAction b
  constructor
  · intro transitive
    rw [theorem_8_3_5_stabilizer]
    constructor
    intro k stabilizes g
    obtain ⟨d,deckAtPoint⟩ := transitive x (g⁻¹ • x)
    have commutes := deckCommutesWithTransport coveringMap d k x
    have fixesTranslate : k • (g⁻¹ • x) = g⁻¹ • x := by
      have fixesPoint : coveringMap.monodromy k x = x := stabilizes
      have imagePoint : (⟨d.val x.val,(d.property _).trans x.property⟩ : Fiber p b) = g⁻¹ • x :=
        Subtype.ext deckAtPoint
      rw [← imagePoint]
      exact commutes.trans (Subtype.ext (congrArg d.val (congrArg Subtype.val fixesPoint)))
    rw [MulAction.mem_stabilizer_iff,mul_smul,mul_smul,fixesTranslate,smul_inv_smul]
  intro normal
  have equalImages (y : Fiber p b) : imageAt coveringMap y = imageAt coveringMap x := by
    obtain ⟨g,k⟩ := exercise_8_2_137 coveringMap x y (PathConnectedSpace.joined _ _)
    ext l
    rw [k]
    exact (Subgroup.mem_normalizer_iff''.mp
      (show g ∈ Subgroup.normalizer (imageAt coveringMap x : Set (FundamentalGroup B b)) by
        rw [Subgroup.normalizer_eq_top]; trivial) l).symm
  exact fun y z => deckFromEqualImages coveringMap ((equalImages y).trans (equalImages z).symm)
abbrev NormalExactlyTransitive := @p184_l14

theorem theorem_8_5_7 [ConnectedSpace B] [LocallyPathConnectedSpace B] [ConnectedSpace X]
    (coveringMap : Covering p) : List.TFAE [
      IsHomeomorph (p167_l20 coveringMap), ∀ b, TransitiveAt p b, ∃ b, TransitiveAt p b,
      ∃ x : X, (imageAt coveringMap (b := p x) ⟨x,rfl⟩).Normal,
      ∀ x : X, (imageAt coveringMap (b := p x) ⟨x,rfl⟩).Normal] := by
  letI := p177_l30 coveringMap
  letI : PathConnectedSpace X := .of_locallyPathConnectedSpace
  letI : PathConnectedSpace B := .of_locallyPathConnectedSpace
  tfae_have 1 ↔ 2 := p184_l04 coveringMap (surjectiveOfPathConnectedBase coveringMap)
  tfae_have 2 → 5 := fun criterion x => (p184_l14 coveringMap _).mp (criterion (p x))
  tfae_have 5 → 4 := fun criterion => ⟨Classical.arbitrary X,criterion _⟩
  tfae_have 4 → 3 := by rintro ⟨x,criterion⟩; exact ⟨p x,(p184_l14 coveringMap ⟨x,rfl⟩).mpr criterion⟩
  tfae_have 3 → 2 := by rintro ⟨b,criterion⟩; exact transitiveOnEveryFiber coveringMap criterion
  tfae_finish
abbrev RegularityCriteria := @theorem_8_5_7

theorem example_8_5_9_torus : Regular fold := by
  refine ⟨figure_8_3.1,inferInstance,fun b x y => ?_⟩
  rcases (glide.same y.val x.val).mp (y.property.trans x.property.symm) with e|e
  · exact ⟨1,e.symm⟩
  exact ⟨⟨glide.homeo,fun z => (glide.same _ _).mpr (.inr rfl)⟩,e.symm⟩
abbrev GlideIsDeckInvolution := example_8_5_9_torus

end Laures.ABasicCourseInTopology.Chapter08
