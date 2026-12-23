import Laures.ABasicCourseInTopology.Chapter08.Universal

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open CategoryTheory
universe u
variable {B : Type u} [TopologicalSpace B] (P Q : Cover.{u,u} B)

def p186_l26 : Actions (Deck P.p) where
  obj _ := P ⟶ Q
  map g := ↾(fun f : OverMap P Q =>
    (⟨f.val.comp ⟨(g⁻¹ : Deck P.p).val,(g⁻¹ : Deck P.p).val.continuous⟩,
      fun z => (f.property _).trans ((g⁻¹ : Deck P.p).property z)⟩ : OverMap P Q))
  map_id _ := by
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    exact Subtype.ext (ContinuousMap.ext fun x =>
      congrArg f.val (congrArg (fun g : Deck P.p => g.val x) inv_one))
  map_comp g k := by
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    let firstDeck : Deck P.p := g
    let secondDeck : Deck P.p := k
    have inverseProduct := mul_inv_rev secondDeck firstDeck
    exact Subtype.ext (ContinuousMap.ext fun x => congrArg f.val
      (congrArg (fun d : Deck P.p => d.val x) inverseProduct))
abbrev InversePrecomposition := @p186_l26

def homAction : Cover.{u,u} B ⥤ Actions (Deck P.p) where
  obj := p186_l26 P
  map {Q R} f := {
    app := fun _ => ↾(fun g : P ⟶ Q => g ≫ f)
    naturality := fun {_ _} _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }
  map_id _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)

variable [LocallyPathConnectedSpace B]

def p186_l23 (simplyConnectedTotal : SimplyConnectedSpace P.total) {b : B} (x : Fiber P.p b) :
    coyoneda.obj (Opposite.op P) ≅
      Monodromy B ⋙ (evaluation (FundamentalGroupoid B) (Type u)).obj ⟨b⟩ :=
  NatIso.ofComponents (fun Q => (theorem_8_5_13 P Q simplyConnectedTotal x).toIso)
    (fun {_ _} f => ConcreteCategory.hom_ext _ _ fun g => p186_l10 simplyConnectedTotal x g f)
abbrev RepresentableFiber := @p186_l23

variable [ConnectedSpace B]
def p187_l10 (simplyConnectedTotal : SimplyConnectedSpace P.total) {b : B} (x : Fiber P.p b) :
    Actions (FundamentalGroup B b) ≌ Actions (Deck P.p) :=
  (p187_l09 ⟨P.covering,simplyConnectedTotal⟩ x).toSingleObjEquiv.congrLeft
abbrev ReindexByDeck := @p187_l10

def p187_l16 (simplyConnectedTotal : SimplyConnectedSpace P.total) {b : B} (x : Fiber P.p b) :
    homAction P ≅ fiberAt b ⋙ (p187_l10 P simplyConnectedTotal x).functor := by
  let loopDeckEquivalence := p187_l09 (p := P.p) ⟨P.covering,simplyConnectedTotal⟩ x
  refine NatIso.ofComponents (fun Q => NatIso.ofComponents
    (fun _ => (theorem_8_5_13 P Q simplyConnectedTotal x).toIso) ?_) ?_
  · intro i j g
    refine ConcreteCategory.hom_ext _ _ fun f => ?_
    apply Subtype.ext
    change f.val ((g⁻¹ : Deck P.p).val x.val) =
      (Q.covering.monodromy (loopDeckEquivalence.symm g) (onFiber (P := P) (Q := Q) f.val f.property b x)).val
    rw [p175_l14 f]
    apply congrArg f.val
    have endpointFormula := p187_l22 (p := P.p) ⟨P.covering,simplyConnectedTotal⟩ x (loopDeckEquivalence.symm g)
    change ((loopDeckEquivalence (loopDeckEquivalence.symm g))⁻¹ : Deck P.p).val x.val = _ at endpointFormula
    rwa [loopDeckEquivalence.apply_symm_apply] at endpointFormula
  · intro Q R f
    refine NatTrans.ext (funext fun i => ConcreteCategory.hom_ext _ _ fun g => ?_)
    exact p186_l10 simplyConnectedTotal x g f
abbrev EquivariantEvaluation := @p187_l16

theorem corollary_8_5_14 (semilocal : Semilocal B) (simplyConnectedTotal : SimplyConnectedSpace P.total) :
    (homAction P).IsEquivalence := by
  let chosenPoint := Classical.arbitrary P.total
  let markedPoint : Fiber P.p (P.p chosenPoint) := ⟨chosenPoint,rfl⟩
  letI := corollary_8_5_1 semilocal (P.p chosenPoint)
  exact Functor.isEquivalence_of_iso (p187_l16 P simplyConnectedTotal markedPoint).symm
abbrev ClassifyByUniversalMaps := @corollary_8_5_14
end Laures.ABasicCourseInTopology.Chapter08
