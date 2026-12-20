import Laures.ABasicCourseInTopology.Chapter08.Galois
import Laures.ABasicCourseInTopology.Chapter08.Pointed

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open CategoryTheory
universe u
variable {B : Type u} [TopologicalSpace B] [ConnectedSpace B] [LocallyPathConnectedSpace B]
  (U : Cover.{u,u} B) (simplyConnected : SimplyConnectedSpace U.total) {b : B} (x : Fiber U.p b)

def fixingGroup (Y : PointedConnectedCovers b) : Subgroup (Deck U.p) :=
  (p187_l09 ⟨U.covering,simplyConnected⟩ x).symm.comapSubgroup (imageSubgroup Y)

-- The field embedding is replaced by the marked arrow out of the universal cover.
theorem fixesMarkedArrow (Y : PointedConnectedCovers b) (deck : Deck U.p) :
    let arrow := (theorem_8_5_13 U (underlyingCover Y) simplyConnected x).symm Y.2
    deck ∈ fixingGroup U simplyConnected x Y ↔
      ∀ z, arrow.val (deck.val z) = arrow.val z := by
  let Q := underlyingCover Y
  let y : Fiber Q.p b := Y.2
  let evaluate := theorem_8_5_13 U Q simplyConnected x
  let arrow := evaluate.symm y
  let loopDeck := p187_l09 (p := U.p) ⟨U.covering,simplyConnected⟩ x
  let loop := loopDeck.symm deck⁻¹
  have endpoint : deck.val x.val = (U.covering.monodromy loop x).val := by
    have equation := p187_l22 (p := U.p) ⟨U.covering,simplyConnected⟩ x loop
    change ((loopDeck (loopDeck.symm deck⁻¹))⁻¹ : Deck U.p).val x.val = _ at equation
    rwa [loopDeck.apply_symm_apply,inv_inv] at equation
  let translated : U ⟶ Q := ⟨arrow.val.comp ⟨deck.val,deck.val.continuous⟩,
    fun z => (arrow.property _).trans (deck.property z)⟩
  have atPoint : evaluate translated = Q.covering.monodromy loop y := by
    have marked : onFiber (P := U) (Q := Q) arrow.val arrow.property b x = y :=
      evaluate.apply_symm_apply y
    rw [← marked,p175_l14 arrow]
    exact Subtype.ext (congrArg arrow.val endpoint)
  letI := Q.covering.fundamentalGroupMulAction b
  rw [← Subgroup.inv_mem_iff]
  change loop ∈ imageAt Q.covering y ↔ ∀ z, translated.val z = arrow.val z
  rw [theorem_8_3_5_stabilizer,MulAction.mem_stabilizer_iff]
  change Q.covering.monodromy loop y = y ↔ _
  rw [← atPoint]
  constructor
  · intro sameEvaluation
    have equality : translated = arrow := evaluate.injective
      (sameEvaluation.trans (evaluate.apply_symm_apply y).symm)
    rw [equality]; exact fun _ => rfl
  intro fixed
  have equality : translated = arrow := Subtype.ext (ContinuousMap.ext fixed)
  rw [equality]; exact evaluate.apply_symm_apply y

-- Artin's subgroup/intermediate-field correspondence, with covering arrows
-- contravariant to field inclusions. No finiteness is needed for this part.
theorem exercise_8_5_148 (semilocal : Semilocal B) :
    let fixes := fixingGroup U simplyConnected x
    ∃ intermediate : Subgroup (Deck U.p) → PointedConnectedCovers b,
      (∀ H, fixes (intermediate H) = H) ∧
      (∀ Y, Nonempty (intermediate (fixes Y) ≅ Y)) ∧
      (∀ Y Z, Nonempty (Y ⟶ Z) ↔ fixes Y ≤ fixes Z) ∧
      (∀ Y, (fixes Y).index = Nat.card (Fiber (underlyingCover Y).p b)) ∧
      (∀ Y, (fixes Y).Normal ↔ Regular (underlyingCover Y).p) := by
  let loopDeck := p187_l09 (p := U.p) ⟨U.covering,simplyConnected⟩ x
  let reindex := (p187_l10 U simplyConnected x).functor
  letI := corollary_8_5_14 U semilocal simplyConnected
  letI : (fiberAt b ⋙ reindex).IsEquivalence :=
    Functor.isEquivalence_of_iso (p187_l16 U simplyConnected x)
  letI := Functor.isEquivalence_of_comp_right (fiberAt b) reindex
  letI := imageEquivalence b
  let classify := p188_l41 b
  let transfer := loopDeck.symm.comapSubgroup
  let intermediate (H : Subgroup (Deck U.p)) := classify.objPreimage (transfer.symm H)
  have recovers (H) : imageSubgroup (intermediate H) = transfer.symm H :=
    le_antisymm (leOfHom (classify.objObjPreimageIso _).hom)
      (leOfHom (classify.objObjPreimageIso _).inv)
  refine ⟨intermediate,fun H => ?_,fun Y => ?_,fun Y Z => ?_,fun Y => ?_,fun Y => ?_⟩
  · change transfer (imageSubgroup (intermediate H)) = H
    rw [recovers,transfer.apply_symm_apply]
  · refine ⟨classify.preimageIso (eqToIso ?_)⟩
    exact (recovers _).trans (transfer.symm_apply_apply (imageSubgroup Y))
  · exact (pointedMapsIffInclusion Y Z).2.trans transfer.le_iff_le.symm
  · let Q := underlyingCover Y
    letI : ConnectedSpace Q.total := (show ConnectedCoverObject B from Y.1).property
    letI := p177_l30 Q.covering
    letI : PathConnectedSpace Q.total := .of_locallyPathConnectedSpace
    exact ((imageSubgroup Y).index_comap_of_surjective
      (f := loopDeck.symm.toMonoidHom) loopDeck.symm.surjective).trans
      (Nat.card_congr (exercise_8_3_139 Q.covering (b := b) Y.2))
  · let Q := underlyingCover Y
    letI : ConnectedSpace Q.total := (show ConnectedCoverObject B from Y.1).property
    letI := p177_l30 Q.covering
    letI : PathConnectedSpace Q.total := .of_locallyPathConnectedSpace
    letI : PathConnectedSpace B := .of_locallyPathConnectedSpace
    have atMark : TransitiveAt Q.p b ↔ (imageSubgroup Y).Normal := p184_l14 Q.covering Y.2
    constructor
    · intro normal
      have original : (imageSubgroup Y).Normal := by
        rw [← transfer.symm_apply_apply (imageSubgroup Y)]
        exact normal.comap loopDeck.toMonoidHom
      exact ⟨Q.covering,inferInstance,transitiveOnEveryFiber Q.covering (atMark.mpr original)⟩
    intro regular
    exact (atMark.mp (regular.2.2 b)).comap loopDeck.symm.toMonoidHom
abbrev GaloisCorrespondence := @exercise_8_5_148

end Laures.ABasicCourseInTopology.Chapter08
