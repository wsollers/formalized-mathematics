import Halmos.NaiveSetTheory.Section17.PartialOrders

/-! Upper bounds of chains of well orders preserving the ambient carrier elements. -/
namespace Halmos.NaiveSetTheory.Section17
open scoped InitialSeg PrincipalSeg
universe u
variable {α : Type u}

theorem PartialWellOrderExtensionSubset {P Q : WellOrdersOnSubsets α}
    (h : PartialWellOrderExtension P Q) : P.1 ⊆ Q.1 := by
  obtain ⟨e,he⟩ := h
  intro x hx
  have hh := (e ⟨x,hx⟩).property
  simpa only [he] using hh
theorem PartialWellOrderRestriction {P Q : WellOrdersOnSubsets α}
    (h : PartialWellOrderExtension P Q) {x y : α} (hxp : x ∈ P.1) (hyp : y ∈ P.1)
    (hxq : x ∈ Q.1) (hyq : y ∈ Q.1) :
    Q.2.val ⟨x,hxq⟩ ⟨y,hyq⟩ ↔ P.2.val ⟨x,hxp⟩ ⟨y,hyp⟩ := by
  obtain ⟨e,he⟩ := h
  have hx : e ⟨x,hxp⟩ = ⟨x,hxq⟩ := Subtype.ext (he _)
  have hy : e ⟨y,hyp⟩ = ⟨y,hyq⟩ := Subtype.ext (he _)
  simpa only [hx,hy] using e.map_rel_iff (a := ⟨x,hxp⟩) (b := ⟨y,hyp⟩)
def PartialWellOrderUnionRelation (C : Set (WellOrdersOnSubsets α)) (x y : α) : Prop :=
  ∃ P ∈ C, ∃ hx : x ∈ P.1, ∃ hy : y ∈ P.1, P.2.val ⟨x,hx⟩ ⟨y,hy⟩

theorem prose_candidate_P077L020 (C : Set (WellOrdersOnSubsets α))
    (hc : IsChain PartialWellOrderExtension C) :
    ∃ U : WellOrdersOnSubsets α, U.1 = (⋃ P : C, P.val.1) ∧
      (∀ P ∈ C, PartialWellOrderExtension P U) ∧
      ∀ x y : U.1, U.2.val x y ↔ PartialWellOrderUnionRelation C x.val y.val := by
  classical
  have hcmp (P Q : WellOrdersOnSubsets α) (hp : P ∈ C) (hq : Q ∈ C) :
      PartialWellOrderExtension P Q ∨ PartialWellOrderExtension Q P := by
    by_cases he : P = Q
    · subst Q; exact Or.inl (PartialWellOrderExtensionRefl P)
    · exact hc hp hq he
  let A : C → Set α := fun P => P.val.1
  let r := PartialWellOrderUnionRelation C
  have hrestriction (P : WellOrdersOnSubsets α) (hp : P ∈ C) {x y : α}
      (hx : x ∈ P.1) (hy : y ∈ P.1) : r x y ↔ P.2.val ⟨x,hx⟩ ⟨y,hy⟩ := by
    constructor
    · rintro ⟨Q,hq,hxq,hyq,hxy⟩
      rcases hcmp P Q hp hq with hpq | hqp
      · exact (PartialWellOrderRestriction hpq hx hy hxq hyq).mp hxy
      · exact (PartialWellOrderRestriction hqp hxq hyq hx hy).mpr hxy
    · intro h; exact ⟨P,hp,hx,hy,h⟩
  have hA (P Q : C) : A P ⊆ A Q ∨ A Q ⊆ A P :=
    (hcmp P.val Q.val P.property Q.property).imp PartialWellOrderExtensionSubset PartialWellOrderExtensionSubset
  have hwo (P : C) : IsWellOrder (A P) (fun x y => r x.val y.val) := by
    have he : (fun x y : A P => r x.val y.val) = P.val.2.val := by
      funext x y
      exact propext (hrestriction P.val P.property x.property y.property)
    rw [he]
    exact P.val.2.property
  have hinit (P Q : C) (x : α) (hx : x ∈ A P) (y : α) (hy : y ∈ A Q) (hyx : r y x) : y ∈ A P := by
    rcases hcmp P.val Q.val P.property Q.property with hpq | hqp
    · have hxq := PartialWellOrderExtensionSubset hpq hx
      have hrel := (hrestriction Q.val Q.property hy hxq).mp hyx
      obtain ⟨e,he⟩ := hpq
      have hex : e ⟨x,hx⟩ = ⟨x,hxq⟩ := Subtype.ext (he _)
      rw [← hex] at hrel
      obtain ⟨z,hz⟩ := e.mem_range_of_rel hrel
      have hv : z.val = y := (he z).symm.trans (congrArg (fun t : Q.val.1 => t.val) hz)
      exact hv ▸ z.property
    · exact PartialWellOrderExtensionSubset hqp hy
  obtain ⟨hU,he⟩ := theorem_P076L011 A r hA hwo hinit
  let U : WellOrdersOnSubsets α := ⟨⋃ P, A P,⟨fun x y => r x.val y.val,hU⟩⟩
  refine ⟨U,rfl,?_,fun _ _ => Iff.rfl⟩
  intro P hp
  obtain ⟨e,hval,_⟩ := he ⟨P,hp⟩
  refine ⟨{
    toFun := e
    inj' := e.injective
    map_rel_iff' := ?_
    mem_range_of_rel' := e.mem_range_of_rel' },hval⟩
  intro x y
  exact e.map_rel_iff.trans (hrestriction P hp x.property y.property)
abbrev PartialWellOrderChainsHaveBounds := @prose_candidate_P077L020

end Halmos.NaiveSetTheory.Section17
